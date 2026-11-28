import Pnp.Karp.MinCutB
import Pnp.Karp.MaxCutRed

/-!
# Correctness of the reduction MAX CUT ≤ MINIMUM CUT INTO BOUNDED SETS

For a MAX CUT word `x` with `clauses x = kr :: rows` (`n = |rows|`, `K = |kr|`, `N = 2n + 2`)
the graph `H = (range N).map (hRow rows)` is the complement of `G` (plus `n + 2` isolated
vertices).  For every side map, `cut_H + cut_G = a · b` where `a`, `b` are the side sizes on
`[0, N)` (`mbr_cut_add`, `mbr_pairs_eq`).  Balanced partitions (`a = b = n + 1`) are forced by
the bound `B = n + 1`, and every cut of `G` extends to a balanced one with `s = n`, `t = n + 1`
on different sides (`mbr_ext`).
-/

namespace Pnp.Karp.MinCutB

open Pnp.CookLevin SatSym Pnp.Karp.MaxCut Pnp.Karp.Clique

set_option linter.unusedSimpArgs false

/-- The number of pairs `j < i < N` on different sides. -/
def mbr_pairs (side : ℕ → Bool) (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, ((Finset.range i).filter fun j => side i ≠ side j).card

theorem mbr_pairs_eq (side : ℕ → Bool) : ∀ N, mbr_pairs side N =
    ((Finset.range N).filter (fun i => side i = true)).card *
    ((Finset.range N).filter (fun i => side i = false)).card
  | 0 => by simp [mbr_pairs]
  | N + 1 => by
    have ih := mbr_pairs_eq side N
    unfold mbr_pairs at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have hT : ((Finset.range (N + 1)).filter (fun i => side i = true)) =
        if side N = true then insert N ((Finset.range N).filter (fun i => side i = true))
        else (Finset.range N).filter (fun i => side i = true) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    have hF : ((Finset.range (N + 1)).filter (fun i => side i = false)) =
        if side N = false then insert N ((Finset.range N).filter (fun i => side i = false))
        else (Finset.range N).filter (fun i => side i = false) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    have hn1 : N ∉ (Finset.range N).filter (fun i => side i = true) := by simp
    have hn2 : N ∉ (Finset.range N).filter (fun i => side i = false) := by simp
    rw [hT, hF]
    cases h : side N
    · have e : ((Finset.range N).filter fun j => false ≠ side j) =
          (Finset.range N).filter (fun i => side i = true) := by
        ext j; cases side j <;> simp
      simp only [Bool.false_eq_true, if_false, if_true, e, Finset.card_insert_of_notMem hn2]
      ring
    · have e : ((Finset.range N).filter fun j => true ≠ side j) =
          (Finset.range N).filter (fun i => side i = false) := by
        ext j; cases side j <;> simp
      simp only [Bool.true_eq_false, if_false, if_true, e, Finset.card_insert_of_notMem hn1]
      ring

/-- The complement graph rows. -/
abbrev mbr_H (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range (2 * rows.length + 2)).map (hRow rows)

theorem mbr_H_entry (rows : List (List SatSym)) (i j : ℕ) (hi : i < 2 * rows.length + 2)
    (hj : j < i) :
    ((mbr_H rows).getD i []).getD j zero = pos ↔
      ¬ (i < rows.length ∧ (rows.getD i []).getD j zero = pos) := by
  have e1 : (mbr_H rows).getD i [] = hRow rows i := by
    simp [mbr_H, List.getD_eq_getElem?_getD, hi]
  rw [e1]
  unfold hRow
  by_cases h : i < rows.length
  · simp only [h, if_true, true_and]
    rw [List.getD_eq_getElem?_getD]
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    by_cases h' : (rows.getD i []).getD j zero = pos
    · rw [if_pos h']; simp only [h', not_true_eq_false, iff_false]; exact fun x => nomatch x
    · rw [if_neg h']; simp only [h', not_false_eq_true, iff_true]
  · simp only [h, if_false, false_and, not_false_eq_true, iff_true]
    rw [List.getD_eq_getElem?_getD]
    simp [List.getElem?_replicate, hj]

theorem mbr_row (rows : List (List SatSym)) (side : ℕ → Bool) (i : ℕ)
    (hi : i < 2 * rows.length + 2) :
    rowCut (mbr_H rows) side i + rowCut rows side i =
      ((Finset.range i).filter fun j => side i ≠ side j).card := by
  unfold rowCut
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have e := mbr_H_entry rows i j hi hj
  have e2 : i < rows.length ∨ ¬ (rows.getD i []).getD j zero = pos := by
    by_cases h : i < rows.length
    · exact Or.inl h
    · right
      rw [List.getD_eq_default rows [] (by omega)]
      simp
  by_cases hp : (rows.getD i []).getD j zero = pos
  · have : i < rows.length := by tauto
    have hq : ¬ ((mbr_H rows).getD i []).getD j zero = pos := by tauto
    by_cases hs : side i ≠ side j
    · rw [if_neg (fun x => hq x.1), if_pos ⟨hp, hs⟩, if_pos hs]
    · rw [if_neg (fun x => hq x.1), if_neg (fun x => hs x.2), if_neg hs]
  · have hq : ((mbr_H rows).getD i []).getD j zero = pos := by tauto
    by_cases hs : side i ≠ side j
    · rw [if_pos ⟨hq, hs⟩, if_neg (fun x => hp x.1), if_pos hs]
    · rw [if_neg (fun x => hs x.2), if_neg (fun x => hp x.1), if_neg hs]

theorem mbr_rowCut_out (rows : List (List SatSym)) (side : ℕ → Bool) (i : ℕ)
    (hi : rows.length ≤ i) : rowCut rows side i = 0 := by
  unfold rowCut
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  rw [List.getD_eq_default _ _ hi]
  simp

theorem mbr_cut_add (rows : List (List SatSym)) (side : ℕ → Bool) :
    cutVal (mbr_H rows) side + cutVal rows side = mbr_pairs side (2 * rows.length + 2) := by
  have e : cutVal rows side = ∑ i ∈ Finset.range (2 * rows.length + 2), rowCut rows side i := by
    unfold cutVal
    refine Finset.sum_subset (by intro i; simp; omega) fun i hi hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    exact mbr_rowCut_out rows side i hn
  have hl : (mbr_H rows).length = 2 * rows.length + 2 := by simp [mbr_H]
  unfold mbr_pairs
  rw [e]
  unfold cutVal
  rw [hl, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => mbr_row rows side i (Finset.mem_range.1 hi)

theorem mbr_card_add (side : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter (fun i => side i = true)).card +
    ((Finset.range N).filter (fun i => side i = false)).card = N := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.range N)
    (p := fun i => side i = true)
  simp only [Bool.not_eq_true, Finset.card_range] at this
  exact this

theorem mbr_cut_le (rows : List (List SatSym)) (side : ℕ → Bool) :
    cutVal rows side ≤ rows.length * rows.length := by
  unfold cutVal
  calc ∑ i ∈ Finset.range rows.length, rowCut rows side i
      ≤ ∑ _i ∈ Finset.range rows.length, rows.length := by
        refine Finset.sum_le_sum fun i hi => ?_
        unfold rowCut
        refine (Finset.card_filter_le _ _).trans ?_
        simp only [Finset.card_range]
        exact (Finset.mem_range.1 hi).le
    _ = rows.length * rows.length := by simp

/-- The balanced extension of a side map of `G`. -/
def mbr_ext (n a : ℕ) (s₀ : ℕ → Bool) (i : ℕ) : Bool :=
  if i < n then s₀ i else if i = n then true else if i = n + 1 then false
  else decide (i - (n + 2) < n - a)

theorem mbr_ext_card (n : ℕ) (s₀ : ℕ → Bool) :
    ((Finset.range (2 * n + 2)).filter
      (fun i => mbr_ext n ((Finset.range n).filter (fun i => s₀ i = true)).card s₀ i = true)).card
      = n + 1 := by
  set a := ((Finset.range n).filter (fun i => s₀ i = true)).card with ha
  have han : a ≤ n := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  rw [Finset.card_filter]
  rw [show 2 * n + 2 = n + (n + 2) by ring, Finset.sum_range_add]
  have e1 : ∑ x ∈ Finset.range n, (if mbr_ext n a s₀ x = true then 1 else 0) = a := by
    rw [ha, Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    simp [mbr_ext, hx]
  have e2 : ∑ x ∈ Finset.range (n + 2), (if mbr_ext n a s₀ (n + x) = true then 1 else 0) =
      n - a + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have e3 : ∑ x ∈ Finset.range n, (if mbr_ext n a s₀ (n + (x + 1 + 1)) = true then 1 else 0)
        = n - a := by
      have : ∑ x ∈ Finset.range n, (if mbr_ext n a s₀ (n + (x + 1 + 1)) = true then 1 else 0)
          = ((Finset.range n).filter (fun x => x < n - a)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ¬ n + (x + 1 + 1) < n := by omega
        have h2 : n + (x + 1 + 1) ≠ n := by omega
        have h3 : n + (x + 1 + 1) ≠ n + 1 := by omega
        have h4 : n + (x + 1 + 1) - (n + 2) = x := by omega
        simp only [mbr_ext, h1, h2, h3, h4, if_false, decide_eq_true_eq]
      rw [this]
      have : (Finset.range n).filter (fun x => x < n - a) = Finset.range (n - a) := by
        ext x; simp; omega
      rw [this, Finset.card_range]
    rw [e3]
    have h5 : ¬ n + (0 + 1) < n := by omega
    have h6 : n + (0 + 1) ≠ n := by omega
    have h7 : ¬ n + 0 < n := by omega
    simp only [mbr_ext, h5, h6, h7, if_false, add_zero, if_true, zero_add]
    simp
  rw [e1, e2]
  omega

theorem mbr_ext_cut (n a : ℕ) (rows : List (List SatSym)) (hn : rows.length = n)
    (s₀ : ℕ → Bool) : cutVal rows (mbr_ext n a s₀) = cutVal rows s₀ := by
  unfold cutVal rowCut
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range, hn] at hi
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' : j < n := by omega
  simp [mbr_ext, hi, hj']

theorem mbr_main (kr : List SatSym) (rows : List (List SatSym)) :
    (∃ s : ℕ → Bool, kr.length ≤ cutVal rows s) ↔
      (rows.length < 2 * rows.length + 2 ∧ rows.length + 1 < 2 * rows.length + 2 ∧
        ∃ side : ℕ → Bool, side rows.length = true ∧ side (rows.length + 1) = false ∧
          ((Finset.range (2 * rows.length + 2)).filter (fun i => side i = true)).card
            ≤ rows.length + 1 ∧
          ((Finset.range (2 * rows.length + 2)).filter (fun i => side i = false)).card
            ≤ rows.length + 1 ∧
          cutVal (mbr_H rows) side ≤ (rows.length + 1) ^ 2 - kr.length) := by
  set n := rows.length with hn
  constructor
  · rintro ⟨s₀, hs₀⟩
    refine ⟨by omega, by omega, ?_⟩
    set a := ((Finset.range n).filter (fun i => s₀ i = true)).card
    refine ⟨mbr_ext n a s₀, by simp [mbr_ext], by simp [mbr_ext], ?_⟩
    have hc : ((Finset.range (2 * n + 2)).filter (fun i => mbr_ext n a s₀ i = true)).card
        = n + 1 := mbr_ext_card n s₀
    have hsum := mbr_card_add (mbr_ext n a s₀) (2 * n + 2)
    have hadd := mbr_cut_add rows (mbr_ext n a s₀)
    rw [mbr_pairs_eq, ← hn, mbr_ext_cut n a rows hn.symm s₀] at hadd
    have hb : ((Finset.range (2 * n + 2)).filter (fun i => mbr_ext n a s₀ i = false)).card
        = n + 1 := by omega
    refine ⟨hc.le, hb.le, ?_⟩
    rw [hc, hb] at hadd
    have : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
    rw [this]
    omega
  · rintro ⟨-, -, side, -, -, ha, hb, hcut⟩
    refine ⟨side, ?_⟩
    have hsum := mbr_card_add side (2 * n + 2)
    have hadd := mbr_cut_add rows side
    rw [mbr_pairs_eq, ← hn] at hadd
    have ha' : ((Finset.range (2 * n + 2)).filter (fun i => side i = true)).card = n + 1 := by
      omega
    have hb' : ((Finset.range (2 * n + 2)).filter (fun i => side i = false)).card = n + 1 := by
      omega
    rw [ha', hb'] at hadd
    have hle := mbr_cut_le rows side
    rw [← hn] at hle
    have : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
    rw [this] at hcut
    have : n * n < (n + 1) * (n + 1) := by nlinarith
    omega

theorem mbr_sep_hRow (rows : List (List SatSym)) (i : ℕ) : sep ∉ hRow rows i := by
  unfold hRow
  split_ifs
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro j _; split_ifs <;> simp
  · simp [List.mem_replicate]

theorem mbr_clauses (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hc : clauses x = kr :: rows) :
    clauses (mbT x) =
      List.replicate ((rows.length + 1) ^ 2 - kr.length) zero ::
        List.replicate (rows.length + 1) zero :: List.replicate rows.length zero ::
        List.replicate (rows.length + 1) zero :: mbr_H rows := by
  unfold mbT
  rw [hc]
  refine clauses_flatMap _ ?_
  intro c hc
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · exact mbr_sep_hRow rows i

/-- **Generic correctness**: MAX CUT ≤ MINIMUM CUT INTO BOUNDED SETS via `mbT`. -/
theorem mbr_gen (x : List SatSym) : MCLang x ↔ MBLang (mbT x) := by
  cases hc : clauses x with
  | nil =>
    have e : mbT x = [] := by unfold mbT; rw [hc]
    rw [e]
    simp only [MCLang, hc]
    simp [MBLang, clauses, clausesAux]
  | cons kr rows =>
    have e := mbr_clauses x kr rows hc
    simp only [MCLang, hc]
    unfold MBLang
    rw [e]
    simp only [List.length_replicate, List.length_map, List.length_range]
    exact mbr_main kr rows

/-- **Correctness of the reduction SAT ≤ MINIMUM CUT INTO BOUNDED SETS.** -/
theorem sat_iff_mb (w : List SatSym) : SATLang w ↔ MBLang (MBI w) :=
  (sat_iff_mc w).trans (mbr_gen _)

end Pnp.Karp.MinCutB
