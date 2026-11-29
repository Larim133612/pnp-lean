import Pnp.Karp.GraphPart
import Pnp.Karp.ThreePartUWf
import Pnp.Karp.ThreePartUTotal

/-!
# GRAPH PARTITIONING: the rows of the instance `gpT x` as an edge list

* `gpr_tri`, `gpr_pairsL`, `gpr_grpL`: the edge rows `pairsE`, `grpE` are the rows of the edge
  lists `pairsL`, `grpL` of pairs of vertices (each edge `(u, v)` gives the rows
  `uRow u, uRow v, [pos]`);
* `gpr_cut_sum`: the cut sum of `GPLang` over such rows is a `countP` over the edge list;
* `gpr_clauses`: `clauses (gpT x) = gpRows I Bv` for `clauses x = I ++ [Bv]`;
* `gpr_lang_iff`: `GPLang (gpT x)` as a statement about class sizes and cut edge counts.
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.ThreePartU

/-- The three rows of an edge. -/
def gprTri (x : ℕ × ℕ) : List (List SatSym) := [uRow x.1, uRow x.2, [pos]]

/-- The pairs `(o + p, o + q)`, `p < q < a`. -/
def pairsL (o a : ℕ) : List (ℕ × ℕ) :=
  (List.range a).flatMap (fun p => ((List.range a).filter (p < ·)).map (fun q => (o + p, o + q)))

/-- The pairs inside the groups of `items`, starting at offset `o`. -/
def grpL : ℕ → List (List SatSym) → List (ℕ × ℕ)
  | _, [] => []
  | o, r :: rs => pairsL o r.length ++ grpL (o + r.length) rs

theorem gpr_pairsL (o a : ℕ) : pairsE o a = (pairsL o a).flatMap gprTri := by
  simp [pairsE, pairsL, List.flatMap_assoc, List.flatMap_map, gprTri]

theorem gpr_grpL : ∀ (o : ℕ) (I : List (List SatSym)), grpE o I = (grpL o I).flatMap gprTri
  | _, [] => rfl
  | o, r :: rs => by
    rw [grpE, grpL, List.flatMap_append, gpr_pairsL, gpr_grpL]

theorem gpr_tri_sep (L : List (ℕ × ℕ)) : ∀ r ∈ L.flatMap gprTri, sep ∉ r := by
  intro r hr
  simp only [List.mem_flatMap, gprTri, List.mem_cons, List.mem_nil_iff, or_false] at hr
  obtain ⟨x, -, hx⟩ := hr
  rcases hx with rfl | rfl | rfl
  · exact tpu_sep_nmem _
  · exact tpu_sep_nmem _
  · simp

theorem gpr_tri_len (L : List (ℕ × ℕ)) : (L.flatMap gprTri).length = 3 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, gprTri, ih]; ring

theorem gpr_eF_succ (x : ℕ × ℕ) (E : List (List SatSym)) (e j : ℕ) :
    eF (gprTri x ++ E) (e + 1) j = eF E e j := by
  unfold eF
  rw [List.getD_append_right _ _ _ _ (by simp [gprTri]; omega)]
  congr 2
  simp [gprTri]; omega

theorem gpr_eF_zero (x : ℕ × ℕ) (E : List (List SatSym)) :
    eF (gprTri x ++ E) 0 0 = x.1 ∧ eF (gprTri x ++ E) 0 1 = x.2 ∧ eF (gprTri x ++ E) 0 2 = 1 := by
  simp [eF, gprTri, tpu_uRow_len]

/-- The cut sum over the rows of an edge list. -/
theorem gpr_cut_sum (P : ℕ → ℕ → Bool) : ∀ L : List (ℕ × ℕ),
    (((List.range ((L.flatMap gprTri).length / 3)).filter (fun e =>
      P (eF (L.flatMap gprTri) e 0) (eF (L.flatMap gprTri) e 1))).map
        (fun e => eF (L.flatMap gprTri) e 2)).sum = L.countP (fun x => P x.1 x.2)
  | [] => by simp
  | x :: L => by
    have ih := gpr_cut_sum P L
    rw [gpr_tri_len] at ih ⊢
    rw [show 3 * (x :: L).length / 3 = L.length + 1 by simp only [List.length_cons]; omega, List.range_succ_eq_map,
      List.flatMap_cons]
    obtain ⟨h0, h1, h2⟩ := gpr_eF_zero x (L.flatMap gprTri)
    rw [show 3 * L.length / 3 = L.length by omega] at ih
    rw [List.filter_cons, h0, h1, List.filter_map, List.countP_cons]
    have hf : ((fun e => P (eF (gprTri x ++ L.flatMap gprTri) e 0)
        (eF (gprTri x ++ L.flatMap gprTri) e 1)) ∘ Nat.succ) =
        fun e => P (eF (L.flatMap gprTri) e 0) (eF (L.flatMap gprTri) e 1) := by
      funext e; simp only [Function.comp, Nat.succ_eq_add_one, gpr_eF_succ]
    have hg : ((fun e => eF (gprTri x ++ L.flatMap gprTri) e 2) ∘ Nat.succ) =
        fun e => eF (L.flatMap gprTri) e 2 := by
      funext e; simp only [Function.comp, Nat.succ_eq_add_one, gpr_eF_succ]
    split <;> (simp_all [List.map_map]; try omega)

theorem gpr_pairsL_mem {o a : ℕ} {x : ℕ × ℕ} (h : x ∈ pairsL o a) :
    ∃ p q, p < q ∧ q < a ∧ x = (o + p, o + q) := by
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h
  obtain ⟨p, -, q, ⟨hq, hpq⟩, rfl⟩ := h
  exact ⟨p, q, hpq, hq, rfl⟩

theorem gpr_mem_pairsL {o a p q : ℕ} (hpq : p < q) (hq : q < a) : (o + p, o + q) ∈ pairsL o a := by
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨p, by omega, q, ⟨hq, hpq⟩, rfl⟩

theorem gpr_grpL_mem : ∀ (o : ℕ) (I : List (List SatSym)) (x : ℕ × ℕ), x ∈ grpL o I →
    o ≤ x.1 ∧ o ≤ x.2 ∧ x.1 < o + (I.map List.length).sum ∧ x.2 < o + (I.map List.length).sum
  | _, [], x, h => by simp [grpL] at h
  | o, r :: rs, x, h => by
    rw [grpL, List.mem_append] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with h | h
    · obtain ⟨p, q, hpq, hq, rfl⟩ := gpr_pairsL_mem h
      simp only; omega
    · have := gpr_grpL_mem _ rs x h
      omega

/-- List filter counts over `List.range` are `Finset` filter cards. -/
theorem gpr_len_filter (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((List.range N).filter (fun u => decide (p u))).length = ((Finset.range N).filter p).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hp : p N
    · rw [if_pos hp, Finset.card_insert_of_notMem (by simp)]
      simp [hp]
    · rw [if_neg hp]; simp [hp]

theorem gpr_clauses (x : List SatSym) (I : List (List SatSym)) (Bv : List SatSym)
    (hc : clauses x = I ++ [Bv]) : clauses (gpT x) = gpRows I Bv := by
  unfold gpT
  rw [hc, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
  apply clauses_flatMap
  intro r hr
  simp only [gpRows, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | (⟨-, rfl⟩ | hr) | hr
  · exact sep_not_mem_clauses x r (by rw [hc]; simp)
  · exact tpu_sep_nmem _
  · exact tpu_sep_nmem _
  · simp
  · rw [gpr_pairsL] at hr; exact gpr_tri_sep _ r hr
  · rw [gpr_grpL] at hr; exact gpr_tri_sep _ r hr

/-- `GPLang (gpT x)`: class sizes at most `B`, at most `N (N - B) / 2` cut edges. -/
theorem gpr_lang_iff (x : List SatSym) (I : List (List SatSym)) (Bv : List SatSym)
    (hc : clauses x = I ++ [Bv]) :
    GPLang (gpT x) ↔ ∃ c : ℕ → ℕ,
      (∀ v < (I.map List.length).sum,
        ((Finset.range (I.map List.length).sum).filter (fun u => c u = c v)).card ≤ Bv.length) ∧
      (pairsL 0 (I.map List.length).sum).countP (fun x => decide (c x.1 ≠ c x.2)) +
        (grpL 0 I).countP (fun x => decide (c x.1 ≠ c x.2)) ≤
        (I.map List.length).sum * ((I.map List.length).sum - Bv.length) / 2 := by
  generalize hN : (I.map List.length).sum = N
  unfold GPLang
  rw [gpr_clauses x I Bv hc]
  simp only [gpRows, hN, List.cons_append, List.nil_append, tpu_uRow_len]
  have hE : (List.replicate N [pos] ++ pairsE 0 N ++ grpE 0 I).drop N =
      (pairsL 0 N ++ grpL 0 I).flatMap gprTri := by
    rw [List.append_assoc, List.drop_left' (by simp), gpr_pairsL, gpr_grpL, List.flatMap_append]
  have hw : ∀ u < N, wt (List.replicate N [pos] ++ pairsE 0 N ++ grpE 0 I) u = 1 := by
    intro u hu
    unfold wt
    rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa using hu)]
    simp [List.getD_eq_getElem?_getD, hu]
  rw [hE]
  refine exists_congr fun c => and_congr ?_ ?_
  · refine forall_congr' fun v => imp_congr_right fun _ => ?_
    rw [List.map_congr_left (g := fun _ => 1) (fun u hu => hw u (by
      simpa using (List.mem_filter.mp hu).1)), List.map_const', List.sum_replicate, smul_eq_mul,
      mul_one, gpr_len_filter (fun u => c u = c v)]
  · have := gpr_cut_sum (fun u v => decide (u < N ∧ v < N ∧ c u ≠ c v)) (pairsL 0 N ++ grpL 0 I)
    rw [this, List.countP_append]
    have hb : ∀ y ∈ pairsL 0 N ++ grpL 0 I, y.1 < N ∧ y.2 < N := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨p, q, hpq, hq, rfl⟩ := gpr_pairsL_mem hy
        simp only; omega
      · have := gpr_grpL_mem 0 I y hy
        omega
    rw [List.countP_congr (q := fun y => decide (c y.1 ≠ c y.2)) (fun y hy => by
        have := hb y (List.mem_append_left _ hy); simp [this]),
      List.countP_congr (l := grpL 0 I) (q := fun y => decide (c y.1 ≠ c y.2)) (fun y hy => by
        have := hb y (List.mem_append_right _ hy); simp [this])]

end Pnp.Karp.GraphPart
