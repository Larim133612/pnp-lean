import Pnp.Karp.OCTVerB
import Pnp.Karp.FeedbackVSNP

/-!
# ODD CYCLE TRANSVERSAL ∈ NP (official definition)

The checking relation is `ocv_vres w y = true` (`Pnp/Karp/OCTVerA.lean`, `OCTVerB.lean`): the
certificate `y` is a sequence of blocks `f :: true^ρ ++ [false]`, one per vertex (`fvv_cert`).

* `ocv_go_iff`, `ocv_rowOk_iff`: the verifier accepts iff at most `|kr|` vertices `v < n` are
  unchecked and for every `pos` entry `(i, j)`, `i ≠ j`, between checked vertices exactly one
  of `ρ i`, `ρ j` is `0`;
* `ocv_lang_iff`: `OCTLang w ↔ ∃ y, |y| ≤ |w|² ∧ ocv_vres w y` (the color of `v` is
  `ρ v = 0`; conversely `ρ v = 1` for `col v = true`, `0` otherwise);
* `oct_in_np`: `OCTLang ∈ NP`, via `ocv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.OCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.FeedbackVS Pnp.Karp.HamComp

/-! ## Semantics of the verifier -/

theorem ocv_rowOk_iff (a : ℕ) (y : Str) : ∀ (r : List SatSym) (j : ℕ) (D : Str),
    ocv_rowOk a r (fvv_nx^[j] y) D = true ↔ ∀ t < r.length, r.getD t zero = pos →
      (D.drop t).head? ≠ some false → (fvv_nx^[j + t] y).head? = some false →
        ¬ (a = 0 ↔ fvv_rk (fvv_nx^[j + t] y) = 0)
  | [], j, D => by simp [ocv_rowOk]
  | s :: r, j, D => by
    have ih := ocv_rowOk_iff a y r (j + 1) D.tail
    rw [iterate_succ_apply'] at ih
    simp only [ocv_rowOk, Bool.and_eq_true, Bool.not_eq_true', ocv_bad, decide_eq_false_iff_not,
      ih, List.length_cons]
    constructor
    · rintro ⟨h0, h1⟩ t ht
      rcases t with _ | t
      · simp only [List.getD_cons_zero, List.drop_zero, Nat.add_zero]
        intro hp hd hf hc
        exact h0 ⟨hp, hd, hf, hc⟩
      · simp only [List.getD_cons_succ]
        intro hp hd hf
        have := h1 t (by omega) hp (by simpa [List.drop_tail] using hd)
          (by rw [show j + (t + 1) = j + 1 + t by omega] at hf; exact hf)
        rwa [show j + 1 + t = j + (t + 1) by omega] at this
    · intro h
      refine ⟨fun ⟨hp, hd, hf, hc⟩ => (h 0 (by omega) (by simpa using hp)
        (by simpa using hd) (by simpa using hf)) hc, fun t ht hp hd hf => ?_⟩
      have := h (t + 1) (by omega) (by simpa using hp) (by simpa [List.drop_tail] using hd)
        (by rw [show j + (t + 1) = j + 1 + t by omega]; exact hf)
      rwa [show j + (t + 1) = j + 1 + t by omega] at this

theorem ocv_go_iff (y : Str) : ∀ (rows : List (List SatSym)) (c i : ℕ),
    ocv_go y rows (fvv_nx^[i] y) c i = true ↔
      (∑ v ∈ Finset.range rows.length,
          if (fvv_nx^[i + v] y).head? = some false then 0 else 1) ≤ c ∧
        ∀ v < rows.length, (fvv_nx^[i + v] y).head? = some false →
          ocv_rowOk (fvv_rk (fvv_nx^[i + v] y)) (rows.getD v []) y
            (List.replicate (i + v) true ++ [false]) = true
  | [], c, i => by simp [ocv_go]
  | r :: rows, c, i => by
    have ih := ocv_go_iff y rows
    have e' : ∀ v, i + 1 + v = i + (v + 1) := fun v => by omega
    simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero]
    unfold ocv_go
    rw [← iterate_succ_apply' fvv_nx i y]
    by_cases hF : (fvv_nx^[i] y).head? = some false
    · simp only [hF, ↓reduceIte, Bool.and_eq_true]
      rw [ih]
      simp only [e']
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨by omega, fun v hv => ?_⟩
        rcases v with _ | v
        · intro _; simpa using h0
        · intro h; simpa using h2 v (by omega) h
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa [hF] using h2 0 (by omega), by omega, fun v hv h => ?_⟩
        simpa using h2 (v + 1) (by omega) h
    · simp only [hF, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih]
      simp only [e']
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨by omega, fun v hv => ?_⟩
        rcases v with _ | v
        · intro h; exact absurd (by simpa using h) hF
        · intro h; simpa using h2 v (by omega) h
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, by omega, fun v hv h => ?_⟩
        simpa using h2 (v + 1) (by omega) h

/-! ## Correctness -/

theorem ocv_entry_lt (rows : List (List SatSym)) (a b : ℕ)
    (hp : (rows.getD a []).getD b zero = pos) : b < (rows.getD a []).length := by
  by_contra h
  rw [List.getD_eq_default _ _ (by omega)] at hp
  exact absurd hp (by decide)

theorem ocv_lang_iff (w : List SatSym) :
    OCTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ ocv_vres w y = true := by
  classical
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  unfold OCTLang ocv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp
  · rw [hc] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    set n := rows.length
    have hgo := ocv_go_iff
    constructor
    · rintro ⟨F, hcard, hF, col, hcol⟩
      let rank : ℕ → ℕ := fun v => if col v then 1 else 0
      let L : List (Bool × ℕ) := (List.range n).map fun v => (decide (v ∈ F), rank v)
      have hrank : ∀ v, rank v ≤ 1 := fun v => by simp only [rank]; split_ifs <;> omega
      have hB : ∀ v, fvv_nx^[v] (fvv_cert L) =
          if h : v < n then fvv_cert ((decide (v ∈ F), rank v) :: L.drop (v + 1))
          else [] := by
        intro v
        rw [fvv_iter_cert]
        split_ifs with h
        · rw [List.drop_eq_getElem_cons (by simpa [L] using h)]
          simp [L]
        · rw [List.drop_eq_nil_of_le (by simp [L]; omega)]; rfl
      have hhead : ∀ v, (fvv_nx^[v] (fvv_cert L)).head? = some false ↔ v < n ∧ v ∉ F := by
        intro v
        rw [hB]
        split_ifs with h
        · simp [fvv_cert, h]
        · simp [h]
      have hrk : ∀ v < n, fvv_rk (fvv_nx^[v] (fvv_cert L)) = rank v := by
        intro v hv
        rw [hB, dif_pos hv, fvv_rk_cert]
      refine ⟨fvv_cert L, ?_, ?_⟩
      · have := fvv_cert_length 1 L (by
          intro p hp
          simp only [L, List.mem_map, List.mem_range] at hp
          obtain ⟨v, -, rfl⟩ := hp
          exact hrank v)
        simp only [L, List.length_map, List.length_range] at this
        calc (fvv_cert L).length ≤ n * (1 + 2) := this
          _ ≤ (n + 1) ^ 2 := by have := Nat.le_mul_self n; nlinarith
          _ ≤ w.length ^ 2 := Nat.pow_le_pow_left (by omega) 2
      · have h0 := (hgo (fvv_cert L) rows kr.length 0).2
        simp only [Nat.zero_add, Function.iterate_zero, id] at h0
        apply h0
        refine ⟨?_, fun v hv hvF => ?_⟩
        · have e : (∑ v ∈ Finset.range n,
              if (fvv_nx^[v] (fvv_cert L)).head? = some false then 0 else 1) = F.card := by
            rw [show F = (Finset.range n).filter (· ∈ F) by
              ext x; simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨fun h => ⟨hF x h, h⟩, fun h => h.2⟩]
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' : x < n := Finset.mem_range.1 hx
            by_cases hxF : x ∈ F
            · rw [if_neg (by rw [hhead]; tauto), if_pos (by simpa using hxF)]
            · rw [if_pos (by rw [hhead]; exact ⟨hx', hxF⟩), if_neg (by simpa using hxF)]
          rw [e]; exact hcard
        · obtain ⟨-, hvF'⟩ := (hhead v).1 hvF
          have h1 := (ocv_rowOk_iff (fvv_rk (fvv_nx^[v] (fvv_cert L))) (fvv_cert L)
            (rows.getD v []) 0 (List.replicate v true ++ [false])).2
          simp only [Function.iterate_zero, id, Nat.zero_add] at h1
          apply h1
          intro t ht hp hd ht'
          rw [Ne, fvv_diag] at hd
          obtain ⟨htn, htF⟩ := (hhead t).1 ht'
          rw [hrk v hv, hrk t htn]
          have hne := hcol v hv t htn hvF' htF (Ne.symm hd) (Or.inl hp)
          simp only [rank]
          cases hv' : col v <;> cases ht'' : col t <;> simp_all
    · rintro ⟨y, -, hy⟩
      have h0 := (hgo y rows kr.length 0).1
      simp only [Nat.zero_add, Function.iterate_zero, id] at h0
      obtain ⟨hcnt, hrow⟩ := h0 hy
      let B : ℕ → Str := fun v => fvv_nx^[v] y
      let F : Finset ℕ := (Finset.range n).filter fun v => (B v).head? ≠ some false
      refine ⟨F, ?_, ?_, fun v => decide (fvv_rk (B v) = 0), ?_⟩
      · rw [Finset.card_filter]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hcnt
        by_cases h : (B x).head? = some false
        · rw [if_neg (by simpa using h), if_pos h]
        · rw [if_pos h, if_neg h]
      · intro v hv; exact Finset.mem_range.1 (Finset.mem_filter.1 hv).1
      · have hne : ∀ a b, a < n → b < n → a ∉ F → b ∉ F → a ≠ b →
            (rows.getD a []).getD b zero = pos → ¬ (fvv_rk (B a) = 0 ↔ fvv_rk (B b) = 0) := by
          intro a b ha hb haF hbF hab hp
          have ha' : (B a).head? = some false := by
            by_contra h; exact haF (Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, h⟩)
          have hb' : (B b).head? = some false := by
            by_contra h; exact hbF (Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, h⟩)
          have hr := (ocv_rowOk_iff _ y (rows.getD a []) 0 _).1 (by
            simpa using hrow a ha ha')
          simpa using hr b (ocv_entry_lt rows a b hp) hp
            (by rw [Ne, fvv_diag]; exact Ne.symm hab) (by simpa using hb')
        intro u hu v hv huF hvF huv hadj
        rcases hadj with h | h
        · have := hne u v hu hv huF hvF huv h
          simp only [ne_eq, decide_eq_decide]; exact this
        · have := hne v u hv hu hvF huF (Ne.symm huv) h
          simp only [ne_eq, decide_eq_decide]; exact fun e => this e.symm

/-! ## Transfer to the official class -/

/-- **ODD CYCLE TRANSVERSAL ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem oct_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      OCTLang := by
  classical
  have hrun := fun z => ((ocv_exec_ver z).mono (fvv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg ocv_ver) (tb 7 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ocv_ver, 7, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ocv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ocv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [ocv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.OCT
