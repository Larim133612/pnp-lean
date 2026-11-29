import Pnp.Karp.TotDSVerA
import Pnp.Karp.DomSetNP

/-!
# TOTAL DOMINATING SET ∈ NP (official definition)

The checking relation is `tdv_vres w y = true` (`Pnp/Karp/TotDSVerA.lean`): the certificate
`y` is the indicator list of `D = {u < n | y_u}`.  As for DOMINATING SET (`dsv_dm_getD`,
`dsv_go_iff`), but with the empty second vector: every row `v` needs its column bit
(some `u ∈ D` with `pos` at position `v` of row `u`) or a hit (`pos` of row `v` at some `u ∈ D`).

* `tdv_tdsLang_iff`: `TDSLang w ↔ ∃ y, |y| ≤ |w| ∧ tdv_vres w y`;
* `tds_in_np`: `TDSLang ∈ NP`.
-/

namespace Pnp.Karp.TotDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

theorem tdv_tdsLang_iff (w : List SatSym) :
    TDSLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ tdv_vres w y = true := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  unfold TDSLang tdv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp
  · rw [hc] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    simp only [List.cons.injEq, Bool.and_eq_true, decide_eq_true_eq, dsv_go_iff]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, D, hcard, hD, hdom⟩
      let y : Str := (List.range rows.length).map fun p => decide (p ∈ D)
      have hy : ∀ p, y.getD p false = decide (p ∈ D) := by
        intro p
        by_cases hp : p < rows.length
        · rw [List.getD_eq_getElem _ _ (by simpa [y] using hp)]
          simp [y]
        · rw [List.getD_eq_default _ _ (by simpa [y] using hp)]
          have : p ∉ D := fun h => hp (hD p h)
          simp [this]
      have hpad : ∀ p, (hsv_pad y rows.length).getD p false = decide (p ∈ D) := by
        intro p
        rw [hsv_pad_getD, hy]
        by_cases h : p ∈ D
        · simp [h, hD p h]
        · simp [h]
      have hfil : ((Finset.range rows.length).filter fun p => y.getD p false = true) = D := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, hy, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hD p h, h⟩⟩
      refine ⟨y, by simp [y]; omega, ?_, fun v hv => ?_⟩
      · rw [hsv_count_pad, hfil]; exact hcard
      · obtain ⟨u, hu, h | h⟩ := hdom v hv
        · exact Or.inl ((dsv_dm_getD _ _ _ _).2
            (Or.inr ⟨u, hD u hu, by rw [hy]; simpa using hu, h⟩))
        · exact Or.inr (Or.inr ((hsv_hit_iff _ _).2 ⟨u, by rw [hpad]; simpa using hu, h⟩))
    · rintro ⟨y, -, hcnt, hall⟩
      refine ⟨kr, rows, ⟨rfl, rfl⟩,
        (Finset.range rows.length).filter fun p => y.getD p false = true, ?_, ?_, ?_⟩
      · rw [← hsv_count_pad]; exact hcnt
      · intro p hp; simpa using (Finset.mem_filter.1 hp).1
      · intro v hv
        rcases hall v hv with h | h | h
        · rcases (dsv_dm_getD _ _ _ _).1 h with h | ⟨u, hu, h1, h2⟩
          · simp at h
          · exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, h1⟩, Or.inl h2⟩
        · simp at h
        · obtain ⟨p, h1, h2⟩ := (hsv_hit_iff _ _).1 h
          rw [hsv_pad_getD, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1.1, h1.2⟩, Or.inr h2⟩

/-- **TOTAL DOMINATING SET ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem tds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      TDSLang := by
  classical
  have hrun := fun z => ((tdv_exec_ver z).mono (dsv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg tdv_ver) (tb 7 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg tdv_ver, 7, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => tdv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => tdv_vres w y = true, 1, hR, fun w => ?_⟩
  rw [tdv_tdsLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.TotDS
