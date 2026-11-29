import Pnp.Karp.IndDomVer
import Pnp.Karp.DomSetNP
import Pnp.Karp.IndSetNP

/-!
# INDEPENDENT DOMINATING SET ∈ NP (official definition)

The checking relation is `idv_vres w y = true` (`Pnp/Karp/IndDomVer.lean`): the certificate `y`
is the indicator list of the set `D`, checked by the DOMINATING SET verifier (`dsv_vres`) and by
the INDEPENDENT SET verifier with budget `0` on `w` with its first row deleted
(`vresI false (idv_dr w)`), which checks that no `pos` entry `(u, v)`, `u ≠ v`, has `u, v ∈ D`.

* `idv_idsLang_iff`: `IDSLang w ↔ ∃ y, |y| ≤ |w| ∧ idv_vres w y`;
* `ids_in_np`: `IDSLang ∈ NP`, via `idv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.IndDom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

open Pnp.Karp.IndSet in
/-- The checking relation. -/
def idv_vres (w : List SatSym) (y : Str) : Bool := vresI false (idv_dr w) y && dsv_vres w y

open Pnp.Karp.IndSet in
theorem idv_vresI_iff {w : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (hc : clauses w = kr :: rows) (y : Str) :
    vresI false (idv_dr w) y = true ↔ (∀ j, y.getD j false = true → j < rows.length) ∧
      ∀ i < rows.length, y.getD i false = true → ∀ j, j ≠ i → y.getD j false = true →
        (rows.getD i []).getD j zero ≠ pos := by
  rw [vresI_iff, idv_clauses_dr w [] kr rows hc]
  simp only [IndSet.Good, finB, List.length_nil, Nat.zero_add, Nat.sub_zero, Nat.zero_le,
    true_implies, Bool.false_eq_true, if_false, decide_eq_true_eq, true_and]

theorem idv_idsLang_iff (w : List SatSym) :
    IDSLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ idv_vres w y = true := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  unfold IDSLang idv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [dsv_vres, hc]
  · rw [hc] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    simp only [Bool.and_eq_true, idv_vresI_iff hc]
    unfold dsv_vres
    rw [hc]
    simp only [List.cons.injEq, Bool.and_eq_true, decide_eq_true_eq, dsv_go_iff]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, D, hcard, hD, hdom, hind⟩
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
      refine ⟨y, by simp [y]; omega, ⟨fun j hj => ?_, fun i _ hi j hji hj h => ?_⟩, ?_,
        fun v hv => ?_⟩
      · rw [hy] at hj; exact hD j (by simpa using hj)
      · rw [hy] at hi hj
        exact hind i (by simpa using hi) j (by simpa using hj) (Ne.symm hji) (Or.inl h)
      · rw [hsv_count_pad, hfil]; exact hcard
      · rcases hdom v hv with h | ⟨u, hu, h | h⟩
        · exact Or.inr (Or.inl (by rw [hpad]; simpa using h))
        · exact Or.inl ((dsv_dm_getD _ _ _ _).2
            (Or.inr ⟨u, hD u hu, by rw [hy]; simpa using hu, h⟩))
        · exact Or.inr (Or.inr ((hsv_hit_iff _ _).2 ⟨u, by rw [hpad]; simpa using hu, h⟩))
    · rintro ⟨y, -, ⟨-, hind⟩, hcnt, hall⟩
      refine ⟨kr, rows, ⟨rfl, rfl⟩,
        (Finset.range rows.length).filter fun p => y.getD p false = true, ?_, ?_, ?_, ?_⟩
      · rw [← hsv_count_pad]; exact hcnt
      · intro p hp; simpa using (Finset.mem_filter.1 hp).1
      · intro v hv
        rcases hall v hv with h | h | h
        · rcases (dsv_dm_getD _ _ _ _).1 h with h | ⟨u, hu, h1, h2⟩
          · simp at h
          · exact Or.inr ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, h1⟩, Or.inl h2⟩
        · rw [hsv_pad_getD, Bool.and_eq_true, decide_eq_true_eq] at h
          exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, h.2⟩)
        · obtain ⟨p, h1, h2⟩ := (hsv_hit_iff _ _).1 h
          rw [hsv_pad_getD, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact Or.inr ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1.1, h1.2⟩, Or.inr h2⟩
      · intro u hu v hv huv hadj
        simp only [Finset.mem_filter, Finset.mem_range] at hu hv
        rcases hadj with h | h
        · exact hind u hu.1 hu.2 v (Ne.symm huv) hv.2 h
        · exact hind v hv.1 hv.2 u huv hu.2 h

/-! ## Transfer to the official class -/

/-- **INDEPENDENT DOMINATING SET ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem ids_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      IDSLang := by
  classical
  have hrun := fun z => ((idv_exec_ver z).mono (idv_T_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg idv_ver) (tb 11 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg idv_ver, 11, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => idv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun]
    unfold idv_res
    rw [idv_tf_code, dec_code, dec_code]
    simp only [State.done.injEq]
    rfl
  refine ⟨Bool, inferInstance, fun w y => idv_vres w y = true, 1, hR, fun w => ?_⟩
  rw [idv_idsLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.IndDom
