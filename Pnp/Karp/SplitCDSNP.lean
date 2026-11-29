import Pnp.Karp.SplitCDSVerA
import Pnp.Karp.SplitDSNP

/-!
# CONNECTED DOMINATING SET in split graphs ∈ NP (official definition)

The checking relation is `scv_vres w y = true` (`Pnp/Karp/SplitCDSVerA.lean`): the first `n`
bits of `y` are the split colouring checked by `sdv_chk` (M131), the rest is a certificate of
the CONNECTED DOMINATING SET verifier (M135).

* `scdsLang_iff`: `SCDSLang w ↔ ∃ y, |y| ≤ |w|³ ∧ scv_vres w y`;
* `scds_in_np`: `SCDSLang ∈ NP`, via `scv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.SplitCDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.SplitDS
  Pnp.Karp.ConnDS

theorem scdsLang_iff (w : List SatSym) :
    SCDSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ scv_vres w y = true := by
  unfold SCDSLang scv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [CDSLang, hc, cdv_vres, cdv_lres]
  · have hle := cdv_rows_le w kr rows hc
    simp only [Bool.and_eq_true, sdv_cres_iff, List.length_cons, Nat.add_sub_cancel,
      List.tail_cons]
    set n := rows.length
    constructor
    · rintro ⟨⟨c, hcl1, hcl2⟩, hds⟩
      obtain ⟨y0, hy0l, hy0⟩ := (cdv_lang_iff w).1 hds
      let y : Str := (List.range n).map c ++ y0
      have hl1 : ((List.range n).map c).length = n := by simp
      have hC : ∀ u < n, (hv_tk n y).getD u false = c u := by
        intro u hu
        rw [hv_getD_tk, List.getD_append _ _ _ _ (by rw [hl1]; exact hu)]
        simp [hu, List.getD_eq_getElem?_getD]
      refine ⟨y, ?_, fun u hu v hv => ?_, ?_⟩
      · simp only [y, List.length_append, hl1]
        have h2 : w.length - 1 ≤ w.length ^ 2 * (w.length - 1) := by
          have : 1 ≤ w.length ^ 2 := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have e : w.length ^ 3 = w.length ^ 2 * (w.length - 1 + 1) := by
          rw [Nat.sub_add_cancel (by omega)]; ring
        rw [e, Nat.mul_add, mul_one]
        omega
      · rw [hC u hu, hC v hv]
        exact ⟨fun a b d => hcl1 u hu v hv d a b, fun a b => hcl2 u hu v hv a b⟩
      · rw [show y.drop n = y0 from List.drop_left' hl1]
        exact hy0
    · rintro ⟨y, -, hok, hds⟩
      exact ⟨⟨fun u => (hv_tk n y).getD u false, fun u hu v hv d a b => (hok u hu v hv).1 a b d,
        fun u hu v hv a b => (hok u hu v hv).2 a b⟩, cdv_sound w _ hds⟩

/-- **CONNECTED DOMINATING SET in split graphs ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem scds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      SCDSLang := by
  classical
  have hrun := fun z => ((scv_exec_ver z).mono (scv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg scv_ver) (tb 16 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg scv_ver, 16, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => scv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => scv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [scdsLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.SplitCDS
