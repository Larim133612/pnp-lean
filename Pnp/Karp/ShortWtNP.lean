import Pnp.Karp.ShortWtVerF

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP (official definition)

The checking relation is `swv_res w y = true` (`Pnp/Karp/ShortWtVerA.lean`): the certificate
describes a walk from `s` as passes over the edge rows (one selected edge per pass), and the
verifier accumulates the lengths and weights in binary and compares them with `K`, `W`.

* `swv_exec_ver` (`Pnp/Karp/ShortWtVerE.lean`): the verifier program halts with `swv_res`
  within `swv_Tver |z| = 1000 (|z| + 2)^3 ≤ tb 13 |z|` steps;
* `swv_swLang_iff` (`Pnp/Karp/ShortWtVerF.lean`): `SWLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ swv_res w y`
  (walks shortcut to paths; a path gives the certificate `swv_cert`);
* `sw_in_np`: `SWLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Partition

/-- **SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem sw_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      SWLang := by
  classical
  have hrun := fun z => ((swv_exec_ver z).mono (swv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg swv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg swv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => swv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => swv_res w y = true, 2, hR, fun w => ?_⟩
  rw [swv_swLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.ShortWt
