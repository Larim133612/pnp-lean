import Pnp.Karp.MinEqDiVerF

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP (official definition)

The checking relation is `mdv_res w y = true` (`Pnp/Karp/MinEqDiVerC.lean`): for the rows
`kr :: M` of `w` (`m = |M|`), the first bits of the certificate `y` (one per symbol of the rows
of `M`) choose the arcs of `B` among the `pos` entries of `M` (`mdv_rowsB`); the verifier checks
that `B` has at most `|kr|` `pos` entries and, for every arc `(u, v)` of `M` (`u, v < m`), reads
from the rest of `y` a simple path from `u` to `v` along the arcs of `B` (`mdv_oF`).

* `mdv_medLang_iff` (`Pnp/Karp/MinEqDiVerF.lean`): `MEDLang w ↔ ∃ y, |y| ≤ |w|^4 ∧ mdv_res w y`;
* `mdv_exec_ver` (`Pnp/Karp/MinEqDiVerC.lean`): the verifier program and its running time;
* `med_in_np`: `MEDLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-- **MINIMUM EQUIVALENT DIGRAPH ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem med_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MEDLang := by
  classical
  have hrun := fun z => ((mdv_exec_ver z).mono (mdv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg mdv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg mdv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => mdv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => mdv_res w y = true, 4, hR, fun w => ?_⟩
  rw [mdv_medLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.MinEqDi
