import Pnp.Karp.KCenterVerD

/-!
# MINIMUM K-CENTER (unit lengths) ∈ NP (official definition)

The checking relation is `kcv_vres false w y = true` (`Pnp/Karp/KCenterVerC.lean`): for the rows
`kr :: br :: rows` of `w` (`n = |rows|`) the certificate `y` is the indicator list of the
centers `P = {u < n | y_u}`; the verifier checks `|P| ≤ |kr|` and computes the BFS layers
`V_0 = P`, `V_{t+1} = V_t ∪ N(V_t)` (`|br|` rounds), accepting iff `V_{|br|}` contains every
vertex.

* `kcv_kcLang_iff` (`Pnp/Karp/KCenterVerD.lean`): `KCLang w ↔ ∃ y, |y| ≤ |w| ∧ kcv_vres false w y`;
* `kcv_exec_ver` (`Pnp/Karp/KCenterVerC.lean`): the verifier program and its running time;
* `kc_in_np`: `KCLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.KCenter

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- **MINIMUM K-CENTER ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem kc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym) KCLang := by
  classical
  have hrun := fun z => ((kcv_exec_ver false z).mono (kcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg (kcv_ver false)) (tb 10 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg (kcv_ver false), 10, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => kcv_vres false w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => kcv_vres false w y = true, 1, hR, fun w => ?_⟩
  rw [kcv_kcLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.KCenter
