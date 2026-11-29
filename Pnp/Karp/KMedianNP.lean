import Pnp.Karp.KMedianVerA

/-!
# MINIMUM K-MEDIAN (unit lengths) ∈ NP (official definition)

The checking relation is `kcv_vres true w y = true` (`Pnp/Karp/KCenterVerC.lean`): for the rows
`kr :: br :: rows` of `w` (`B = |br|`, `n = |rows|`) the certificate `y` is the indicator list of
the centers `P = {u < n | y_u}`; the verifier checks `|P| ≤ |kr|`, computes the BFS layers
`V_0 = P, …, V_B` (`V_{t+1} = V_t ∪ N(V_t)`) and checks `Σ_{i ≤ B} #{v < n | v ∉ V_i} ≤ B`.

* `kmv_kmLang_iff` (`Pnp/Karp/KMedianVerA.lean`): `KMLang w ↔ ∃ y, |y| ≤ |w| ∧ kcv_vres true w y`;
* `kcv_exec_ver` (`Pnp/Karp/KCenterVerC.lean`): the verifier program and its running time;
* `km_in_np`: `KMLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.KMedian

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.KCenter

/-- **MINIMUM K-MEDIAN ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem km_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym) KMLang := by
  classical
  have hrun := fun z => ((kcv_exec_ver true z).mono (kcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg (kcv_ver true)) (tb 10 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg (kcv_ver true), 10, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => kcv_vres true w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => kcv_vres true w y = true, 1, hR, fun w => ?_⟩
  rw [kmv_kmLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.KMedian
