import Pnp.Karp.ConnDSVerD

/-!
# CONNECTED DOMINATING SET ∈ NP (official definition)

The checking relation is `cdv_vres w y = true` (`Pnp/Karp/ConnDSVerB.lean`): for the rows
`kr :: rows` of `w` (`n = |rows|`) the certificate `y` is read as the indicator `P` of the
first `n` bits (the set `D`) followed by round marks; the verifier checks `|P| ≤ |kr|`, runs
restricted BFS rounds inside `P` from the first vertex of `P` (one per mark) and accepts iff the
reached set dominates the graph.

* `cdv_lang_iff` (`Pnp/Karp/ConnDSVerD.lean`): `CDSLang w ↔ ∃ y, |y| ≤ |w|² ∧ cdv_vres w y`;
* `cdv_exec_ver` (`Pnp/Karp/ConnDSVerB.lean`): the verifier program and its running time;
* `cds_in_np`: `CDSLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- **CONNECTED DOMINATING SET ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem cds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      CDSLang := by
  classical
  have hrun := fun z => ((cdv_exec_ver z).mono (cdv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg cdv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg cdv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => cdv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => cdv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [cdv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.ConnDS
