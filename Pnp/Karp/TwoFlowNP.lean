import Pnp.Karp.TwoFlowVerF

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP (official definition)

The checking relation is `tcv_vres w y = true` (`Pnp/Karp/TwoFlowVerD.lean`): for the rows
`s₁ :: t₁ :: s₂ :: t₂ :: r₁ :: r₂ :: M` of `w` (`n = |M|`), the certificate `y` gives the two
flows as interleaved `0/1` matrices (bit `2 (u n + x)`: commodity 1 on `u → x`, bit
`2 (u n + x) + 1`: commodity 2; missing bits `false`).  The verifier (`tcv_ver`,
`Pnp/Karp/TwoFlowVerA.lean` – `Pnp/Karp/TwoFlowVerD.lean`) checks the capacities (no entry
with both bits set, set bits only on `pos` entries of `M`), conservation at every vertex
`v < n` other than `sᵢ, tᵢ` (number of set bits in column `v` = in row `v`), the net flow
`out + rᵢ ≤ in` at `tᵢ < n`, and `rᵢ = 0` if `tᵢ ≥ n`.

* `tcv_lang_iff` (`Pnp/Karp/TwoFlowVerF.lean`): `TCLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ tcv_vres w y`;
* `tcv_exec_ver` (`Pnp/Karp/TwoFlowVerD.lean`): the verifier program and its running time;
* `tc_in_np`: `TCLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem tc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      TCLang := by
  classical
  have hrun := fun z => ((tcv_exec_ver z).mono (tcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg tcv_ver) (tb 18 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg tcv_ver, 18, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => tcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => tcv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [tcv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.TwoFlow
