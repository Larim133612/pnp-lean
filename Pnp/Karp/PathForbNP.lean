import Pnp.Karp.PathForbVerC

/-!
# PATH WITH FORBIDDEN PAIRS ∈ NP (official definition)

The checking relation is `pfv_vres w y = true` (`Pnp/Karp/PathForbVerB.lean`): for the rows
`hr :: sr :: tr :: rest` of `w` (`n = |hr|`), the certificate `y` is read as a unary number `a`
(`lpv_lead y`, terminated by one bit) followed by the blocks `B_i = hv_B n (lpv_rest y) i` of
`n` bits (the path `σ = [σ₀, …, σ_a]`); the verifier checks that `B_0` has the bit `|sr|`, that
the blocks `B_0, …, B_a` are one-hot at pairwise distinct positions, that every block avoids the
forbidden pairs (rows `rest.drop n`) with all earlier blocks, that consecutive blocks are joined
by an arc (`pos` entry of `rest`), and that `B_a` has the bit `|tr|`.

* `pfv_pfLang_iff` (`Pnp/Karp/PathForbVerC.lean`): `PFLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ pfv_vres w y`;
* `pf_in_np`: `PFLang ∈ NP`, via `pfv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-- **PATH WITH FORBIDDEN PAIRS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem pf_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      PFLang := by
  classical
  have hrun := fun z => ((pfv_exec_ver z).mono (pfv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg pfv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg pfv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => pfv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => pfv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [pfv_pfLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.PathForb
