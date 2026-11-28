import Pnp.Karp.DisjPathsVerD

/-!
# DISJOINT CONNECTING PATHS ∈ NP (official definition)

The checking relation is `dpv_res w y = true` (`Pnp/Karp/DisjPathsVerC.lean`): for the rows
`hr :: rest` of `w` (`n = |hr|`) and every pair row `r` of `rest.drop n` in turn, the verifier
checks that `r` has exactly two `pos` symbols, at `a < b` (`dpv_par`), and reads from the
certificate a path: a unary number `k` (`1^k 0`) and `k + 2` blocks of `n` bits, which must be
one-hot at pairwise distinct positions and distinct from all blocks of the earlier paths, the
first with bit `a`, the last with bit `b`, consecutive ones joined by an edge of the graph
`rest.take n` (`dpv_pathF`, `Pnp/Karp/DisjPathsVerA.lean`).

* `dpv_dpLang_iff` (`Pnp/Karp/DisjPathsVerD.lean`):
  `DPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ dpv_res w y`;
* `dpv_exec_ver` (`Pnp/Karp/DisjPathsVerC.lean`): the verifier program runs in time
  `dpv_Tver |z| = 1000 (|z| + 2)^4`;
* `dp_in_np`: `DPLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-- **DISJOINT CONNECTING PATHS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem dp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      DPLang := by
  classical
  have hrun := fun z => ((dpv_exec_ver z).mono (dpv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg dpv_ver) (tb 14 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg dpv_ver, 14, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => dpv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => dpv_res w y = true, 2, hR, fun w => ?_⟩
  rw [dpv_dpLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.DisjPaths
