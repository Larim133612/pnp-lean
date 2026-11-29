import Pnp.Karp.SetCover3VerB
import Pnp.Karp.SetCoverNP

/-!
# SET COVER with sets of size ≤ 3 ∈ NP (official definition)

The checking relation is `s3v_vres w y = s3v_chk w && scv_vres w y`
(`Pnp/Karp/SetCover3VerB.lean`): the size check `s3v_chk_iff` and the SET COVER check
`scv_scLang_iff` (`Pnp/Karp/SetCoverNP.lean`).
-/

namespace Pnp.Karp.SetCover3

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover

theorem s3v_s3cLang_iff (w : List SatSym) :
    S3CLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ s3v_vres w y = true := by
  unfold S3CLang s3v_vres
  rw [scv_scLang_iff, ← s3v_chk_iff]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, y, hy, h2⟩; exact ⟨y, hy, h1, h2⟩
  · rintro ⟨y, hy, h1, h2⟩; exact ⟨h1, y, hy, h2⟩

/-- **SET COVER with sets of size ≤ 3 ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem s3c_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      S3CLang := by
  classical
  have hrun := fun z => ((s3v_exec_ver z).mono (s3v_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg s3v_ver) (tb 6 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg s3v_ver, 6, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => s3v_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => s3v_vres w y = true, 1, hR, fun w => ?_⟩
  rw [s3v_s3cLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.SetCover3
