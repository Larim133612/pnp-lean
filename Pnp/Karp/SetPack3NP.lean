import Pnp.Karp.SetPack3VerA
import Pnp.Karp.SetPackNP

/-!
# SET PACKING with sets of size ≤ 3 ∈ NP (official definition)

The checking relation is `s3pv_vres w y = s3v_chk w && spkv_vres w y`
(`Pnp/Karp/SetPack3VerA.lean`): the size check `s3v_chk_iff` (M141) and the SET PACKING check
`spkv_spLang_iff` (`Pnp/Karp/SetPackNP.lean`).
-/

namespace Pnp.Karp.SetPack3

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover Pnp.Karp.SetCover3 Pnp.Karp.SetPacking

theorem s3pv_s3pLang_iff (w : List SatSym) :
    S3PLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ s3pv_vres w y = true := by
  unfold S3PLang s3pv_vres
  rw [spkv_spLang_iff, ← s3v_chk_iff]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, y, hy, h2⟩; exact ⟨y, hy, h1, h2⟩
  · rintro ⟨y, hy, h1, h2⟩; exact ⟨h1, y, hy, h2⟩

/-- **SET PACKING with sets of size ≤ 3 ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem s3p_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      S3PLang := by
  classical
  have hrun := fun z => ((s3pv_exec_ver z).mono (s3pv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg s3pv_ver) (tb 6 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg s3pv_ver, 6, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => s3pv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => s3pv_vres w y = true, 1, hR, fun w => ?_⟩
  rw [s3pv_s3pLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.SetPack3
