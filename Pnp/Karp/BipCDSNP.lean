import Pnp.Karp.BipCDSVerA
import Pnp.Karp.BipDSNP

/-!
# CONNECTED DOMINATING SET in bipartite graphs ∈ NP (official definition)

The checking relation is `bcv_vres w y = true` (`Pnp/Karp/BipCDSVerA.lean`): the first `n` bits
of `y` are a 2-colouring checked by `bdv_chk` (M130), the rest is a certificate of the
CONNECTED DOMINATING SET verifier (M135).

* `bcdsLang_iff`: `BCDSLang w ↔ ∃ y, |y| ≤ |w|³ ∧ bcv_vres w y`;
* `bcds_in_np`: `BCDSLang ∈ NP`, via `bcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.BipCDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.BipDS Pnp.Karp.ConnDS

theorem bcdsLang_iff (w : List SatSym) :
    BCDSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ bcv_vres w y = true := by
  unfold BCDSLang bcv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [CDSLang, hc]
  · have hle := cdv_rows_le w kr rows hc
    set n := rows.length
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨c, hcol⟩, hds⟩
      obtain ⟨y0, hy0l, hy0⟩ := (cdv_lang_iff w).1 hds
      let y : Str := (List.range n).map c ++ y0
      have hl1 : ((List.range n).map c).length = n := by simp
      have hC : ∀ u < n, (hsv_pad y n).getD u false = c u := by
        intro u hu
        rw [hsv_pad_getD, List.getD_append _ _ _ _ (by rw [hl1]; exact hu)]
        simp [hu, List.getD_eq_getElem?_getD]
      refine ⟨y, ?_, ?_, ?_⟩
      · simp only [y, List.length_append, hl1]
        have h1 : w.length ^ 2 * 1 ≤ w.length ^ 2 * (w.length - 1 + 1) := by
          apply Nat.mul_le_mul_left; omega
        have h2 : w.length - 1 ≤ w.length ^ 2 * (w.length - 1) := by
          have : 1 ≤ w.length ^ 2 := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have e : w.length ^ 3 = w.length ^ 2 * (w.length - 1 + 1) := by
          rw [Nat.sub_add_cancel (by omega)]; ring
        rw [e, Nat.mul_add, mul_one]
        omega
      · rw [bdv_ok_iff]
        intro u hu v hv he
        rw [hsv_pad_length] at hv
        rw [hC u hu, hC v hv]
        exact hcol v hv u hu (Or.inr he)
      · rw [show y.drop n = y0 from List.drop_left' hl1]
        exact hy0
    · rintro ⟨y, -, hok, hds⟩
      rw [bdv_ok_iff] at hok
      refine ⟨⟨fun u => (hsv_pad y n).getD u false, fun u hu v hv hadj => ?_⟩,
        cdv_sound w _ hds⟩
      have hn : (hsv_pad y rows.length).length = rows.length := hsv_pad_length _ _
      have hn' : (hsv_pad y n).length = n := hsv_pad_length _ _
      rcases hadj with h | h
      · exact Ne.symm (hok u hu v (by omega) h)
      · exact hok v hv u (by omega) h

/-- **CONNECTED DOMINATING SET in bipartite graphs ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem bcds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BCDSLang := by
  classical
  have hrun := fun z => ((bcv_exec_ver z).mono (cdv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg bcv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg bcv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => bcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => bcv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [bcdsLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BipCDS
