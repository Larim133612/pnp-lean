import Pnp.Karp.BipTDSVerA
import Pnp.Karp.BipDSNP
import Pnp.Karp.TotDSNP

/-!
# bipartite TOTAL DOMINATING SET ∈ NP (official definition)

The checking relation is `btv_vres w y = true` (`Pnp/Karp/BipTDSVerA.lean`): the first `n`
bits of `y` (padded) are a colouring, proper iff `bdv_ok C rows C` (`bdv_ok_iff`), and the
rest `y.drop n` is a TOTAL DOMINATING SET certificate (`tdv_vres`, `tdv_tdsLang_iff`).

* `btv_vres_pad`: `tdv_vres` only reads the first `n` certificate bits;
* `btdsLang_iff`: `BTDSLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ btv_vres w y`;
* `btds_in_np`: `BTDSLang ∈ NP`.
-/

namespace Pnp.Karp.BipTDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.BipDS Pnp.Karp.TotDS

theorem btv_vres_pad (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hc : clauses w = kr :: rows) (y : Str) :
    tdv_vres w (hsv_pad y rows.length) = tdv_vres w y := by
  unfold tdv_vres
  rw [hc]
  simp only [bdv_pad_pad, bdv_dm_pad]

theorem btdsLang_iff (w : List SatSym) :
    BTDSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ btv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold BTDSLang btv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [TDSLang, hc]
  · rw [hc] at hcl
    simp only [List.length_cons] at hcl
    set n := rows.length
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨c, hcol⟩, hds⟩
      obtain ⟨y0, hy0l, hy0⟩ := (tdv_tdsLang_iff w).1 hds
      let y : Str := (List.range n).map c ++ y0
      have hl1 : ((List.range n).map c).length = n := by simp
      have hC : ∀ u < n, (hsv_pad y n).getD u false = c u := by
        intro u hu
        rw [hsv_pad_getD, List.getD_append _ _ _ _ (by rw [hl1]; exact hu)]
        simp [hu, List.getD_eq_getElem?_getD]
      refine ⟨y, ?_, ?_, ?_⟩
      · simp only [y, List.length_append, hl1]
        have : 2 * w.length ≤ w.length * w.length + 1 := by nlinarith
        rw [sq]; omega
      · rw [bdv_ok_iff]
        intro u hu v hv he
        rw [hsv_pad_length] at hv
        rw [hC u hu, hC v hv]
        exact hcol v hv u hu (Or.inr he)
      · rw [show y.drop n = y0 from List.drop_left' hl1]
        exact hy0
    · rintro ⟨y, -, hok, hds⟩
      rw [bdv_ok_iff] at hok
      refine ⟨⟨fun u => (hsv_pad y n).getD u false, fun u hu v hv hadj => ?_⟩, ?_⟩
      · have hn : (hsv_pad y rows.length).length = rows.length := hsv_pad_length _ _
        have hn' : (hsv_pad y n).length = n := hsv_pad_length _ _
        rcases hadj with h | h
        · exact Ne.symm (hok u hu v (by omega) h)
        · exact hok v hv u (by omega) h
      · refine (tdv_tdsLang_iff w).2 ⟨hsv_pad (y.drop n) n, ?_, ?_⟩
        · rw [hsv_pad_length]; omega
        · rw [btv_vres_pad w kr rows hc]; exact hds

/-- **TOTAL DOMINATING SET in bipartite graphs ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem btds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BTDSLang := by
  classical
  have hrun := fun z => ((btv_exec_ver z).mono (bdv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg btv_ver) (tb 7 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg btv_ver, 7, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => btv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => btv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [btdsLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BipTDS
