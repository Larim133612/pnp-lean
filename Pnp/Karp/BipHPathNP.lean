import Pnp.Karp.BipHPathVerA
import Pnp.Karp.BipHamNP
import Pnp.Karp.HPathNP

/-!
# bipartite HAMILTONIAN PATH ∈ NP (official definition)

The checking relation is `bpv_vres w y = true` (`Pnp/Karp/BipHPathVerA.lean`): with
`n = |clauses w|`, the first `n²` bits of `y` are a HAMILTONIAN PATH certificate (`pv2_vres`,
`Pnp/Karp/HPathNP.lean`), and the colour vector `bhv_col n y` (the next `n` bits, padded with
`false`) is proper (`bhv_cres`, `Pnp/Karp/BipHamNP.lean`).

* `bpv_pv2_congr`: `pv2_vres w y` depends only on the first `n²` bits of `y`;
* `bhpathLang_iff`: `BHPathLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ bpv_vres w y`;
* `bhpath_in_np`: `BHPathLang ∈ NP`.
-/

namespace Pnp.Karp.BipHPath

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.BipHam

theorem bpv_pv2_congr (w : List SatSym) (y y' : Str)
    (h : ∀ p < (clauses w).length * (clauses w).length, y.getD p false = y'.getD p false) :
    pv2_vres w y = pv2_vres w y' := by
  set n := (clauses w).length
  have hB : ∀ i < n, hv_B n y i = hv_B n y' i := by
    intro i hi
    unfold hv_B
    refine bhv_tk_congr n _ _ fun u hu => ?_
    rw [bhv_getD_drop, bhv_getD_drop]
    exact h _ (by nlinarith)
  have hS : ∀ i ≤ n, hv_Sacc n y i = hv_Sacc n y' i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [hv_Sacc, hv_Sacc, hB i (by omega), ih (by omega)]
  rw [Bool.eq_iff_iff, pv2_vres_iff, pv2_vres_iff]
  refine or_congr_right (forall_congr' fun i => imp_congr_right fun hi => ?_)
  rw [hB i hi, hS i hi.le]
  exact and_congr_right fun _ => imp_congr_right fun hi1 => by rw [hB _ hi1]

/-! ## Short certificates -/

theorem bhpathLang_iff (w : List SatSym) :
    BHPathLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ bpv_vres w y = true := by
  have hcl := length_clauses_le w
  set n := (clauses w).length with hn
  unfold BHPathLang bpv_vres
  simp only [Bool.and_eq_true, bhv_cres_iff]
  constructor
  · rintro ⟨⟨c, hc⟩, hU⟩
    obtain ⟨y0, -, hy0⟩ := (uhpathLang_iff w).1 hU
    let c' : ℕ → Bool := fun u => c u != c 0
    have hc' : ∀ u < n, ∀ v < n, adjU w u v → c' u ≠ c' v := by
      intro u hu v hv huv
      have := hc u hu v hv huv
      simp only [c']
      revert this
      cases c u <;> cases c v <;> cases c 0 <;> simp
    let K : Str := if n = 1 then [] else (List.range n).map c'
    let y : Str := hv_tk (n * n) y0 ++ K
    have hl1 : (hv_tk (n * n) y0).length = n * n := hv_length_tk _ _
    have hcol : ∀ u < n, (bhv_col n y).getD u false = c' u := by
      intro u hu
      rw [bhv_col, List.drop_left' hl1, hv_getD_tk]
      by_cases h1 : n = 1
      · have : u = 0 := by omega
        subst this
        simp [K, h1, c']
      · simp [K, h1, hu, List.getD_eq_getElem?_getD]
    refine ⟨y, ?_, ⟨fun u hu v hv he => ?_, ?_⟩⟩
    · simp only [y, List.length_append, hl1]
      have hK : K.length = if n = 1 then 0 else n := by
        by_cases h1 : n = 1 <;> simp [K, h1]
      rw [hK]
      have e3 : w.length ^ 3 = w.length * w.length * w.length := by ring
      rw [e3]
      by_cases h1 : n = 1
      · rw [if_pos h1, h1]
        have : 1 ≤ w.length := by omega
        have : 1 ≤ w.length * w.length := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
      · rw [if_neg h1]
        rcases Nat.lt_or_ge n 2 with h2 | h2
        · have : n = 0 := by omega
          rw [this]; simp
        · have : n * n ≤ w.length * w.length := Nat.mul_le_mul hcl hcl
          have : 2 ≤ w.length := by omega
          nlinarith
    · rw [hcol u hu, hcol v hv]
      exact hc' u hu v hv (Or.inl he)
    · rw [bpv_pv2_congr w y y0 fun p hp => ?_]
      · exact hy0
      · have hp' : p < n * n := hp
        rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hp'), hv_getD_tk]
        simp [hp']
  · rintro ⟨y, -, hC, hH⟩
    refine ⟨⟨fun u => (bhv_col n y).getD u false, fun u hu v hv hadj => ?_⟩, ?_⟩
    · rcases hadj with h | h
      · exact hC u hu v hv h
      · exact Ne.symm (hC v hv u hu h)
    · refine (uhpathLang_iff w).2 ⟨hv_tk (n * n) y, ?_, ?_⟩
      · rw [hv_length_tk, sq]; exact Nat.mul_le_mul hcl hcl
      · rw [bpv_pv2_congr w _ y fun p hp => ?_]
        · exact hH
        · have hp' : p < n * n := hp
          rw [hv_getD_tk]; simp [hp']

/-! ## Transfer to the official class -/

/-- **bipartite HAMILTONIAN PATH ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem bhpath_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BHPathLang := by
  classical
  have hrun := fun z => ((bpv_exec_ver z).mono (bhv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg bpv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg bpv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => bpv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => bpv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [bhpathLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BipHPath
