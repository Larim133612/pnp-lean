import Pnp.Karp.DegTreeVerD
import Pnp.Karp.HPathNP

/-!
# DEGREE-CONSTRAINED SPANNING TREE ∈ NP (official definition)

The checking relation is `dcv_vres w y = true` (`Pnp/Karp/DegTreeVer.lean`): with rows
`kr :: M`, `K = |kr|`, `n = |M|`, the verifier accepts if `n = 0`; otherwise the certificate is
read as a block `B_0` of `n` bits (the root) and, for `i = 1, …, n - 1`, two slot blocks
`A_i`, `D_i` of `n K` bits (a slot of `σᵢ` and a slot of its parent; slot `v K + c` belongs to
`v`).  It checks that `B_0` and the vertices of the `A_i` form a permutation, that all slot
blocks are one-hot and pairwise distinct (this bounds every degree by `K`), that the parent
(the vertex of `D_i`) is an earlier vertex, and that it is adjacent to `σᵢ`
(`dcv_vres_iff`, `dcv_sound`, `dcv_complete`).

* `dcv_lang_iff`: `DCLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ dcv_vres w y`;
* `dc_in_np`: `DCLang ∈ NP`, via `dcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.DegTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

theorem dcv_cert_bound (n K L : ℕ) (h : n + K + 1 ≤ L) :
    n + 2 * (n - 1) * (n * K) ≤ L ^ 3 := by
  have h1 : 2 * (n - 1) * (n * K) ≤ 2 * (n * (n * K)) := by
    have : n - 1 ≤ n := Nat.sub_le n 1
    have := Nat.mul_le_mul_right (n * K) this
    nlinarith
  have h2 : (n + K + 1) ^ 3 = n + 2 * (n * (n * K)) + (n ^ 3 + K ^ 3 + 1 + n * n * K +
      3 * n ^ 2 + 3 * n * K ^ 2 + 3 * K ^ 2 + 2 * n + 3 * K + 6 * n * K) := by ring
  have h3 : (n + K + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left h 3
  omega

theorem dcv_lang_iff (w : List SatSym) :
    DCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ dcv_vres w y = true := by
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  rcases hcw : clauses w with _ | ⟨kr, M⟩
  · simp only [DCLang, hcw, false_iff, not_exists, not_and]
    intro y _
    simp [dcv_vres, hcw]
  · simp only [DCLang, hcw]
    rw [hcw] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hL : M.length + kr.length + 1 ≤ w.length := by omega
    simp only [dcv_vres_iff w _ kr M hcw]
    by_cases hn : M.length = 0
    · refine ⟨fun _ => ⟨[], by simp, Or.inl hn⟩, fun _ => ⟨[], fun _ => 0, ?_, ?_, ?_⟩⟩
      · rw [hn]; exact List.Perm.refl _
      · intro i h1 h2; simp at h2
      · intro v hv; omega
    · constructor
      · rintro ⟨σ, p, hσ, hpar, hdeg⟩
        obtain ⟨y, hyl, h0, hs⟩ :=
          dcv_complete M M.length kr.length (by omega) σ p hσ hpar hdeg
        exact ⟨y, by rw [hyl]; exact dcv_cert_bound _ _ _ hL, Or.inr ⟨h0, hs⟩⟩
      · rintro ⟨y, -, h | ⟨h0, hs⟩⟩
        · exact absurd h hn
        · exact dcv_sound M M.length kr.length (by omega) y h0 hs

/-! ## Transfer to the official class -/

/-- **DEGREE-CONSTRAINED SPANNING TREE ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem dc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      DCLang := by
  classical
  have hrun := fun z => ((dcv_exec_ver z).mono (dcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg dcv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg dcv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => dcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => dcv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [dcv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.DegTree
