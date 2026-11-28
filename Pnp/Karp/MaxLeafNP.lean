import Pnp.Karp.MaxLeafVerC

/-!
# MAXIMUM LEAF SPANNING TREE ∈ NP (official definition)

The checking relation is `mlv_vres w y = true` (`Pnp/Karp/MaxLeafVer.lean`): with rows
`kr :: M`, `K = |kr|`, `n = |M|`, the certificate is read as a block `Lf` of `n` bits (the
claimed leaves), a block `B_0` of `n` bits (the root) and, for `i = 1, …, n - 1`, two blocks
`A_i`, `D_i` of `n` bits (the vertex `σᵢ` and its parent).  The verifier checks `K ≤ #Lf`, that
`B_0` and the `A_i` form a permutation, that every `D_i` is one-hot at an earlier vertex adjacent
to `σᵢ`, that `D_i ∉ Lf` for `i ≥ 2`, and for `n = 1` that `Lf` is empty (`mlv_res_iff`,
`mlv_sound`, `mlv_complete`).

* `mlv_lang_iff`: `MLLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ mlv_vres w y`;
* `ml_in_np`: `MLLang ∈ NP`, via `mlv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.MaxLeaf

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

theorem mlv_cert_bound (n L : ℕ) (h : n + 1 ≤ L) : 2 * n + 2 * (n - 1) * n ≤ L ^ 3 := by
  have h1 : 2 * n + 2 * (n - 1) * n ≤ 2 * (n * n) + 2 * n := by
    have : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
    rw [Nat.mul_assoc]
    omega
  have h2 : (n + 1) ^ 3 = n ^ 3 + 3 * (n * n) + 3 * n + 1 := by ring
  have h3 : (n + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left h 3
  have h4 : n * n = n ^ 2 := by ring
  omega

theorem mlv_lang_iff (w : List SatSym) :
    MLLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ mlv_vres w y = true := by
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  rcases hcw : clauses w with _ | ⟨kr, M⟩
  · simp only [MLLang, hcw, false_iff, not_exists, not_and]
    intro y _
    simp [mlv_vres, hcw]
  · simp only [MLLang, hcw]
    rw [hcw] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hL : M.length + 1 ≤ w.length := by omega
    simp only [mlv_vres, hcw, mlv_res_iff]
    by_cases hn : M.length = 0
    · constructor
      · rintro ⟨σ, p, -, -, hK⟩
        refine ⟨[], by simp, ?_, Or.inl hn⟩
        simp only [leafCnt, hn, List.range_zero, List.countP_nil] at hK
        omega
      · rintro ⟨y, -, hK, -⟩
        refine ⟨[], fun _ => 0, ?_, ?_, ?_⟩
        · rw [hn]; exact List.Perm.refl _
        · intro i h1 h2; simp at h2
        · rw [hn] at hK ⊢
          unfold leafCnt
          simp only [List.range_zero, List.countP_nil]
          simpa [hv_tk] using hK
    · constructor
      · rintro ⟨σ, p, hσ, hpar, hK⟩
        obtain ⟨y, hyl, hK', h0, hs, hf⟩ :=
          mlv_complete M M.length kr.length (by omega) σ p hσ hpar hK
        exact ⟨y, by rw [hyl]; exact mlv_cert_bound _ _ hL, hK', Or.inr ⟨h0, hs, hf⟩⟩
      · rintro ⟨y, -, hK, h | ⟨h0, hs, hf⟩⟩
        · exact absurd h hn
        · exact mlv_sound M M.length kr.length (by omega) y hK h0 hs hf

/-! ## Transfer to the official class -/

/-- **MAXIMUM LEAF SPANNING TREE ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem ml_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MLLang := by
  classical
  have hrun := fun z => ((mlv_exec_ver z).mono (mlv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg mlv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg mlv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => mlv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => mlv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [mlv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.MaxLeaf
