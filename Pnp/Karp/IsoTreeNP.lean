import Pnp.Karp.IsoTreeVerE

/-!
# ISOMORPHIC SPANNING TREE ∈ NP (official definition)

The checking relation is `isv_vres w y = true` (`Pnp/Karp/IsoTreeVerB.lean`): for
`clauses w = hr :: rest`, `n = |hr|`, the certificate is read as `n` blocks `F_u` of `n` bits (the
bijection `f`), a block `B_0` (the root `σ₀`) and, for `i = 1, …, n - 1`, two blocks `A_i`, `D_i`
(the vertex `σᵢ` and its parent).  The verifier accepts if `n = 0`; otherwise it checks that the
`F_u` form a permutation, that `B_0` and the `A_i` form a permutation, that every `D_i` is
one-hot at an earlier vertex joined to `σᵢ` by an edge of `T`, that `T` has no loop at `σ₀` and no
edge from `σᵢ` to an earlier vertex other than `D_i` (or to itself), and that `f σᵢ`, `f D_i` are
joined in `G` (`isv_res_iff`, `isv_sound`, `isv_complete`).

* `isv_lang_iff`: `ISTLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ isv_vres w y`;
* `ist_in_np`: `ISTLang ∈ NP`, via `isv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

theorem isv_cert_bound (n L : ℕ) (h : n + 1 ≤ L) : n * n + n + 2 * (n - 1) * n ≤ L ^ 3 := by
  have h1 : n * n + n + 2 * (n - 1) * n ≤ 3 * (n * n) + n := by
    have : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
    rw [Nat.mul_assoc]
    omega
  have h2 : (n + 1) ^ 3 = n ^ 3 + 3 * (n * n) + 3 * n + 1 := by ring
  have h3 : (n + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left h 3
  omega

theorem isv_lang_iff (w : List SatSym) :
    ISTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ isv_vres w y = true := by
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  rcases hcw : clauses w with _ | ⟨hr, rest⟩
  · simp only [ISTLang, hcw, reduceCtorEq, false_and, exists_false, false_iff, not_exists,
      not_and]
    intro y _
    simp [isv_vres, hcw]
  · have e : ISTLang w ↔ IsTreeR hr.length (rest.drop hr.length) ∧
        ∃ f : ℕ → ℕ, ((List.range hr.length).map f).Perm (List.range hr.length) ∧
          ∀ u < hr.length, ∀ v < hr.length, adjR (rest.drop hr.length) u v →
            adjR (rest.take hr.length) (f u) (f v) := by
      simp only [ISTLang, hcw, List.cons.injEq]
      constructor
      · rintro ⟨hr', rest', ⟨rfl, rfl⟩, h⟩; exact h
      · intro h; exact ⟨hr, rest, ⟨rfl, rfl⟩, h⟩
    rw [e]
    rw [hcw] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hL : hr.length + 1 ≤ w.length := by omega
    simp only [isv_vres, hcw, isv_res_iff]
    set n := hr.length
    by_cases hn : n = 0
    · refine ⟨fun _ => ⟨[], by simp, Or.inl hn⟩, fun _ => ⟨⟨[], fun _ => 0, ?_, ?_, ?_⟩, id, ?_, ?_⟩⟩
      · rw [hn]; exact List.Perm.refl _
      · intro i h1 h2; simp at h2
      · intro u hu; omega
      · rw [hn]; exact List.Perm.refl _
      · intro u hu; omega
    · constructor
      · rintro ⟨⟨σ, p, hσ, hpar, hall⟩, f, hf, hmap⟩
        obtain ⟨y, hyl, h1, h2, h3, h4⟩ :=
          isv_complete rest n (by omega) σ p hσ hpar hall f hf hmap
        exact ⟨y, by rw [hyl]; exact isv_cert_bound _ _ hL, Or.inr ⟨h1, h2, h3, h4⟩⟩
      · rintro ⟨y, -, h | ⟨h1, h2, h3, h4⟩⟩
        · exact absurd h hn
        · exact isv_sound rest n (by omega) y h1 h2 h3 h4

/-! ## Transfer to the official class -/

/-- **ISOMORPHIC SPANNING TREE ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem ist_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      ISTLang := by
  classical
  have hrun := fun z => ((isv_exec_ver z).mono (isv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg isv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg isv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => isv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => isv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [isv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.IsoTree
