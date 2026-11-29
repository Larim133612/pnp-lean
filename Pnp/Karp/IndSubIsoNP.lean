import Pnp.Karp.IndSubIsoVerA

/-!
# INDUCED SUBGRAPH ISOMORPHISM ∈ NP (official definition)

The checking relation is `isv_res w y = true` (`Pnp/Karp/IndSubIsoVer.lean`,
`Pnp/Karp/IndSubIsoVerB.lean`, `Pnp/Karp/IndSubIsoVerA.lean`): for `clauses w = hr :: rest`, `h = |hr|`, host graph
`G = rest.drop h` with `n = |G|` vertices, the certificate is read as `h` blocks of `n` bits,
the one-hot codes of the images `f i`; the verifier checks that the blocks code an injective
map into `[0, n)` and that for every `i ≠ j` the pattern entry `(i, j)` is an edge iff `(f i, f j)` is a host edge.

* `isv_lang_iff`: `ISILang w ↔ ∃ y, |y| ≤ |w|^2 ∧ isv_res w y`;
* `isi_in_np`: `ISILang ∈ NP`, via `isv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.IndSubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem isv_lang_iff (w : List SatSym) :
    ISILang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ isv_res w y = true := by
  classical
  have hcl := Clique.length_clauses_le w
  have htw : (trunc w).length ≤ w.length := length_trunc_le w
  unfold ISILang
  simp only [isv_res_iff]
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp
  have hl : hr.length ≤ w.length := by
    have : (trunc w) = (hr ++ [sep]) ++ rest.flatMap (· ++ [sep]) := by
      simp [trunc, hc]
    have := congrArg List.length this
    simp at this; omega
  rw [hc] at hcl
  simp only [List.length_cons] at hcl
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have hn : n ≤ w.length := by simp only [n, G, List.length_drop]; omega
  constructor
  · rintro ⟨f, hf, hinj, hedge⟩
    set y : Str := (List.range (h * n)).map fun p => decide (f (p / n) = p % n) with hy
    have hB : ∀ i < h, ∀ v, (hv_B n y i).getD v false = decide (v = f i) := by
      intro i hi v
      rw [hv_B_bit]
      by_cases hv : v < n
      · have hp' : i * n + v < h * n := by nlinarith
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
          Option.map_some, Option.getD_some]
        have hn0 : 0 < n := by omega
        rw [show (i * n + v) / n = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
            show (i * n + v) % n = v by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
        simp [hv, eq_comm]
      · have : f i < n := hf i hi
        simp only [hv, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    refine ⟨y, ?_, ⟨hr, rest, rfl, fun i hi => ⟨?_, fun j hj hne => ?_⟩⟩⟩
    · simp only [y, List.length_map, List.length_range]
      have : h * n ≤ w.length * w.length := Nat.mul_le_mul hl hn
      nlinarith
    · rw [hv_permOk_iff]
      refine ⟨f i, hB i hi, ?_⟩
      rcases e : (hv_Sacc n y i).getD (f i) false
      · rfl
      · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n y i (f i)).1 e
        rw [hB i' (by omega), decide_eq_true_iff] at h'
        have := hinj i hi i' (by omega) h'
        omega
    · rw [hv_goS_iff]
      constructor
      · intro hp
        exact ⟨f i, f j, by rw [hB i hi]; simp, by rw [hB j hj]; simp, (hedge i hi j hj hne).1 hp⟩
      · rintro ⟨u, v, hu, hv, he⟩
        rw [hB i hi, decide_eq_true_iff] at hu
        rw [hB j hj, decide_eq_true_iff] at hv
        subst hu hv
        exact (hedge i hi j hj hne).2 he
  · rintro ⟨y, -, hr', rest', e, H⟩
    injection e with e1 e2
    subst e1 e2
    have hex : ∀ i, i < h → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
        (hv_Sacc n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi).1
    choose! f hf1 hf2 using hex
    have hlt : ∀ i < h, f i < n := by
      intro i hi
      have := hf1 i hi (f i)
      rw [hv_B_bit] at this
      simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1
    have hbit : ∀ i < h, ∀ v, (hv_B n y i).getD v false = true ↔ v = f i := by
      intro i hi v; rw [hf1 i hi]; simp
    refine ⟨f, hlt, fun i hi j hj hij => ?_, fun i hi j hj hne => ?_⟩
    · by_contra hne
      wlog hji : j < i generalizing i j
      · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
      have hb : (hv_B n y j).getD (f i) false = true := by rw [hf1 j hj, hij]; simp
      have := (hv_Sacc_bit n y i (f i)).2 ⟨j, hji, hb⟩
      rw [hf2 i hi] at this
      exact absurd this (by simp)
    · rw [(H i hi).2 j hj hne, hv_goS_iff]
      constructor
      · rintro ⟨u, v, hu, hv, he⟩
        rw [hbit i hi] at hu
        rw [hbit j hj] at hv
        subst hu hv
        exact he
      · intro he
        exact ⟨f i, f j, (hbit i hi _).2 rfl, (hbit j hj _).2 rfl, he⟩

/-! ## Transfer to the official class -/

/-- **INDUCED SUBGRAPH ISOMORPHISM ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem isi_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      ISILang := by
  classical
  have hrun := fun z => ((isv_exec_ver z).mono (siv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg isv_ver) (tb 14 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg isv_ver, 14, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => isv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => isv_res w y = true, 2, hR, fun w => ?_⟩
  rw [isv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.IndSubIso
