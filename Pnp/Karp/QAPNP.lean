import Pnp.Karp.QAPVerC
import Pnp.Karp.TspNP

/-!
# QUADRATIC ASSIGNMENT (unary) ∈ NP (official definition)

The checking relation is `qv_res w y = true` (`Pnp/Karp/QAPVer.lean` … `QAPVerC.lean`): for
`clauses w = br :: nr :: rest`, `h = |nr|` facilities, cost rows `C = rest.take h`, distance
matrix `D = rest.drop h` on `n = |D|` locations, the certificate is read as `h` blocks of `n`
bits, the one-hot codes of the images `f i`; the verifier checks that the blocks code an
injective map into `[0, n)` and, with a unary budget counter `|br|`, that
`Σ_{i ≠ j} c_ij · d_{f i, f j} ≤ |br|` (for each unit of `c_ij` it extracts the chunk
`d_{f i, f j}` and decrements the counter once per symbol, rejecting on underflow).

* `qv_lang_iff`: `QAPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ qv_res w y`;
* `qap_in_np`: `QAPLang ∈ NP`, via `qv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.QAP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso Pnp.Karp.Tsp

theorem qv_cost_eq (h n : ℕ) (C D : List (List SatSym)) (y : Str) (f : ℕ → ℕ)
    (hB : ∀ i < h, ∀ v, (hv_B n y i).getD v false = decide (v = f i)) :
    qv_cost h C D (hv_B n y) = qcost h C D f := by
  unfold qv_cost qcost
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  rw [List.mem_range] at hi hj
  rw [tv_goE_hot (hv_B n y j) (f j) (hB j hj) D (hv_B n y i) (f i) (hB i hi)]
  rfl

theorem qv_lang_iff (w : List SatSym) :
    QAPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ qv_res w y = true := by
  classical
  have hcl := Clique.length_clauses_le w
  unfold QAPLang
  simp only [qv_res_iff]
  rcases hc : clauses w with _ | ⟨br, _ | ⟨nr, rest⟩⟩
  · simp
  · simp
  have hl : nr.length ≤ w.length := by
    have : (trunc w) = (br ++ [sep]) ++ (nr ++ [sep]) ++ rest.flatMap (· ++ [sep]) := by
      simp [trunc, hc]
    have := congrArg List.length this
    have htw : (trunc w).length ≤ w.length := length_trunc_le w
    simp at this; omega
  rw [hc] at hcl
  simp only [List.length_cons] at hcl
  set h := nr.length
  set D := rest.drop h
  set n := D.length
  have hn : n ≤ w.length := by simp only [n, D, List.length_drop]; omega
  constructor
  · rintro ⟨f, hf, hinj, hcost⟩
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
    refine ⟨y, ?_, ⟨br, nr, rest, rfl, fun i hi => ?_, ?_⟩⟩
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
    · rw [qv_cost_eq h n _ D y f hB]; exact hcost
  · rintro ⟨y, -, br', nr', rest', e, H, hcost⟩
    injection e with e1 e2
    injection e2 with e2 e3
    subst e1 e2 e3
    have hex : ∀ i, i < h → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
        (hv_Sacc n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi)
    choose! f hf1 hf2 using hex
    have hlt : ∀ i < h, f i < n := by
      intro i hi
      have := hf1 i hi (f i)
      rw [hv_B_bit] at this
      simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1
    refine ⟨f, hlt, fun i hi j hj hij => ?_, ?_⟩
    · by_contra hne
      wlog hji : j < i generalizing i j
      · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
      have hb : (hv_B n y j).getD (f i) false = true := by rw [hf1 j hj, hij]; simp
      have := (hv_Sacc_bit n y i (f i)).2 ⟨j, hji, hb⟩
      rw [hf2 i hi] at this
      exact absurd this (by simp)
    · rw [← qv_cost_eq h n _ D y f hf1]; exact hcost

/-! ## Transfer to the official class -/

/-- **QUADRATIC ASSIGNMENT (unary) ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem qap_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      QAPLang := by
  classical
  have hrun := fun z => ((qv_exec_ver z).mono (qv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg qv_ver) (tb 15 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg qv_ver, 15, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => qv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => qv_res w y = true, 2, hR, fun w => ?_⟩
  rw [qv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.QAP
