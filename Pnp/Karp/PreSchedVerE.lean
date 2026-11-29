import Pnp.Karp.PreSchedVerD

/-!
# PREEMPTIVE SCHEDULING ∈ NP: the meaning of the verifier

* `psv_pass_eq`: a pass in closed form;
* `psv_mainO_eq`: the passes in closed form (`psv_g y N s j`: the number of slots `< s` of task
  `j` in the certificate, bit `s * N + j`);
* `psv_vres_iff`: the answer of the verifier.
-/

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## Bits -/

/-- The number of set bits among the first `n` bits of `R`. -/
def psv_cnt (R : Str) (n : ℕ) : ℕ := ((List.range n).filter fun j => R.getD j false).length

theorem psv_getD_tail (R : Str) (j : ℕ) : R.tail.getD j false = R.getD (j + 1) false := by
  cases R <;> simp

theorem psv_headD (R : Str) : R.headD false = R.getD 0 false := by
  cases R <;> simp

theorem psv_cnt_succ (R : Str) (n : ℕ) :
    psv_cnt R (n + 1) = (if R.headD false then 1 else 0) + psv_cnt R.tail n := by
  unfold psv_cnt
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, psv_headD]
  have e : ((fun j => R.getD j false) ∘ Nat.succ) = fun j => R.tail.getD j false := by
    funext j; simp [psv_getD_tail]
  rw [e]
  split_ifs <;> simp_all <;> omega

theorem psv_cl_iff : ∀ (r : List SatSym) (Y : Str),
    psv_cl r Y = true ↔ ∀ j, r.getD j zero = pos → Y.getD j true = true
  | [], Y => by simp [psv_cl]
  | s :: r, Y => by
    rw [psv_cl, Bool.and_eq_true, psv_cl_iff r Y.tail]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases j with _ | j
      · simp only [List.getD_cons_zero] at hj
        subst hj
        cases Y <;> simp_all [isPos]
      · have := h2 j (by simpa using hj)
        cases Y <;> simp_all
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · cases s <;> simp only [isPos, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
        have := h 0 (by simp)
        cases Y <;> simp_all
      · have := h (j + 1) (by simpa using hj)
        cases Y <;> simp_all

/-! ## A pass in closed form -/

theorem psv_pass_eq (C : Str) : ∀ (T : List (List SatSym × List SatSym)) (f : ℕ → ℕ) (R : Str)
    (k : ℕ), psv_pass C T ((List.range T.length).map f) R k =
      if (∀ j < T.length, R.getD j false = true →
          f j ≠ 0 ∧ psv_cl (T.getD j ([], [])).1 C = true) ∧ psv_cnt R T.length ≤ k
      then some ((List.range T.length).map (fun j => f j - if R.getD j false then 1 else 0),
        R.drop T.length, k - psv_cnt R T.length)
      else none
  | [], f, R, k => by simp [psv_pass, psv_cnt]
  | t :: T, f, R, k => by
    have hr : (List.range (T.length + 1)).map f =
        f 0 :: (List.range T.length).map (fun j => f (j + 1)) := by
      rw [List.range_succ_eq_map]; simp [List.map_map, Function.comp_def]
    rw [List.length_cons, hr, psv_pass_cons]
    have ih := psv_pass_eq C T (fun j => f (j + 1)) R.tail
    have hc : (∀ j < T.length + 1, R.getD j false = true →
        f j ≠ 0 ∧ psv_cl ((t :: T).getD j ([], [])).1 C = true) ↔
        ((R.headD false = true → f 0 ≠ 0 ∧ psv_cl t.1 C = true) ∧
          (∀ j < T.length, R.tail.getD j false = true →
            f (j + 1) ≠ 0 ∧ psv_cl (T.getD j ([], [])).1 C = true)) := by
      constructor
      · intro h
        refine ⟨fun h0 => ?_, fun j hj hR => ?_⟩
        · have := h 0 (by omega) (by rw [← psv_headD]; exact h0); simpa using this
        · have := h (j + 1) (by omega) (by rw [← psv_getD_tail]; exact hR); simpa using this
      · rintro ⟨h0, h⟩ j hj hR
        rcases j with _ | j
        · simpa using h0 (by rw [psv_headD]; exact hR)
        · simpa using h j (by omega) (by rw [psv_getD_tail]; exact hR)
    have hdrop : R.drop (T.length + 1) = R.tail.drop T.length := by cases R <;> simp
    have hlist : (List.range (T.length + 1)).map (fun j => f j - if R.getD j false then 1 else 0) =
        (f 0 - if R.headD false then 1 else 0) :: (List.range T.length).map
          (fun j => f (j + 1) - if R.tail.getD j false then 1 else 0) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, psv_getD_tail, psv_headD]
    simp only [hc, psv_cnt_succ, hdrop, hlist, ih]
    cases hR : R.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte, false_implies, true_and, Nat.zero_add,
        Nat.sub_zero]
      by_cases h : (∀ j < T.length, R.tail.getD j false = true →
          f (j + 1) ≠ 0 ∧ psv_cl (T.getD j ([], [])).1 C = true) ∧ psv_cnt R.tail T.length ≤ k
      · rw [if_pos h, if_pos h]
        simp
      · rw [if_neg h, if_neg h]
        rfl
    · simp only [if_true, true_implies]
      by_cases h0 : f 0 = 0
      · rw [if_pos h0, if_neg (fun h' => h'.1.1.1 h0)]
      · rw [if_neg h0]
        by_cases hk : k = 0
        · rw [if_pos hk, if_neg (fun h' => by omega)]
        · rw [if_neg hk]
          by_cases hcl : psv_cl t.1 C = true
          · rw [if_pos hcl]
            by_cases h : (∀ j < T.length, R.tail.getD j false = true →
                f (j + 1) ≠ 0 ∧ psv_cl (T.getD j ([], [])).1 C = true) ∧
                psv_cnt R.tail T.length ≤ k - 1
            · rw [if_pos h, if_pos ⟨⟨⟨h0, hcl⟩, h.1⟩, by omega⟩]
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
                true_and, and_true]
              omega
            · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.2, by omega⟩)]
              rfl
          · rw [if_neg hcl, if_neg (fun h' => hcl h'.1.1.2)]

/-! ## The passes in closed form -/

/-- The length of task `j`. -/
def psv_lj (T : List (List SatSym × List SatSym)) (j : ℕ) : ℕ := (T.getD j ([], [])).2.length

/-- The number of slots `< s` of task `j`. -/
def psv_g (y : Str) (N s j : ℕ) : ℕ :=
  ((Finset.range s).filter fun s' => y.getD (s' * N + j) false = true).card

/-- The counters after `s` passes. -/
def psv_cur (T : List (List SatSym × List SatSym)) (y : Str) (s : ℕ) : List ℕ :=
  (List.range T.length).map fun j => psv_lj T j - psv_g y T.length s j

/-- The conditions of pass `s`. -/
def psv_Pc (m : ℕ) (T : List (List SatSym × List SatSym)) (y : Str) (s : ℕ) : Prop :=
  (∀ j < T.length, y.getD (s * T.length + j) false = true →
    psv_lj T j - psv_g y T.length s j ≠ 0 ∧
      psv_cl (T.getD j ([], [])).1 (psv_dv (psv_cur T y s)) = true) ∧
  psv_cnt (y.drop (s * T.length)) T.length ≤ m

theorem psv_g_succ (y : Str) (N s j : ℕ) :
    psv_g y N (s + 1) j = psv_g y N s j + if y.getD (s * N + j) false then 1 else 0 := by
  unfold psv_g
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem psv_drop_getD (y : Str) (a j : ℕ) : (y.drop a).getD j false = y.getD (a + j) false := by
  simp [List.getD_eq_getElem?_getD]

open Classical in
theorem psv_mainO_eq (m : ℕ) (T : List (List SatSym × List SatSym)) (y : Str) :
    ∀ (d s : ℕ), psv_mainO m T d (y.drop (s * T.length)) (psv_cur T y s) =
      if ∀ s', s ≤ s' → s' < s + d → psv_Pc m T y s'
      then some (psv_cur T y (s + d), y.drop ((s + d) * T.length)) else none
  | 0, s => by
    rw [if_pos (fun s' h1 h2 => by omega)]; simp [psv_mainO]
  | d + 1, s => by
    simp only [psv_mainO]
    unfold psv_cur
    rw [psv_pass_eq]
    simp only [psv_drop_getD]
    have hcur : (List.range T.length).map (fun j => psv_lj T j - psv_g y T.length s j -
        if y.getD (s * T.length + j) false then 1 else 0) = psv_cur T y (s + 1) := by
      unfold psv_cur
      refine List.map_congr_left (fun j _ => ?_)
      rw [psv_g_succ, Nat.sub_sub]
    have hdr : (y.drop (s * T.length)).drop T.length = y.drop ((s + 1) * T.length) := by
      rw [List.drop_drop]; congr 1; ring
    by_cases hP : psv_Pc m T y s
    · have hP' := hP
      unfold psv_Pc psv_cur at hP'
      rw [if_pos hP']
      simp only [hcur, hdr]
      have ih := psv_mainO_eq m T y d (s + 1)
      rw [ih, show s + 1 + d = s + (d + 1) by omega]
      congr 1
      apply propext
      constructor
      · intro h s' h1 h2
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact hP
        · exact h s' (by omega) (by omega)
      · intro h s' h1 h2; exact h s' (by omega) (by omega)
    · have hP' := hP
      unfold psv_Pc psv_cur at hP'
      rw [if_neg hP', if_neg (fun h => hP (h s le_rfl (by omega)))]

/-! ## The answer -/

theorem psv_cur_zero (T : List (List SatSym × List SatSym)) (y : Str) :
    T.map (fun t => t.2.length) = psv_cur T y 0 := by
  unfold psv_cur psv_g psv_lj
  refine List.ext_getElem (by simp) (fun j h1 h2 => ?_)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

open Classical in
theorem psv_vres_iff' (m D : ℕ) (T : List (List SatSym × List SatSym)) (y : Str) :
    psv_fres (psv_mainO m T D y (T.map fun t => t.2.length)) = true ↔
      (∀ s < D, psv_Pc m T y s) ∧ ∀ j < T.length, psv_lj T j ≤ psv_g y T.length D j := by
  have h := psv_mainO_eq m T y D 0
  simp only [zero_mul, List.drop_zero, zero_add, Nat.zero_le, true_implies] at h
  rw [psv_cur_zero T y, h]
  split_ifs with hP
  · simp only [psv_fres, psv_cur, List.all_map, List.all_eq_true, List.mem_range,
      Function.comp_apply, decide_eq_true_eq]
    constructor
    · intro h'; exact ⟨hP, fun j hj => by have := h' j hj; omega⟩
    · intro h' j hj; have := h'.2 j hj; omega
  · simp only [psv_fres, Bool.false_eq_true, false_iff, not_and]
    intro h'; exact absurd h' hP

end Pnp.Karp.PreSched
