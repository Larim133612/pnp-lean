import Pnp.Karp.PCSVerB

/-!
# PRECEDENCE CONSTRAINED SCHEDULING ∈ NP: the whole verifier

`pv_ver`: `phaseA`, `trimC 2`, `move 2 3`, read `m` (stack `15`) and `D` (stack `17`), copy the
code of the task rows to stack `10`, build the initial done vector `pv_A0` on stack `11`
(`pv_iL`, two moves), then the main loop `pv_mL` (see `Pnp/Karp/PCSVerA.lean`).
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

def pv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (pkv_cnR 15) (.seq (pkv_cnR 17)
    (.seq (copyVia 3 10 8) (.seq pv_iL (.seq (move 13 11) (.seq (move 12 11) pv_mL))))))))

/-- Time bound of the verifier. -/
def pv_Tver (n : ℕ) : ℕ := 32 * (n + 2) ^ 4

/-- The tail of the verifier after reading `m` and `D`. -/
theorem pv_ex_tail (y : Str) (tasks : List (List SatSym)) (hs : ∀ r ∈ tasks, sep ∉ r) (m d : ℕ) :
    ExecLe (.seq (copyVia 3 10 8) (.seq pv_iL (.seq (move 13 11) (.seq (move 12 11) pv_mL))))
      (pv_st y (enc tasks) [] [] [] [] [] 0 m 0 d) (.halt (pv_main m tasks d y (pv_A0 tasks)))
      (5 * (enc tasks).length + 4 + (3 * (tasks.map List.length).sum + 6 * tasks.length + 2 +
        (2 * (tasks.map List.length).sum + 2 + (2 * tasks.length + 2 +
        (d * (pv_Tp tasks (tasks.length + (tasks.map List.length).sum) m + 1) +
          2 * (tasks.length + (tasks.map List.length).sum) + 3))))) := by
  set N := tasks.length
  set S := (tasks.map List.length).sum
  have h1 := exec_copyVia (a := 3) (b := 10) (t := 8) (by decide) (by decide) (by decide)
    (pv_st y (enc tasks) [] [] [] [] [] 0 m 0 d) rfl
  rw [pv_s3, pv_s10, List.append_nil, pv_u10] at h1
  have h2 := pv_ex_iL (R := y) (Qm := enc tasks) (m := m) (d := d) tasks 0 0 hs
  rw [Nat.zero_add, Nat.zero_add] at h2
  have h3 := exec_move (a := 13) (b := 11) (by decide) (List.replicate S true)
    (pv_st y [] [] (enc tasks) [] (List.replicate N false) (List.replicate S true) 0 m 0 d) rfl
  rw [pv_u13, pv_s11, pv_u11, List.append_nil, List.reverse_replicate] at h3
  have h4 := exec_move (a := 12) (b := 11) (by decide) (List.replicate N false)
    (pv_st y [] [] (enc tasks) (List.replicate S true) (List.replicate N false) [] 0 m 0 d) rfl
  rw [pv_u12, pv_s11, pv_u11, List.reverse_replicate] at h4
  have h5 := pv_ex_mL tasks hs m (N + S) (by omega) d y (pv_A0 tasks) (by simp [pv_A0, N, S])
  have h3' : ExecLe (move 13 11)
      (pv_st y [] [] (enc tasks) [] (List.replicate N false) (List.replicate S true) 0 m 0 d)
      (.norm (pv_st y [] [] (enc tasks) (List.replicate S true) (List.replicate N false) [] 0 m 0 d))
      (2 * S + 2) := (ExecLe.of h3).cast rfl (by simp)
  have h4' : ExecLe (move 12 11)
      (pv_st y [] [] (enc tasks) (List.replicate S true) (List.replicate N false) [] 0 m 0 d)
      (.norm (pv_st y [] [] (enc tasks) (pv_A0 tasks) [] [] 0 m 0 d)) (2 * N + 2) :=
    (ExecLe.of h4).cast rfl (by simp)
  exact (ExecLe.of h1).seq_norm (h2.seq_norm (h3'.seq_norm (h4'.seq_norm h5)))

theorem pv_exec_ver (z : Str) :
    ExecLe pv_ver (init [z]).stk (.halt (pv_vres (dec z).1 (dec z).2)) (pv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      pv_st y (enc (clauses w)) [] [] [] [] [] 0 0 0 0 := by
    funext j
    simp only [σ₂, σ₁, update_apply, enc, trunc]
    by_cases j0 : j = 0
    · subst j0; simp [pv_st]
    by_cases j2 : j = 2
    · subst j2; simp [pv_st]
    by_cases j3 : j = 3
    · subst j3; simp [pv_st, he 3 (by decide)]
    simp only [j0, j2, j3, if_false]
    rw [he j j0]
    simp only [pv_st, j0, j3, if_false]
    split_ifs <;> rfl
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (pv_st y (enc (clauses w)) [] [] [] [] [] 0 0 0 0) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hTv : pv_Tver z.length = 32 * (z.length + 2) ^ 4 := rfl
  have hz4 : (z.length + 2) ^ 2 ≤ (z.length + 2) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  unfold pv_vres pv_ver
  rcases hcw : clauses w with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq (pkv_cnR 15) (.seq (pkv_cnR 17) (.seq (copyVia 3 10 8)
        (.seq pv_iL (.seq (move 13 11) (.seq (move 12 11) pv_mL))))))
        (pv_st y (enc []) [] [] [] [] [] 0 0 0 0) (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [pv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    rw [htl, hTv]; nlinarith
  · rw [hcw] at hpre hsum hsep
    have hb := pv_cnR (i := 15) (by decide) (L := []) (hsep mv (by simp))
      (pv_st y (enc [mv]) [] [] [] [] [] 0 0 0 0) rfl
    rw [pv_u3, pv_s15, List.replicate_zero, List.append_nil, pv_u15] at hb
    have hf : ExecLe (.seq (pkv_cnR 15) (.seq (pkv_cnR 17) (.seq (copyVia 3 10 8)
        (.seq pv_iL (.seq (move 13 11) (.seq (move 12 11) pv_mL))))))
        (pv_st y (enc [mv]) [] [] [] [] [] 0 0 0 0) (.halt false) (3 * mv.length + 3 + 2) :=
      hb.seq_norm (ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [pv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl)))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hsum
    rw [htl, hTv]; nlinarith
  · rw [hcw] at hpre hsum hsep
    have hs : ∀ r ∈ tasks, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have hb := pv_cnR (i := 15) (by decide) (L := dv :: tasks) (hsep mv (by simp))
      (pv_st y (enc (mv :: dv :: tasks)) [] [] [] [] [] 0 0 0 0) rfl
    rw [pv_u3, pv_s15, List.replicate_zero, List.append_nil, pv_u15] at hb
    have hd := pv_cnR (i := 17) (by decide) (L := tasks) (hsep dv (by simp))
      (pv_st y (enc (dv :: tasks)) [] [] [] [] [] 0 mv.length 0 0) rfl
    rw [pv_u3, pv_s17, List.replicate_zero, List.append_nil, pv_u17] at hd
    have ht := pv_ex_tail y tasks hs mv.length dv.length
    refine (hpre _ _ _ (hb.seq_norm (hd.seq_norm ht))).cast rfl ?_
    -- the time bound
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    set N := tasks.length with hNe
    set S := (tasks.map List.length).sum with hSe
    set n := z.length
    have hW : w.length ≤ n := by omega
    have hN : N ≤ w.length := by omega
    have hS : S ≤ w.length := by omega
    have hm : mv.length ≤ w.length := by omega
    have hdv : dv.length ≤ w.length := by omega
    have hE : (enc tasks).length = 2 * (S + N) := pv_enc_length tasks
    set W := w.length
    have hTp : pv_Tp tasks (N + S) mv.length ≤ 7 * W * W + 55 * W + 30 := by
      unfold pv_Tp
      rw [hE]
      simp only [← hNe, ← hSe]
      have : N * (7 * (N + S) + 20) ≤ W * (7 * W + 20) :=
        Nat.mul_le_mul hN (by omega)
      have e : W * (7 * W + 20) = 7 * W * W + 20 * W := by ring
      omega
    have hmain : dv.length * (pv_Tp tasks (N + S) mv.length + 1) ≤ W * (7 * W * W + 55 * W + 31) :=
      Nat.mul_le_mul hdv (by omega)
    have hWn : W * (7 * W * W + 55 * W + 31) ≤ n * (7 * n * n + 55 * n + 31) :=
      Nat.mul_le_mul hW (by
        have : W * W ≤ n * n := Nat.mul_le_mul hW hW
        have : 7 * W * W ≤ 7 * n * n := by nlinarith
        omega)
    have hp4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    have hc3 : n * (7 * n * n + 55 * n + 31) = 7 * n ^ 3 + 55 * n ^ 2 + 31 * n := by ring
    rw [htl, hTv, hE, hp4]
    have key := hmain.trans hWn
    rw [hc3] at key
    have h4 : 0 ≤ n ^ 4 := Nat.zero_le _
    have h3 : 0 ≤ n ^ 3 := Nat.zero_le _
    have h2 : 0 ≤ n ^ 2 := Nat.zero_le _
    linarith

theorem pv_Tver_le (n : ℕ) : pv_Tver n ≤ tb 9 n := by
  unfold pv_Tver tb
  have hm : 2 ^ 5 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e : (n + 2) ^ 9 = (n + 2) ^ 5 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 32 ≤ (n + 2) ^ 5 := by norm_num at hm; omega
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.PCS
