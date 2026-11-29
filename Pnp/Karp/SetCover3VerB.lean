import Pnp.Karp.SetCover3VerA

/-!
# SET COVER with sets of size ≤ 3 ∈ NP: the whole verifier

`s3v_ver` is the SET COVER verifier `scv_ver` (`Pnp/Karp/SetCoverVer.lean`) with the size-check
pass `s3v_pass` (`Pnp/Karp/SetCover3VerA.lean`) inserted after the header and budget rows: it
checks that every set row has at most three `pos` entries, restores the stacks, and the SET
COVER main loop `scv_mL` follows.

`s3v_exec_ver`: it halts with `s3v_vres (dec z).1 (dec z).2` within `s3v_Tver |z|` steps.
-/

namespace Pnp.Karp.SetCover3

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover

/-- The size check on the set rows. -/
def s3v_chk (w : List SatSym) : Bool :=
  (s3v_chkF 3 (((clauses w).drop 2).flatMap (· ++ [sep]))).isSome

theorem s3v_chk_iff (w : List SatSym) :
    s3v_chk w = true ↔ ∀ r ∈ (clauses w).drop 2, r.count pos ≤ 3 :=
  s3v_chkF_rows _ (fun r hr => sep_not_mem_clauses w r (List.mem_of_mem_drop hr))

/-- The answer of the verifier on `(w, y)`. -/
def s3v_vres (w : List SatSym) (y : Str) : Bool := s3v_chk w && scv_vres w y

/-- The verifier program. -/
def s3v_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq xv_hL (.seq scv_bL (.seq s3v_pass scv_mL)))))

/-- Time bound of the verifier. -/
def s3v_Tver (n : ℕ) : ℕ := scv_Tver n + (21 * n + 20)

theorem s3v_exec_ver (z : Str) :
    ExecLe s3v_ver (init [z]).stk (.halt (s3v_vres (dec z).1 (dec z).2)) (s3v_Tver z.length) := by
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
      xv_st y (enc (clauses w)) [] [] [] := by
    funext j
    simp only [σ₂, σ₁, xv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c (xv_st y (enc (clauses w)) [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  unfold s3v_vres s3v_chk scv_vres s3v_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨t, _ | ⟨kr, rows⟩⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq xv_hL (.seq scv_bL (.seq s3v_pass scv_mL)))
        (xv_st y (enc []) [] [] []) (.halt false) 2 := ExecLe.seq_halt (xv_ex_hdEnd y)
    refine (hpre _ _ _ hf).cast (by simp) ?_
    simp only [htl, s3v_Tver, scv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hH := xv_ex_hd y (enc []) t [] (hsep t (by simp))
    rw [List.append_nil] at hH
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_nil, List.sum_nil,
      List.length_nil] at hsum
    have hf := hH.seq_norm (ExecLe.seq_halt (d := .seq s3v_pass scv_mL) (scv_ex_bdEnd y _))
    refine (hpre _ _ _ hf).cast (by simp) ?_
    simp only [htl, s3v_Tver, scv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons, enc_cons] at hpre
    have hH := xv_ex_hd y (enc (kr :: rows)) t [] (hsep t (by simp))
    rw [List.append_nil, enc_cons] at hH
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hB := scv_ex_bd y (enc rows) (List.replicate t.length false) kr [] (hsep kr (by simp))
    rw [List.append_nil] at hB
    have hR := scv_ex_main z.length rows y (List.replicate t.length false)
      (List.replicate kr.length true) (fun r hr => hsep r (by simp [hr])) (by simp; omega)
    have hS := sum_length_le rows
    have hP := s3v_ex_pass (xv_st y (enc rows) (List.replicate t.length false) []
      (List.replicate kr.length true)) (rows.flatMap (· ++ [sep])) rfl rfl rfl
    simp only [List.drop_succ_cons, List.drop_zero]
    have hT : 3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 +
        ((3 * t.length + 3) + ((3 * kr.length + 3) + ((21 * (rows.flatMap (· ++ [sep])).length
          + 20) + scv_Tm z.length rows))))) ≤ s3v_Tver z.length := by
      rw [scv_Tm_eq]
      simp only [htl, s3v_Tver, scv_Tver]
      have h1 : rows.length * (4 * z.length + 9) ≤ z.length * (4 * z.length + 9) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    by_cases hc : (s3v_chkF 3 (rows.flatMap (· ++ [sep]))).isSome = true
    · rw [if_pos hc] at hP
      refine (hpre _ _ _ (hH.seq_norm (hB.seq_norm (hP.seq_norm hR)))).cast
        (by rw [hc, Bool.true_and]) hT
    · rw [if_neg hc] at hP
      refine (hpre _ _ _ (hH.seq_norm (hB.seq_norm (ExecLe.seq_halt hP)))).cast
        (by simp only [Bool.not_eq_true] at hc; rw [hc, Bool.false_and]) (le_trans ?_ hT)
      omega

theorem s3v_Tver_le (n : ℕ) : s3v_Tver n ≤ tb 6 n := by
  unfold s3v_Tver scv_Tver tb
  have hm : 2 ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  norm_num at hm
  have e : (n + 2) ^ 6 = (n + 2) ^ 4 * (n + 2) ^ 2 := by ring
  have : 16 * (n + 2) ^ 2 ≤ (n + 2) ^ 4 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hm
  nlinarith

end Pnp.Karp.SetCover3
