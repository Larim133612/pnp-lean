import Pnp.Karp.SchedIDVerB

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES ∈ NP: the verifier program, part C

Counting the tasks (`sdv_cntC`) and the whole verifier `sdv_ver`: `phaseA`, `trimC 2`,
`move 2 3`, copy the certificate to stack `5`, read `m` (`pkv_cnR 4`), count the pairs of rows
(stack `6`), then the main loop `sdv_mL` (see `Pnp/Karp/SchedIDVerA.lean`).
-/

namespace Pnp.Karp.SchedID

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

theorem sdv_length_enc (L : List (List SatSym)) :
    (enc L).length = 2 * ((L.map List.length).sum + L.length) := by
  rw [enc, length_flatMap_ic, sum_length_le]

/-- Count the pairs of rows (the rows are kept, via stacks `14`, `15`). -/
def sdv_cntC : Cmd := .seq (copyVia 3 14 15) (.seq sdv_nL (.seq (move 14 15) (move 15 3)))

theorem sdv_ex_cntC {R : Str} {m : ℕ} {Y : Str} (rows : List (List SatSym))
    (hs : ∀ r ∈ rows, sep ∉ r) :
    ExecLe sdv_cntC (sdv_st R (enc rows) m Y 0 0 [] [] 0 0 0)
      (.norm (sdv_st R (enc rows) m Y (rows.length / 2) 0 [] [] 0 0 0))
      (9 * (enc rows).length + 3 * (rows.map List.length).sum + 8 * rows.length + 15) := by
  have h1 := exec_copyVia (a := 3) (b := 14) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st R (enc rows) m Y 0 0 [] [] 0 0 0) rfl
  rw [sdv_s3, sdv_s14, List.append_nil] at h1
  have h2 := sdv_ex_nL rows (update (sdv_st R (enc rows) m Y 0 0 [] [] 0 0 0) 14 (enc rows)) hs
    (by rw [update_of_ne (by decide)]; rfl)
  have e2 : update (update (update (sdv_st R (enc rows) m Y 0 0 [] [] 0 0 0) 14 (enc rows)) 3 [])
      6 (List.replicate (rows.length / 2) true ++
        update (sdv_st R (enc rows) m Y 0 0 [] [] 0 0 0) 14 (enc rows) 6) =
      update (sdv_st R [] m Y (rows.length / 2) 0 [] [] 0 0 0) 14 (enc rows) := by
    rw [update_of_ne (by decide), sdv_s6, List.replicate_zero, List.append_nil,
      update_comm (show (14 : ℕ) ≠ 3 by decide), update_comm (show (14 : ℕ) ≠ 6 by decide),
      sdv_u3, sdv_u6]
  rw [e2] at h2
  have h3 := exec_move (a := 14) (b := 15) (by decide) (enc rows)
    (update (sdv_st R [] m Y (rows.length / 2) 0 [] [] 0 0 0) 14 (enc rows)) (update_self ..)
  rw [update_idem, sdv_u14z, update_of_ne (by decide), sdv_s15, List.append_nil] at h3
  have h4 := exec_move (a := 15) (b := 3) (by decide) (enc rows).reverse
    (update (sdv_st R [] m Y (rows.length / 2) 0 [] [] 0 0 0) 15 (enc rows).reverse)
    (update_self ..)
  rw [update_idem, sdv_u15, update_of_ne (by decide), sdv_s3, List.append_nil,
    List.reverse_reverse, sdv_u3] at h4
  refine ((ExecLe.of h1).seq_norm (h2.seq_norm ((ExecLe.of h3).seq_norm (ExecLe.of h4)))).cast
    rfl ?_
  simp only [List.length_reverse]; omega

/-! ## The whole verifier -/

theorem sdv_st_init (y E : Str) : sdv_st y E 0 [] 0 0 [] [] 0 0 0 =
    fun j => if j = 0 then y else if j = 3 then E else [] := by
  funext j
  match j with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | _ + 13 => rfl

def sdv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (copyVia 0 5 15) (.seq (pkv_cnR 4)
    (.seq sdv_cntC sdv_mL)))))

/-- Time bound of the verifier. -/
def sdv_Tver (n : ℕ) : ℕ := 200 * (n + 2) ^ 3

theorem sdv_exec_ver (z : Str) :
    ExecLe sdv_ver (init [z]).stk (.halt (sdv_vres (dec z).1 (dec z).2)) (sdv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk rfl
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      sdv_st y (enc (clauses w)) 0 [] 0 0 [] [] 0 0 0 := by
    rw [sdv_st_init]
    funext j
    simp only [σ₂, σ₁, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hC := exec_copyVia (a := 0) (b := 5) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st y (enc (clauses w)) 0 [] 0 0 [] [] 0 0 0) rfl
  rw [sdv_s0, sdv_s5, List.append_nil, sdv_u5] at hC
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (r : Res) (T : ℕ),
      ExecLe (.seq (pkv_cnR 4) (.seq sdv_cntC sdv_mL))
        (sdv_st y (enc (clauses w)) 0 y 0 0 [] [] 0 0 0) r T →
      ExecLe sdv_ver (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + (5 * y.length + 4 + T)))) :=
    fun r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm ((ExecLe.of hC).seq_norm h)))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hTv : sdv_Tver z.length = 200 * (z.length + 2) ^ 3 := rfl
  unfold sdv_vres
  rcases hcw : clauses w with _ | ⟨mv, rest⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq (pkv_cnR 4) (.seq sdv_cntC sdv_mL))
        (sdv_st y (enc []) 0 y 0 0 [] [] 0 0 0) (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [sdv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl))
    refine (hpre _ _ hf).cast rfl ?_
    have h3 : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    rw [htl, hTv]; omega
  · rw [hcw] at hpre hsum hsep hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hmv := hsep mv (by simp)
    have hrs : ∀ r ∈ rest, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have h1 := pkv_ex_cnR (k := 4) (by decide) mv (sdv_st y (enc (mv :: rest)) 0 y 0 0 [] [] 0 0 0)
      (enc rest) hmv (by rw [sdv_s3, enc_cons])
    rw [sdv_u3, sdv_s4, List.replicate_zero, List.append_nil, sdv_u4] at h1
    have h2 := sdv_ex_cntC (R := y) (m := mv.length) (Y := y) rest hrs
    have hE := sdv_length_enc rest
    have hmvZ : mv.length ≤ z.length := by omega
    have hn : rest.length / 2 ≤ z.length := by omega
    have hy : y.length ≤ z.length := by omega
    have h3 := sdv_ex_mL z.length mv.length y (rest.length / 2) hy hn hmvZ rest y hrs hy
    refine (hpre _ _ (h1.seq_norm (h2.seq_norm h3))).cast rfl ?_
    rw [htl, hTv]
    unfold sdv_Tg sdv_D
    have hr : rest.length ≤ z.length := by omega
    have h4 : rest.length * (z.length * (10 * z.length + 20) + 50 * z.length + 100) ≤
        z.length * (z.length * (10 * z.length + 20) + 50 * z.length + 100) :=
      Nat.mul_le_mul_right _ hr
    nlinarith

theorem sdv_Tver_le (n : ℕ) : sdv_Tver n ≤ tb 11 n := by
  unfold sdv_Tver tb
  have hm : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 11 = (n + 2) ^ 8 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 200 ≤ (n + 2) ^ 8 := by norm_num at hm; omega
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.SchedID
