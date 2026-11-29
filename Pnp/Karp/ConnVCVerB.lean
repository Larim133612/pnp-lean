import Pnp.Karp.ConnVCVerA

/-!
# CONNECTED VERTEX COVER ∈ NP: the verifier program

For the input `z` with `(w, y) = dec z` the verifier `cvv_ver`

1. builds (`cvv_pre`) on stack `10` the word `cvv_Z1 w y = code w ++ [false, false] ++ Q`,
   `Q = cvv_ev y`, and on stack `9` the reversed word
   `cvv_Z2 w y = code (cvv_w2 w y) ++ [false, false] ++ cvv_od y`, where `cvv_w2 w y` is the
   STEINER TREE instance with the budget row `kr` minus its first symbol, the terminal row
   `Q.map cvv_f ++ pos^|code w|` (the vertices `v` with `Q_v = false`) and the rows of `w`;
2. calls the VERTEX COVER verifier `verCmdI true` on stack `10` (reject on `false`);
3. moves `cvv_Z2 w y` above every stack the first call may have touched and calls the STEINER
   TREE verifier `stv_ver` there; its answer is the answer.

`cvv_exec_ver`: the program halts with `cvv_vres (dec z).1 (dec z).2` within `cvv_T |z|` steps.
-/

namespace Pnp.Karp.ConnVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## The words -/

/-- The STEINER TREE instance. -/
def cvv_w2 (w : List SatSym) (y : Str) : List SatSym :=
  cvv_hd (cvv_d1 w) ++ (cvv_ev y).map cvv_f ++ List.replicate (w.flatMap ec).length pos ++
    sep :: cvv_tl (cvv_d1 w)

/-- The input of the VERTEX COVER verifier. -/
def cvv_Z1 (w : List SatSym) (y : Str) : Str := w.flatMap ec ++ false :: false :: cvv_ev y

/-- The input of the STEINER TREE verifier. -/
def cvv_Z2 (w : List SatSym) (y : Str) : Str :=
  (cvv_w2 w y).flatMap ec ++ false :: false :: cvv_od y

/-- The checking relation. -/
def cvv_vres (w : List SatSym) (y : Str) : Bool :=
  Pnp.Karp.IndSet.vresI true w (cvv_ev y) && Pnp.Karp.Steiner.stv_vres (cvv_w2 w y) (cvv_od y)

/-! ## The stack layout -/

def cvv_st (a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 : Str) : ℕ → Str := fun j =>
  if j = 0 then a0 else if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3 else
  if j = 4 then a4 else if j = 5 then a5 else if j = 6 then a6 else if j = 8 then a8 else
  if j = 9 then a9 else if j = 10 then a10 else []

section St
variable {a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 x : Str}

@[simp] theorem cvv_st_0 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 0 = a0 := rfl
@[simp] theorem cvv_st_1 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 1 = a1 := rfl
@[simp] theorem cvv_st_2 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 2 = a2 := rfl
@[simp] theorem cvv_st_3 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 3 = a3 := rfl
@[simp] theorem cvv_st_4 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 4 = a4 := rfl
@[simp] theorem cvv_st_5 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 5 = a5 := rfl
@[simp] theorem cvv_st_6 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 6 = a6 := rfl
@[simp] theorem cvv_st_7 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 7 = [] := rfl
@[simp] theorem cvv_st_8 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 8 = a8 := rfl
@[simp] theorem cvv_st_9 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 9 = a9 := rfl
@[simp] theorem cvv_st_10 : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 10 = a10 := rfl

theorem cvv_st_big {j : ℕ} (h : 10 < j) : cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 j = [] := by
  unfold cvv_st
  repeat rw [if_neg (by omega)]

local macro "cvv_stx" : tactic =>
  `(tactic| (funext j; match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | j + 11 => rw [update_of_ne (by omega), cvv_st_big (by omega), cvv_st_big (by omega)]))

theorem cvv_u0 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 0 x =
    cvv_st x a1 a2 a3 a4 a5 a6 a8 a9 a10 := by cvv_stx
theorem cvv_u1 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 1 x =
    cvv_st a0 x a2 a3 a4 a5 a6 a8 a9 a10 := by cvv_stx
theorem cvv_u2 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 2 x =
    cvv_st a0 a1 x a3 a4 a5 a6 a8 a9 a10 := by cvv_stx
theorem cvv_u3 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 3 x =
    cvv_st a0 a1 a2 x a4 a5 a6 a8 a9 a10 := by cvv_stx
theorem cvv_u4 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 4 x =
    cvv_st a0 a1 a2 a3 x a5 a6 a8 a9 a10 := by cvv_stx
theorem cvv_u5 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 5 x =
    cvv_st a0 a1 a2 a3 a4 x a6 a8 a9 a10 := by cvv_stx
theorem cvv_u6 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 6 x =
    cvv_st a0 a1 a2 a3 a4 a5 x a8 a9 a10 := by cvv_stx
theorem cvv_u8 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 8 x =
    cvv_st a0 a1 a2 a3 a4 a5 a6 x a9 a10 := by cvv_stx
theorem cvv_u9 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 9 x =
    cvv_st a0 a1 a2 a3 a4 a5 a6 a8 x a10 := by cvv_stx
theorem cvv_u10 : update (cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 a10) 10 x =
    cvv_st a0 a1 a2 a3 a4 a5 a6 a8 a9 x := by cvv_stx

end St

theorem cvv_st_init (z : Str) : (init [z]).stk = cvv_st z [] [] [] [] [] [] [] [] [] := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | j + 11 => rw [cvv_st_big (by omega)]; simp [init]

/-! ## Building the two inputs -/

def cvv_pre : Cmd :=
  .seq (.loop cvv_pB) <| .seq (.loop cvv_sB) <| .seq (moveTwo 2 10 4) <|
  .seq (.push 10 false) <| .seq (.push 10 false) <| .seq (moveTwo 1 10 5) <|
  .seq (copyVia 5 6 7) <| .seq cvv_dB <| .seq (.loop cvv_hB) <| .seq (.loop cvv_tB) <|
  .seq (.loop cvv_aB) <| .seq (.push 9 false) <| .seq (.push 9 true) <| .seq (move 5 9) <|
  .seq (.push 9 false) <| .seq (.push 9 false) <| .seq (move 3 8) (move 8 9)

theorem cvv_length_ec : ∀ w : List SatSym, (w.flatMap ec).length ≤ 3 * w.length
  | [] => by simp
  | s :: w => by
    have := cvv_length_ec w
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    cases s <;> simp only [ec, List.length_cons, List.length_nil] <;> omega

theorem cvv_length_d1 : ∀ w : List SatSym,
    ((cvv_d1 w).flatMap ec).length ≤ (w.flatMap ec).length
  | [] => le_rfl
  | s :: w => by cases s <;> simp [cvv_d1]

theorem cvv_length_tl : ∀ w : List SatSym,
    ((cvv_tl w).flatMap ec).length ≤ (w.flatMap ec).length
  | [] => le_rfl
  | s :: w => by
    have := cvv_length_tl w
    cases s <;> simp only [cvv_tl, List.flatMap_cons, List.length_append, ec,
      List.length_cons, List.length_nil] <;> omega

theorem cvv_length_hd : ∀ w : List SatSym,
    ((cvv_hd w).flatMap ec).length ≤ (w.flatMap ec).length
  | [] => le_rfl
  | s :: w => by
    have := cvv_length_hd w
    cases s <;> simp only [cvv_hd, List.flatMap_cons, List.flatMap_nil, List.length_append, ec,
      List.length_cons, List.length_nil] <;> omega

/-- Time bound of `cvv_pre` (`L = |z|`). -/
def cvv_Tpre (L : ℕ) : ℕ := 80 * L + 80

set_option maxHeartbeats 1000000 in
theorem cvv_ex_pre (z : Str) :
    ExecLe cvv_pre (init [z]).stk (.norm (cvv_st [] [] [] [] [] [] [] []
      (cvv_Z2 (dec z).1 (dec z).2).reverse (cvv_Z1 (dec z).1 (dec z).2))) (cvv_Tpre z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  set E := w.flatMap ec
  have hE : E.length ≤ 3 * w.length := cvv_length_ec w
  rw [cvv_st_init]
  have s1 := cvv_ex_pL z (cvv_st z [] [] [] [] [] [] [] [] []) rfl
  simp only [cvv_u0, cvv_u1, cvv_st_1, List.append_nil] at s1
  have s2 := cvv_ex_sL y (cvv_st y E.reverse [] [] [] [] [] [] [] []) rfl
  simp only [cvv_u0, cvv_u2, cvv_u3, cvv_st_2, cvv_st_3, List.append_nil] at s2
  have s3 := ExecLe.of (exec_moveTwo (s := 2) (a := 10) (b := 4) (by decide) (by decide)
    (by decide) (cvv_ev y).reverse
    (cvv_st [] E.reverse (cvv_ev y).reverse (cvv_od y).reverse [] [] [] [] [] []) rfl)
  simp only [cvv_u2, cvv_u10, cvv_u4, cvv_st_10, cvv_st_4, List.append_nil,
    List.reverse_reverse] at s3
  have s4 := ExecLe.push 10 false
    (cvv_st [] E.reverse [] (cvv_od y).reverse (cvv_ev y) [] [] [] [] (cvv_ev y))
  simp only [cvv_u10, cvv_st_10] at s4
  have s5 := ExecLe.push 10 false
    (cvv_st [] E.reverse [] (cvv_od y).reverse (cvv_ev y) [] [] [] [] (false :: cvv_ev y))
  simp only [cvv_u10, cvv_st_10] at s5
  have s6 := ExecLe.of (exec_moveTwo (s := 1) (a := 10) (b := 5) (by decide) (by decide)
    (by decide) E.reverse
    (cvv_st [] E.reverse [] (cvv_od y).reverse (cvv_ev y) [] [] [] [] (false :: false ::
      cvv_ev y)) rfl)
  simp only [cvv_u1, cvv_u10, cvv_u5, cvv_st_10, cvv_st_5, List.append_nil,
    List.reverse_reverse] at s6
  have s7 := ExecLe.of (exec_copyVia (a := 5) (b := 6) (t := 7) (by decide) (by decide)
    (by decide)
    (cvv_st [] [] [] (cvv_od y).reverse (cvv_ev y) E [] [] [] (E ++ false :: false ::
      cvv_ev y)) rfl)
  simp only [cvv_u6, cvv_st_5, cvv_st_6, List.append_nil] at s7
  have s8 := cvv_ex_dB w
    (cvv_st [] [] [] (cvv_od y).reverse (cvv_ev y) E E [] [] (E ++ false :: false ::
      cvv_ev y)) rfl
  simp only [cvv_u5] at s8
  have s9 := cvv_ex_hL (cvv_d1 w)
    (cvv_st [] [] [] (cvv_od y).reverse (cvv_ev y) ((cvv_d1 w).flatMap ec) E [] []
      (E ++ false :: false :: cvv_ev y)) rfl
  simp only [cvv_u5, cvv_u9, cvv_st_9, List.append_nil] at s9
  have s10 := cvv_ex_tL (cvv_ev y)
    (cvv_st [] [] [] (cvv_od y).reverse (cvv_ev y) ((cvv_tl (cvv_d1 w)).flatMap ec) E []
      ((cvv_hd (cvv_d1 w)).flatMap ec).reverse (E ++ false :: false :: cvv_ev y)) rfl
  simp only [cvv_u4, cvv_u9, cvv_st_9] at s10
  have s11 := cvv_ex_aL E
    (cvv_st [] [] [] (cvv_od y).reverse [] ((cvv_tl (cvv_d1 w)).flatMap ec) E []
      ((((cvv_ev y).map cvv_f).flatMap ec).reverse ++
        ((cvv_hd (cvv_d1 w)).flatMap ec).reverse) (E ++ false :: false :: cvv_ev y)) rfl
  simp only [cvv_u6, cvv_u9, cvv_st_9] at s11
  set R0 := ((List.replicate E.length pos).flatMap ec).reverse ++
    ((((cvv_ev y).map cvv_f).flatMap ec).reverse ++ ((cvv_hd (cvv_d1 w)).flatMap ec).reverse)
  have s12 := ExecLe.push 9 false
    (cvv_st [] [] [] (cvv_od y).reverse [] ((cvv_tl (cvv_d1 w)).flatMap ec) [] [] R0
      (E ++ false :: false :: cvv_ev y))
  simp only [cvv_u9, cvv_st_9] at s12
  have s13 := ExecLe.push 9 true
    (cvv_st [] [] [] (cvv_od y).reverse [] ((cvv_tl (cvv_d1 w)).flatMap ec) [] []
      (false :: R0) (E ++ false :: false :: cvv_ev y))
  simp only [cvv_u9, cvv_st_9] at s13
  have s14 := ExecLe.of (exec_move (a := 5) (b := 9) (by decide)
    ((cvv_tl (cvv_d1 w)).flatMap ec)
    (cvv_st [] [] [] (cvv_od y).reverse [] ((cvv_tl (cvv_d1 w)).flatMap ec) [] []
      (true :: false :: R0) (E ++ false :: false :: cvv_ev y)) rfl)
  simp only [cvv_u5, cvv_u9, cvv_st_9] at s14
  set R1 := ((cvv_tl (cvv_d1 w)).flatMap ec).reverse ++ true :: false :: R0
  have s15 := ExecLe.push 9 false
    (cvv_st [] [] [] (cvv_od y).reverse [] [] [] [] R1 (E ++ false :: false :: cvv_ev y))
  simp only [cvv_u9, cvv_st_9] at s15
  have s16 := ExecLe.push 9 false
    (cvv_st [] [] [] (cvv_od y).reverse [] [] [] [] (false :: R1)
      (E ++ false :: false :: cvv_ev y))
  simp only [cvv_u9, cvv_st_9] at s16
  have s17 := ExecLe.of (exec_move (a := 3) (b := 8) (by decide) (cvv_od y).reverse
    (cvv_st [] [] [] (cvv_od y).reverse [] [] [] [] (false :: false :: R1)
      (E ++ false :: false :: cvv_ev y)) rfl)
  simp only [cvv_u3, cvv_u8, cvv_st_8, List.append_nil, List.reverse_reverse] at s17
  have s18 := ExecLe.of (exec_move (a := 8) (b := 9) (by decide) (cvv_od y)
    (cvv_st [] [] [] [] [] [] [] (cvv_od y) (false :: false :: R1)
      (E ++ false :: false :: cvv_ev y)) rfl)
  simp only [cvv_u8, cvv_u9, cvv_st_9] at s18
  refine (s1.seq_norm (s2.seq_norm (s3.seq_norm (s4.seq_norm (s5.seq_norm (s6.seq_norm
    (s7.seq_norm (s8.seq_norm (s9.seq_norm (s10.seq_norm (s11.seq_norm (s12.seq_norm
    (s13.seq_norm (s14.seq_norm (s15.seq_norm (s16.seq_norm (s17.seq_norm
    s18))))))))))))))))).cast ?_ ?_
  · congr 2
    · simp only [R1, R0, cvv_Z2, cvv_w2, List.flatMap_append, List.flatMap_cons, ec,
        List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      rfl
  · have h1 := cvv_ev_length y
    have h2 := cvv_od_length y
    have h3 := cvv_length_d1 w
    have h4 := cvv_length_tl (cvv_d1 w)
    have hEE : (List.flatMap ec w).length = E.length := rfl
    clear_value R1 R0 E y w
    clear s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
    simp only [List.length_reverse, cvv_Tpre]
    rw [hEE] at h3
    generalize (List.flatMap ec (cvv_tl (cvv_d1 w))).length = a4 at *
    generalize (List.flatMap ec (cvv_d1 w)).length = a3 at *
    generalize E.length = a5 at *
    generalize (cvv_od y).length = a2 at *
    generalize (cvv_ev y).length = a1 at *
    generalize y.length = a6 at *
    generalize w.length = a7 at *
    generalize z.length = a8 at *
    omega

end Pnp.Karp.ConnVC
