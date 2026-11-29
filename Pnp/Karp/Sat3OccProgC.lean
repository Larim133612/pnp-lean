import Pnp.Karp.Sat3OccProgB
import Pnp.Karp.MonoSatProg

/-!
# 3-SAT with ≤ 3 occurrences: the phases of the reduction program

Stacks as in `Pnp/Karp/ThreeSATProg.lean` (`0` input, `1` output, `2` unary `j`, `3` unary `d`,
`4` temporary) plus `5` (unary `p`) and `6` (unary `t`), state `s3p_S`.

* `s3p_map`: per input symbol `s ≠ sep` print `s zero`; on `sep` print `sep`, add `n + 1` marks
  to stack `5` and print `zero^(2p)` (the prefix of the next clause row);
* `s3p_loopB`: for `v < n` print the rest of `s3p_b1 M v`, then `s3p_b2 M v` and the prefix
  `zero^(2M)` of the next row;
* `s3p_loopA`: for `t < M` print `s3p_a n t`.
-/

namespace Pnp.Karp.Sat3Occ

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT
  Pnp.Karp.Clique

/-- The program state. -/
def s3p_S (r : Str) (O : List SatSym) (j d p t : ℕ) (τ : ℕ → Str) : ℕ → Str :=
  S r O j d (update (update τ 5 (List.replicate p true)) 6 (List.replicate t true))

section St
variable (r : Str) (O : List SatSym) (j d p t : ℕ) (τ : ℕ → Str)

theorem s3p_S_0 : s3p_S r O j d p t τ 0 = r := S_0 ..
theorem s3p_S_1 : s3p_S r O j d p t τ 1 = enc O := S_1 ..
theorem s3p_S_2 : s3p_S r O j d p t τ 2 = List.replicate j true := S_2 ..
theorem s3p_S_3 : s3p_S r O j d p t τ 3 = List.replicate d true := S_3 ..
theorem s3p_S_4 : s3p_S r O j d p t τ 4 = [] := S_4 ..
theorem s3p_S_5 : s3p_S r O j d p t τ 5 = List.replicate p true := by simp [s3p_S, S]
theorem s3p_S_6 : s3p_S r O j d p t τ 6 = List.replicate t true := by simp [s3p_S, S]

theorem s3p_upd0 (r' : Str) : update (s3p_S r O j d p t τ) 0 r' = s3p_S r' O j d p t τ :=
  S_upd0 ..
theorem s3p_upd1 (O' : List SatSym) :
    update (s3p_S r O j d p t τ) 1 (enc O') = s3p_S r O' j d p t τ := S_upd1 ..
theorem s3p_upd2 (j' : ℕ) :
    update (s3p_S r O j d p t τ) 2 (List.replicate j' true) = s3p_S r O j' d p t τ := S_upd2 ..
theorem s3p_upd3 (d' : ℕ) :
    update (s3p_S r O j d p t τ) 3 (List.replicate d' true) = s3p_S r O j d' p t τ := S_upd3 ..
theorem s3p_upd5 (p' : ℕ) :
    update (s3p_S r O j d p t τ) 5 (List.replicate p' true) = s3p_S r O j d p' t τ := by
  funext k; simp only [s3p_S, S, update_apply]; split_ifs <;> simp_all
theorem s3p_upd6 (t' : ℕ) :
    update (s3p_S r O j d p t τ) 6 (List.replicate t' true) = s3p_S r O j d p t' τ := by
  funext k; simp only [s3p_S, S, update_apply]; split_ifs <;> simp_all

/-! ## Primitive steps -/

theorem s3p_ex_L (c : List SatSym) :
    ExecLe (emitL c) (s3p_S r O j d p t τ) (.norm (s3p_S r (O ++ c) j d p t τ))
      (2 * c.length + 1) := ex_emitL c r O j d _

theorem s3p_ex_Z2 :
    ExecLe (emitZ 2) (s3p_S r O j d p t τ) (.norm (s3p_S r (O ++ zs (2 * j)) j d p t τ))
      (9 * j + 4) := ex_emitZ2 r O j d _

theorem s3p_ex_Z5 :
    ExecLe (emitZ 5) (s3p_S r O j d p t τ) (.norm (s3p_S r (O ++ zs (2 * p)) j d p t τ))
      (9 * p + 4) :=
  (exec_emitZ (a := 5) (by decide) (by decide) p O _ (s3p_S_5 ..) (s3p_S_4 ..)
    (s3p_S_1 ..)).cast (by rw [s3p_upd1]) le_rfl

theorem s3p_ex_Z6 :
    ExecLe (emitZ 6) (s3p_S r O j d p t τ) (.norm (s3p_S r (O ++ zs (2 * t)) j d p t τ))
      (9 * t + 4) :=
  (exec_emitZ (a := 6) (by decide) (by decide) t O _ (s3p_S_6 ..) (s3p_S_4 ..)
    (s3p_S_1 ..)).cast (by rw [s3p_upd1]) le_rfl

theorem s3p_ex_push2 :
    ExecLe (.push 2 true) (s3p_S r O j d p t τ) (.norm (s3p_S r O (j + 1) d p t τ)) 1 :=
  (ExecLe.push 2 true _).cast (by rw [s3p_S_2, ← List.replicate_succ, s3p_upd2]) le_rfl

theorem s3p_ex_push5 :
    ExecLe (.push 5 true) (s3p_S r O j d p t τ) (.norm (s3p_S r O j d (p + 1) t τ)) 1 :=
  (ExecLe.push 5 true _).cast (by rw [s3p_S_5, ← List.replicate_succ, s3p_upd5]) le_rfl

theorem s3p_ex_push6 :
    ExecLe (.push 6 true) (s3p_S r O j d p t τ) (.norm (s3p_S r O j d p (t + 1) τ)) 1 :=
  (ExecLe.push 6 true _).cast (by rw [s3p_S_6, ← List.replicate_succ, s3p_upd6]) le_rfl

theorem s3p_ex_copy :
    ExecLe (copyVia 3 5 4) (s3p_S r O j d p t τ) (.norm (s3p_S r O j d (d + p) t τ))
      (5 * d + 4) :=
  (ExecLe.of (exec_copyVia (a := 3) (b := 5) (t := 4) (by decide) (by decide) (by decide) _
    (s3p_S_4 ..))).cast
    (by rw [s3p_S_3, s3p_S_5, List.replicate_append_replicate, s3p_upd5])
    (by rw [s3p_S_3, List.length_replicate])

end St

/-! ## The clause rows -/

def s3p_f : SatSym → Cmd
  | sep => .seq (emitL [sep]) (.seq (.push 5 true) (.seq (copyVia 3 5 4) (emitZ 5)))
  | s => emitL [s, zero]

def s3p_map : Cmd := .loop (disp 0 s3p_f)

/-- The output of `s3p_map` (`p` marks on stack `5`). -/
def s3p_out (n : ℕ) : ℕ → List SatSym → List SatSym
  | _, [] => []
  | p, sep :: l => sep :: (zs (2 * (p + (n + 1))) ++ s3p_out n (p + (n + 1)) l)
  | p, s :: l => s :: zero :: s3p_out n p l

/-- The final number of marks on stack `5`. -/
def s3p_np (n : ℕ) : ℕ → List SatSym → ℕ
  | p, [] => p
  | p, sep :: l => s3p_np n (p + (n + 1)) l
  | p, _ :: l => s3p_np n p l

theorem s3p_ex_fsep (r : Str) (O : List SatSym) (n p : ℕ) (τ : ℕ → Str) :
    ExecLe (s3p_f sep) (s3p_S r O 0 n p 0 τ)
      (.norm (s3p_S r (O ++ (sep :: zs (2 * (p + (n + 1))))) 0 n (p + (n + 1)) 0 τ))
      (9 * p + 14 * n + 21) := by
  have h1 := s3p_ex_L r O 0 n p 0 τ [sep]
  have h2 := s3p_ex_push5 r (O ++ [sep]) 0 n p 0 τ
  have h3 := s3p_ex_copy r (O ++ [sep]) 0 n (p + 1) 0 τ
  rw [show n + (p + 1) = p + (n + 1) by omega] at h3
  have h4 := s3p_ex_Z5 r (O ++ [sep]) 0 n (p + (n + 1)) 0 τ
  exact (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast (by simp) (by simp; omega)

theorem s3p_mono (L A B c : ℕ) (hAB : A ≤ B) (hc : c ≤ B) : L * A + c ≤ (L + 1) * B := by
  rw [Nat.succ_mul]; have := Nat.mul_le_mul_left L hAB; omega

theorem s3p_ex_map_ns (n : ℕ) (τ : ℕ → Str) (s : SatSym) (l : List SatSym) (p : ℕ)
    (O : List SatSym) (hs : s ≠ sep)
    (ih : ExecLe s3p_map (s3p_S (l.flatMap ic) (O ++ [s, zero]) 0 n p 0 τ)
      (.norm (s3p_S [] (O ++ [s, zero] ++ s3p_out n p l) 0 n (s3p_np n p l) 0 τ))
      (l.length * (9 * (p + (n + 1) * l.length) + 14 * n + 30) + 2)) :
    ExecLe s3p_map (s3p_S ((s :: l).flatMap ic) O 0 n p 0 τ)
      (.norm (s3p_S [] (O ++ s3p_out n p (s :: l)) 0 n (s3p_np n p (s :: l)) 0 τ))
      ((s :: l).length * (9 * (p + (n + 1) * (s :: l).length) + 14 * n + 30) + 2) := by
  have ef : s3p_f s = emitL [s, zero] := by cases s <;> simp_all [s3p_f]
  have eo : s3p_out n p (s :: l) = s :: zero :: s3p_out n p l := by
    cases s <;> simp_all [s3p_out]
  have en : s3p_np n p (s :: l) = s3p_np n p l := by cases s <;> simp_all [s3p_np]
  have hb := ex_disp (k := 0) (f := s3p_f) (s := s) (Q' := l.flatMap ic)
    (σ := s3p_S ((s :: l).flatMap ic) O 0 n p 0 τ) (by simp [s3p_S_0])
    (by rw [s3p_upd0, ef]; exact s3p_ex_L _ O 0 n p 0 τ _)
  refine (ExecLe.loop_norm hb ih).cast (by rw [eo, en]; simp) ?_
  simp only [List.length_cons, List.length_nil]
  have h1 : (n + 1) * l.length ≤ (n + 1) * (l.length + 1) := Nat.mul_le_mul_left _ (by omega)
  have := s3p_mono l.length (9 * (p + (n + 1) * l.length) + 14 * n + 30)
    (9 * (p + (n + 1) * (l.length + 1)) + 14 * n + 30) 7 (by omega) (by omega)
  omega

theorem s3p_ex_map (n : ℕ) (τ : ℕ → Str) : ∀ (l : List SatSym) (p : ℕ) (O : List SatSym),
    ExecLe s3p_map (s3p_S (l.flatMap ic) O 0 n p 0 τ)
      (.norm (s3p_S [] (O ++ s3p_out n p l) 0 n (s3p_np n p l) 0 τ))
      (l.length * (9 * (p + (n + 1) * l.length) + 14 * n + 30) + 2)
  | [], p, O => (ex_disp_nil (s3p_S_0 ..)).cast (by simp [s3p_out, s3p_np]) (by simp)
  | s :: l, p, O => by
    cases s with
    | sep =>
      have ih := s3p_ex_map n τ l (p + (n + 1)) (O ++ (sep :: zs (2 * (p + (n + 1)))))
      have hb := ex_disp (k := 0) (f := s3p_f) (s := sep) (Q' := l.flatMap ic)
        (σ := s3p_S ((sep :: l).flatMap ic) O 0 n p 0 τ) (by simp [s3p_S_0])
        (by rw [s3p_upd0]; exact s3p_ex_fsep _ O n p τ)
      refine (ExecLe.loop_norm hb ih).cast (by simp [s3p_out, s3p_np]) ?_
      simp only [List.length_cons]
      have e : p + (n + 1) + (n + 1) * l.length = p + (n + 1) * (l.length + 1) := by ring
      rw [e]
      have := s3p_mono l.length (9 * (p + (n + 1) * (l.length + 1)) + 14 * n + 30)
        (9 * (p + (n + 1) * (l.length + 1)) + 14 * n + 30) (9 * p + 14 * n + 23) le_rfl
        (by nlinarith)
      omega
    | pos => exact s3p_ex_map_ns n τ pos l p O (by decide) (s3p_ex_map n τ l p _)
    | neg => exact s3p_ex_map_ns n τ neg l p O (by decide) (s3p_ex_map n τ l p _)
    | zero => exact s3p_ex_map_ns n τ zero l p O (by decide) (s3p_ex_map n τ l p _)

/-! ## The cycle closing rows -/

def s3p_bB : Cmd :=
  .seq (emitZ 2) (.seq (emitL [neg, pos, sep]) (.seq (emitZ 2) (.seq (emitL [pos])
    (.seq (emitZ 5) (.seq (emitL [neg, sep]) (.seq (.push 2 true) (emitZ 5)))))))

def s3p_loopB : Cmd := .loop (.pop 3 .brk s3p_bB s3p_bB)

/-- The output of one `s3p_bB` step. -/
def s3p_oB (M v : ℕ) : List SatSym :=
  zs (2 * v) ++ [neg, pos, sep] ++ zs (2 * v) ++ [pos] ++ zs (2 * M) ++ [neg, sep] ++ zs (2 * M)

/-- The output of `s3p_loopB`. -/
def s3p_outB (M : ℕ) : ℕ → ℕ → List SatSym
  | _, 0 => []
  | v, d + 1 => s3p_oB M v ++ s3p_outB M (v + 1) d

theorem s3p_ex_bB (O : List SatSym) (v d M : ℕ) (τ : ℕ → Str) :
    ExecLe s3p_bB (s3p_S [] O v d M 0 τ) (.norm (s3p_S [] (O ++ s3p_oB M v) (v + 1) d M 0 τ))
      (18 * v + 18 * M + 40) := by
  have h1 := s3p_ex_Z2 [] O v d M 0 τ
  have h2 := s3p_ex_L [] (O ++ zs (2 * v)) v d M 0 τ [neg, pos, sep]
  have h3 := s3p_ex_Z2 [] (O ++ zs (2 * v) ++ [neg, pos, sep]) v d M 0 τ
  have h4 := s3p_ex_L [] (O ++ zs (2 * v) ++ [neg, pos, sep] ++ zs (2 * v)) v d M 0 τ [pos]
  have h5 := s3p_ex_Z5 [] (O ++ zs (2 * v) ++ [neg, pos, sep] ++ zs (2 * v) ++ [pos]) v d M 0 τ
  have h6 := s3p_ex_L [] (O ++ zs (2 * v) ++ [neg, pos, sep] ++ zs (2 * v) ++ [pos] ++
    zs (2 * M)) v d M 0 τ [neg, sep]
  have h7 := s3p_ex_push2 [] (O ++ zs (2 * v) ++ [neg, pos, sep] ++ zs (2 * v) ++ [pos] ++
    zs (2 * M) ++ [neg, sep]) v d M 0 τ
  have h8 := s3p_ex_Z5 [] (O ++ zs (2 * v) ++ [neg, pos, sep] ++ zs (2 * v) ++ [pos] ++
    zs (2 * M) ++ [neg, sep]) (v + 1) d M 0 τ
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm h8))))))).cast ?_ (by simp; omega)
  simp [s3p_oB, List.append_assoc]

theorem s3p_ex_loopB (M : ℕ) (τ : ℕ → Str) : ∀ (d v : ℕ) (O : List SatSym),
    ExecLe s3p_loopB (s3p_S [] O v d M 0 τ)
      (.norm (s3p_S [] (O ++ s3p_outB M v d) (v + d) 0 M 0 τ))
      (d * (18 * (v + d) + 18 * M + 41) + 2)
  | 0, v, O => (ExecLe.loop_brk (ExecLe.pop_nil (s3p_S_3 ..) (ExecLe.brk _))).cast
      (by simp [s3p_outB]) (by simp)
  | d + 1, v, O => by
    have hb : ExecLe (.pop 3 .brk s3p_bB s3p_bB) (s3p_S [] O v (d + 1) M 0 τ)
        (.norm (s3p_S [] (O ++ s3p_oB M v) (v + 1) d M 0 τ)) (18 * v + 18 * M + 41) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate d true)
        (by rw [s3p_S_3, List.replicate_succ]) ?_
      rw [s3p_upd3]
      exact s3p_ex_bB O v d M τ
    have ih := s3p_ex_loopB M τ d (v + 1) (O ++ s3p_oB M v)
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · rw [show v + 1 + d = v + (d + 1) by omega]; simp [s3p_outB]
    · rw [show v + 1 + d = v + (d + 1) by omega]
      have := s3p_mono d (18 * (v + (d + 1)) + 18 * M + 41) (18 * (v + (d + 1)) + 18 * M + 41)
        (18 * v + 18 * M + 41) le_rfl (by omega)
      omega

/-! ## The implication rows -/

def s3p_bA : Cmd :=
  .seq (emitZ 6) (.seq (emitL [neg]) (.seq (emitZ 2) (.seq (emitL [zero, pos, sep])
    (.push 6 true))))

def s3p_loopA : Cmd := .loop (.pop 5 .brk s3p_bA s3p_bA)

theorem s3p_ex_bA (O : List SatSym) (n p t : ℕ) (τ : ℕ → Str) :
    ExecLe s3p_bA (s3p_S [] O n 0 p t τ)
      (.norm (s3p_S [] (O ++ (s3p_a n t ++ [sep])) n 0 p (t + 1) τ)) (9 * t + 9 * n + 20) := by
  have h1 := s3p_ex_Z6 [] O n 0 p t τ
  have h2 := s3p_ex_L [] (O ++ zs (2 * t)) n 0 p t τ [neg]
  have h3 := s3p_ex_Z2 [] (O ++ zs (2 * t) ++ [neg]) n 0 p t τ
  have h4 := s3p_ex_L [] (O ++ zs (2 * t) ++ [neg] ++ zs (2 * n)) n 0 p t τ [zero, pos, sep]
  have h5 := s3p_ex_push6 [] (O ++ zs (2 * t) ++ [neg] ++ zs (2 * n) ++ [zero, pos, sep]) n 0 p t τ
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ (by simp; omega)
  simp [s3p_a, s3p_two, zs, List.replicate_succ', List.append_assoc]

theorem s3p_ex_loopA (n : ℕ) (τ : ℕ → Str) : ∀ (p t : ℕ) (O : List SatSym),
    ExecLe s3p_loopA (s3p_S [] O n 0 p t τ)
      (.norm (s3p_S [] (O ++ ((List.range' t p).map (s3p_a n)).flatMap (· ++ [sep])) n 0 0
        (t + p) τ))
      (p * (9 * (t + p) + 9 * n + 21) + 2)
  | 0, t, O => (ExecLe.loop_brk (ExecLe.pop_nil (s3p_S_5 ..) (ExecLe.brk _))).cast
      (by simp) (by simp)
  | p + 1, t, O => by
    have hb : ExecLe (.pop 5 .brk s3p_bA s3p_bA) (s3p_S [] O n 0 (p + 1) t τ)
        (.norm (s3p_S [] (O ++ (s3p_a n t ++ [sep])) n 0 p (t + 1) τ)) (9 * t + 9 * n + 21) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate p true)
        (by rw [s3p_S_5, List.replicate_succ]) ?_
      rw [s3p_upd5]
      exact s3p_ex_bA O n p t τ
    have ih := s3p_ex_loopA n τ p (t + 1) (O ++ (s3p_a n t ++ [sep]))
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · rw [show t + 1 + p = t + (p + 1) by omega]; simp [List.range'_succ, List.append_assoc]
    · rw [show t + 1 + p = t + (p + 1) by omega]
      have := s3p_mono p (9 * (t + (p + 1)) + 9 * n + 21) (9 * (t + (p + 1)) + 9 * n + 21)
        (9 * t + 9 * n + 21) le_rfl (by omega)
      omega

end Pnp.Karp.Sat3Occ
