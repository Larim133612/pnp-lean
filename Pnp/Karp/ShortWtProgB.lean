import Pnp.Karp.ShortWt
import Pnp.Karp.LongestProg

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH reduction program, stage 2: the graph

`swp_redB`, on the bit string `x` (`u = dec2 x`, rows `h :: as`), prints
`swp_G u = ([h, h, [], zr n] ++ swE n 0 as).flatMap (· ++ [sep])` (`n = |as|`), in the layout
`st2` of `Pnp/Karp/CliqueGen.lean`: stacks `3` and `4` both scan the rows (each row is copied
twice per item), register `5` holds `i`, register `8` holds `n + 1 + i`, register `9` counts
the remaining rows.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Longest

/-- Rows followed by separators. -/
def swp_fl (L : List (List SatSym)) : List SatSym := L.flatMap (· ++ [sep])

theorem swp_fl_cons (a : List SatSym) (L : List (List SatSym)) :
    swp_fl (a :: L) = a ++ sep :: swp_fl L := by simp [swp_fl]

/-- Stage 2: the graph of the rows `h :: as`. -/
def swp_G (u : List SatSym) : List SatSym :=
  swp_fl ([(clauses u).headD [], (clauses u).headD [], [], zr (clauses u).tail.length] ++
    swE (clauses u).tail.length 0 (clauses u).tail)

/-! ## Copying one row -/

def swp_rb : SatSym → Cmd
  | sep => .brk
  | s => emL [s]

def swp_rl (k : ℕ) : Cmd := .loop (disp k swp_rb)

def swp_row (k : ℕ) : Cmd := .seq (swp_rl k) (emL [sep])

theorem swp_ex_rl3 {W Q : Str} (v : ℕ → ℕ) : ∀ (r R E : List SatSym), sep ∉ r →
    ExecLe (swp_rl 3) (st2 W ((r ++ sep :: R).flatMap ic) Q (rv E) v)
      (.norm (st2 W (R.flatMap ic) Q (rv (E ++ r)) v)) (5 * r.length + 3)
  | [], R, E, _ => by
    have h := ex_disp (k := 3) (f := swp_rb) (s := sep) (Q' := R.flatMap ic)
      (σ := st2 W (([] ++ sep :: R).flatMap ic) Q (rv E) v) (by simp) (ExecLe.brk _)
    exact (ExecLe.loop_brk h).cast (by rw [upd2_3]; simp) (by simp)
  | s :: r, R, E, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hb : ExecLe (disp 3 swp_rb) (st2 W ((s :: r ++ sep :: R).flatMap ic) Q (rv E) v)
        (.norm (st2 W ((r ++ sep :: R).flatMap ic) Q (rv (E ++ [s])) v)) 5 := by
      refine ex_disp (s := s) (Q' := (r ++ sep :: R).flatMap ic) (by simp) ?_
      rw [upd2_3]
      cases s with
      | sep => exact absurd rfl hs
      | zero => exact ex_emL [zero] E v
      | pos => exact ex_emL [pos] E v
      | neg => exact ex_emL [neg] E v
    have ih := swp_ex_rl3 (W := W) (Q := Q) v r R (E ++ [s]) (fun e => hr (List.mem_cons_of_mem _ e))
    exact (ExecLe.loop_norm hb ih).cast (by simp) (by simp only [List.length_cons]; omega)

theorem swp_ex_rl4 {W O : Str} (v : ℕ → ℕ) : ∀ (r R E : List SatSym), sep ∉ r →
    ExecLe (swp_rl 4) (st2 W O ((r ++ sep :: R).flatMap ic) (rv E) v)
      (.norm (st2 W O (R.flatMap ic) (rv (E ++ r)) v)) (5 * r.length + 3)
  | [], R, E, _ => by
    have h := ex_disp (k := 4) (f := swp_rb) (s := sep) (Q' := R.flatMap ic)
      (σ := st2 W O (([] ++ sep :: R).flatMap ic) (rv E) v) (by simp) (ExecLe.brk _)
    exact (ExecLe.loop_brk h).cast (by rw [upd2_4]; simp) (by simp)
  | s :: r, R, E, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hb : ExecLe (disp 4 swp_rb) (st2 W O ((s :: r ++ sep :: R).flatMap ic) (rv E) v)
        (.norm (st2 W O ((r ++ sep :: R).flatMap ic) (rv (E ++ [s])) v)) 5 := by
      refine ex_disp (s := s) (Q' := (r ++ sep :: R).flatMap ic) (by simp) ?_
      rw [upd2_4]
      cases s with
      | sep => exact absurd rfl hs
      | zero => exact ex_emL [zero] E v
      | pos => exact ex_emL [pos] E v
      | neg => exact ex_emL [neg] E v
    have ih := swp_ex_rl4 (W := W) (O := O) v r R (E ++ [s]) (fun e => hr (List.mem_cons_of_mem _ e))
    exact (ExecLe.loop_norm hb ih).cast (by simp) (by simp only [List.length_cons]; omega)

theorem swp_ex_row3 {W Q : Str} (v : ℕ → ℕ) (E : List SatSym) :
    ∀ rows : List (List SatSym), (∀ r ∈ rows, sep ∉ r) →
    ExecLe (swp_row 3) (st2 W ((swp_fl rows).flatMap ic) Q (rv E) v)
      (.norm (st2 W ((swp_fl rows.tail).flatMap ic) Q (rv (E ++ rows.headD [] ++ [sep])) v))
      (5 * (rows.headD []).length + 6)
  | [], _ => by
    have h1 : ExecLe (swp_rl 3) (st2 W ((swp_fl []).flatMap ic) Q (rv E) v)
        (.norm (st2 W ((swp_fl []).flatMap ic) Q (rv E) v)) 2 := ex_disp_nil (by simp [swp_fl])
    exact (h1.seq_norm (ex_emL [sep] E v)).cast (by simp) (by simp)
  | r :: rows, hr => by
    have h1 := swp_ex_rl3 (W := W) (Q := Q) v r (swp_fl rows) E (hr r (by simp))
    rw [← swp_fl_cons] at h1
    exact (h1.seq_norm (ex_emL [sep] (E ++ r) v)).cast (by simp) 
      (by simp only [List.length_cons, List.length_nil, List.headD_cons]; omega)

theorem swp_ex_row4 {W O : Str} (v : ℕ → ℕ) (E : List SatSym) :
    ∀ rows : List (List SatSym), (∀ r ∈ rows, sep ∉ r) →
    ExecLe (swp_row 4) (st2 W O ((swp_fl rows).flatMap ic) (rv E) v)
      (.norm (st2 W O ((swp_fl rows.tail).flatMap ic) (rv (E ++ rows.headD [] ++ [sep])) v))
      (5 * (rows.headD []).length + 6)
  | [], _ => by
    have h1 : ExecLe (swp_rl 4) (st2 W O ((swp_fl []).flatMap ic) (rv E) v)
        (.norm (st2 W O ((swp_fl []).flatMap ic) (rv E) v)) 2 := ex_disp_nil (by simp [swp_fl])
    exact (h1.seq_norm (ex_emL [sep] E v)).cast (by simp) (by simp)
  | r :: rows, hr => by
    have h1 := swp_ex_rl4 (W := W) (O := O) v r (swp_fl rows) E (hr r (by simp))
    rw [← swp_fl_cons] at h1
    exact (h1.seq_norm (ex_emL [sep] (E ++ r) v)).cast (by simp) 
      (by simp only [List.length_cons, List.length_nil, List.headD_cons]; omega)

/-! ## The item loop -/

def swp_body : Cmd :=
  .seq (csp_line 5 zero) (.seq (emL [zero]) (.seq (csp_line 5 zero) (.seq (swp_rl 3)
    (.seq (emL [sep, sep]) (.seq (csp_line 5 zero) (.seq (csp_line 8 zero) (.seq (emL [sep])
    (.seq (swp_rl 4) (.seq (emL [sep]) (.seq (csp_line 8 zero) (.seq (emL [zero])
    (.seq (csp_line 5 zero) (.seq (emL [sep, sep]) (.seq (.push 5 true) (.push 8 true)))))))))))))))

def swp_outer : Cmd := .loop (.pop 9 .brk swp_body swp_body)

/-- The rows of item `i`. -/
def swp_rowO (n i : ℕ) (a : List SatSym) : List SatSym :=
  List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a ++
      [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++
      [sep] ++ a ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [zero] ++
      List.replicate i zero ++ [sep] ++ [sep, sep]

theorem swp_fl_swE (n i : ℕ) (a : List SatSym) (L : List (List SatSym)) :
    swp_fl (swE n i (a :: L)) = swp_rowO n i a ++ swp_fl (swE n (i + 1) L) := by
  simp [swE, swp_fl, swp_rowO, zr, List.replicate_succ]

theorem swp_ex_body {W : Str} (n i : ℕ) (a R E : List SatSym) (v : ℕ → ℕ) (ha : sep ∉ a)
    (e1 : v 5 = i) (e6 : v 6 = 0) (e8 : v 8 = n + 1 + i) (e11 : v 11 = 0) :
    ExecLe swp_body (st2 W ((a ++ sep :: R).flatMap ic) ((a ++ sep :: R).flatMap ic) (rv E) v)
      (.norm (st2 W (R.flatMap ic) (R.flatMap ic) (rv (E ++ swp_rowO n i a))
        (update (update v 5 (v 5 + 1)) 8 (update v 5 (v 5 + 1) 8 + 1))))
      (60 * i + 20 * n + 10 * a.length + 120) := by
  have b1 := csp_ex_line (W := W) (O := (a ++ sep :: R).flatMap ic)
    (Q := (a ++ sep :: R).flatMap ic) (a := 5) (by norm_num) (by norm_num)
    (by norm_num) zero v i e1 e6 e11 E
  have b2 := ex_emL (W := W) (O := (a ++ sep :: R).flatMap ic)
    (Q := (a ++ sep :: R).flatMap ic) [zero] (E ++ List.replicate i zero ++ [sep]) v
  have b3 := csp_ex_line (W := W) (O := (a ++ sep :: R).flatMap ic)
    (Q := (a ++ sep :: R).flatMap ic) (a := 5) (by norm_num) (by norm_num)
    (by norm_num) zero v i e1 e6 e11 (E ++ List.replicate i zero ++ [sep] ++ [zero])
  have b4 := swp_ex_rl3 (W := W) (Q := (a ++ sep :: R).flatMap ic) v a R
    (E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep]) ha
  have b5 := ex_emL (W := W) (O := R.flatMap ic) (Q := (a ++ sep :: R).flatMap ic) [sep, sep] (E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) v
  have b6 := csp_ex_line (W := W) (O := R.flatMap ic) (Q := (a ++ sep :: R).flatMap ic) (a := 5)
    (by norm_num) (by norm_num) (by norm_num) zero v i e1 e6 e11 ((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep])
  have b7 := csp_ex_line (W := W) (O := R.flatMap ic) (Q := (a ++ sep :: R).flatMap ic) (a := 8)
    (by norm_num) (by norm_num) (by norm_num) zero v (n + 1 + i) e8 e6 e11
    ((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep])
  have b8 := ex_emL (W := W) (O := R.flatMap ic) (Q := (a ++ sep :: R).flatMap ic) [sep]
    ((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep])
    v
  have b9 := swp_ex_rl4 (W := W) (O := R.flatMap ic) v a R
    ((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++
      [sep] ++ [sep]) ha
  have b10 := ex_emL (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) [sep] ((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) v
  have b11 := csp_ex_line (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) (a := 8)
    (by norm_num) (by norm_num) (by norm_num) zero v (n + 1 + i) e8 e6 e11 (((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) ++ [sep])
  have b12 := ex_emL (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) [zero]
    (((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep]) v
  have b13 := csp_ex_line (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) (a := 5)
    (by norm_num) (by norm_num) (by norm_num) zero v i e1 e6 e11
    (((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [zero])
  have b14 := ex_emL (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) [sep, sep]
    (((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [zero] ++
      List.replicate i zero ++ [sep]) v
  have b15 := ex_push_reg (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) (r := 5)
    (by norm_num) (rv (((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ [sep, sep])) v
  have b16 := ex_push_reg (W := W) (O := R.flatMap ic) (Q := R.flatMap ic) (r := 8)
    (by norm_num) (rv (((E ++ List.replicate i zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ a) ++ [sep, sep] ++ List.replicate i zero ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [sep] ++ a) ++ [sep] ++ List.replicate (n + 1 + i) zero ++ [sep] ++ [zero] ++ List.replicate i zero ++ [sep] ++ [sep, sep])) (update v 5 (v 5 + 1))
  have hb := b1.seq_norm (b2.seq_norm (b3.seq_norm (b4.seq_norm (b5.seq_norm (b6.seq_norm
    (b7.seq_norm (b8.seq_norm (b9.seq_norm (b10.seq_norm (b11.seq_norm (b12.seq_norm
    (b13.seq_norm (b14.seq_norm (b15.seq_norm b16))))))))))))))
  refine hb.cast (by simp [swp_rowO]) ?_
  simp only [List.length_cons, List.length_nil]
  omega

theorem swp_ex_outer {W : Str} (n N : ℕ) : ∀ (as : List (List SatSym)) (i : ℕ) (E : List SatSym)
    (v : ℕ → ℕ), (∀ a ∈ as, sep ∉ a) → (∀ a ∈ as, a.length ≤ N) → n + 1 + i + as.length ≤ N →
    v 5 = i → v 6 = 0 → (as = [] ∨ v 8 = n + 1 + i) → v 9 = as.length → v 11 = 0 →
    ∃ v', ExecLe swp_outer (st2 W ((swp_fl as).flatMap ic) ((swp_fl as).flatMap ic) (rv E) v)
      (.norm (st2 W [] [] (rv (E ++ swp_fl (swE n i as))) v')) (as.length * (80 * N + 121) + 2)
  | [], i, E, v, _, _, _, _, _, _, h9, _ =>
    ⟨v, (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h9]; rfl)
      (ExecLe.brk _))).cast (by simp [swp_fl, swE]) (by simp)⟩
  | a :: as, i, E, v, hs, hl, hN, h5, h6, h8, h9, h11 => by
    have h8' : v 8 = n + 1 + i := h8.resolve_left (by simp)
    have ha : sep ∉ a := hs a (by simp)
    have hla : a.length ≤ N := hl a (by simp)
    simp only [List.length_cons] at hN h9
    have hb := swp_ex_body (W := W) n i a (swp_fl as) E (update v 9 as.length) ha
      (by simp [h5]) (by simp [h6]) (by simp [h8']) (by simp [h11])
    have hpop : ExecLe (.pop 9 .brk swp_body swp_body)
        (st2 W ((swp_fl (a :: as)).flatMap ic) ((swp_fl (a :: as)).flatMap ic) (rv E) v)
        (.norm (st2 W ((swp_fl as).flatMap ic) ((swp_fl as).flatMap ic) (rv (E ++ swp_rowO n i a))
          (update (update (update v 9 as.length) 5 (update v 9 as.length 5 + 1)) 8
            (update (update v 9 as.length) 5 (update v 9 as.length 5 + 1) 8 + 1))))
        (80 * N + 121) := by
      rw [swp_fl_cons]
      refine (ExecLe.pop_same (T := 60 * i + 20 * n + 10 * a.length + 120) (b := true)
        (s := List.replicate as.length true)
        (by rw [st2_reg (by norm_num), h9]; rfl) ?_).cast rfl ?_
      · rw [upd2_reg (by norm_num)]; exact hb
      · nlinarith
    obtain ⟨v', ih⟩ := swp_ex_outer n N as (i + 1) (E ++ swp_rowO n i a)
      (update (update (update v 9 as.length) 5 (update v 9 as.length 5 + 1)) 8
        (update (update v 9 as.length) 5 (update v 9 as.length 5 + 1) 8 + 1))
      (fun a h => hs a (by simp [h])) (fun a h => hl a (by simp [h])) (by omega)
      (by simp [h5]) (by simp [h6]) (Or.inr (by simp [h8']; omega)) (by simp) (by simp [h11])
    refine ⟨v', (ExecLe.loop_norm hpop ih).cast ?_ ?_⟩
    · rw [swp_fl_swE, List.append_assoc]
    · simp only [List.length_cons]; nlinarith

end Pnp.Karp.ShortWt
