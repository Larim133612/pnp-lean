import Pnp.Karp.OneInThreeProgA
import Pnp.Karp.LongestProg
import Pnp.Karp.ThreeSATProg

/-!
# ONE-IN-THREE 3SAT: the reduction program and SAT ≤ₚ ONE-IN-THREE 3SAT

`oip_cmd` computes `oiT` on the bit code of its input word `x` (stack layout `st2` of
`Pnp/Karp/CliqueGen.lean`, after the common prefix `lgp_wrap` of `Pnp/Karp/LongestProg.lean`):

* `2`: the rest of the code of `trunc x`; `3`: the code of the current clause `c`;
  `4`: a scan copy / read buffer;
* registers: `5` `L = NV x`, `7` `13 k`, `8` `13 (M - k)` (resp. `13 (M - k - 1)`), `9`
  `L - |c|`, `10` the number of literals of `c`, `12` the selection countdown `u`, `6`, `11`
  temporaries.

The header loop `oip_cnt` computes `L` and `13 M`; the clause loop `oip_mainL` reads a clause,
counts its literals and prints the rows `oip_spec n` (`oip_rowC`: the selected clause copy
`oip_sel`, the zero runs, the constant pattern).  The output is `oip_out … = oiT x`
(`oip_oiT`, `Pnp/Karp/OneInThreeProgA.lean`).  Time `O(n²)`.  `sat_le_oi_of` composes it with
the 3-SAT program `redCmd` (`Pnp/Karp/ThreeSATProg.lean`).
-/

namespace Pnp.Karp.OneInThree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso

/-! ## Primitives -/

section Prim
variable {W O Q o : Str}

theorem oip_upd2_2 {v : ℕ → ℕ} (W' : Str) : update (Clique.st2 W O Q o v) 2 W' = Clique.st2 W' O Q o v := by
  funext j; unfold Clique.st2; simp only [update_apply]; split_ifs <;> simp_all

theorem oip_ex_pushR {r : ℕ} (hr : 5 ≤ r) (m : ℕ) (v : ℕ → ℕ) :
    ExecLe (pushList r (List.replicate m true)) (Clique.st2 W O Q o v)
      (.norm (Clique.st2 W O Q o (update v r (v r + m)))) (m + 1) := by
  refine (ExecLe.of (exec_pushList r _ _)).cast ?_ (by simp)
  rw [st2_reg hr, List.replicate_append_replicate, Nat.add_comm m, upd2_reg hr]

/-- Pop `m` marks of register `r`. -/
def oip_decN (r : ℕ) : ℕ → Cmd
  | 0 => .skip
  | m + 1 => .seq (.pop r .skip .skip .skip) (oip_decN r m)

theorem oip_ex_decN {r : ℕ} (hr : 5 ≤ r) : ∀ (m : ℕ) (v : ℕ → ℕ),
    ExecLe (oip_decN r m) (Clique.st2 W O Q o v) (.norm (Clique.st2 W O Q o (update v r (v r - m))))
      (3 * m + 1)
  | 0, v => (ExecLe.skip _).cast (by rw [Nat.sub_zero, update_eq_self]) (by omega)
  | m + 1, v => by
    have h1 := Pnp.Karp.Longest.lgp_ex_dec (W := W) (O := O) (Q := Q) (o := o) hr v
    have h2 := oip_ex_decN hr m (update v r (v r - 1))
    refine (h1.seq_norm h2).cast ?_ (by omega)
    rw [update_idem, update_self]; congr 3; omega

theorem oip_ex_drainR {r : ℕ} (hr : 5 ≤ r) (v : ℕ → ℕ) :
    ExecLe (drain r) (Clique.st2 W O Q o v) (.norm (Clique.st2 W O Q o (update v r 0))) (2 * v r + 2) :=
  ex_drain_reg hr o v

/-- Print `zero^(v a)`. -/
def oip_zr (a : ℕ) : Cmd := .seq (copyVia a 6 11) (sip_rep 6 (emL [zero]))

theorem oip_ex_zr {a : ℕ} (ha : 5 ≤ a) (ha6 : a ≠ 6) (ha11 : a ≠ 11) (v : ℕ → ℕ)
    (h6 : v 6 = 0) (h11 : v 11 = 0) (E : List SatSym) :
    ExecLe (oip_zr a) (Clique.st2 W O Q (rv E) v)
      (.norm (Clique.st2 W O Q (rv (E ++ List.replicate (v a) zero)) v)) (9 * v a + 6) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := a) (b := 6) ha (by norm_num)
    ha6 ha11 (by decide) (rv E) v h11
  rw [h6, Nat.zero_add] at q1
  have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := 6) (by norm_num) (emL [zero]) [zero] v 3
    (fun E m => (ex_emL [zero] E _).cast rfl (by simp)) (v a) E
  have hv : update v 6 0 = v := by rw [← h6]; exact update_eq_self _ _
  rw [hv, sip_flatten_single] at q2
  exact (q1.seq_norm q2).cast rfl (by nlinarith)

/-- Peek at stack `k`: break if empty, else restore the bit and run `c`. -/
def oip_pk (k : ℕ) (c : Cmd) : Cmd := .pop k .brk (.seq (.push k false) c) (.seq (.push k true) c)

theorem oip_ex_pk {k : ℕ} {c : Cmd} (σ : ℕ → Str) {b : Bool} {M' : Str} (hk : σ k = b :: M')
    {r : Res} {T : ℕ} (h : ExecLe c σ r T) : ExecLe (oip_pk k c) σ r (T + 2) := by
  have e : update (update σ k M') k (b :: update σ k M' k) = σ := by
    funext j; simp only [update_apply]; split_ifs with h1 <;> simp_all
  refine ExecLe.pop_cons hk ?_
  cases b
  · exact ((ExecLe.push k false _).seq_norm (by rw [e]; exact h)).cast rfl (by omega)
  · exact ((ExecLe.push k true _).seq_norm (by rw [e]; exact h)).cast rfl (by omega)

end Prim


/-! ## Reading a clause, counting its literals -/

section Scan
variable {W O Q o : Str}

/-- Read one symbol of the current clause into stack `4` (break at `sep`). -/
def oip_rdB (s : SatSym) : Cmd := if s = sep then .brk else pushList 4 (rv [s])

/-- Read the current clause (reversed code onto stack `4`). -/
def oip_rd : Cmd := .loop (disp 2 oip_rdB)

theorem oip_ex_rd (O o W' : Str) (v : ℕ → ℕ) : ∀ (c P : List SatSym), sep ∉ c →
    ExecLe oip_rd (Clique.st2 ((c ++ [sep]).flatMap ic ++ W') O (rv P) o v)
      (.norm (Clique.st2 W' O (rv (P ++ c)) o v)) (5 * c.length + 3)
  | [], P, _ => by
    have := ex_disp (k := 2) (f := oip_rdB) (s := sep) (Q' := W')
      (σ := Clique.st2 (([] ++ [sep]).flatMap ic ++ W') O (rv P) o v) (by simp)
      (by rw [oip_upd2_2]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast (by simp) (by simp)
  | s :: c, P, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hb : ExecLe (disp 2 oip_rdB) (Clique.st2 ((s :: c ++ [sep]).flatMap ic ++ W') O (rv P) o v)
        (.norm (Clique.st2 ((c ++ [sep]).flatMap ic ++ W') O (rv (P ++ [s])) o v)) 5 := by
      refine ex_disp (s := s) (Q' := (c ++ [sep]).flatMap ic ++ W') (by simp) ?_
      rw [oip_upd2_2, oip_rdB, if_neg hs]
      refine (ExecLe.of (exec_pushList 4 _ _)).cast ?_ (by cases s <;> simp [rv, ic])
      rw [st2_4, upd2_4, ← rv_append]
    have ih := oip_ex_rd O o W' v c (P ++ [s]) hc
    refine (ExecLe.loop_norm hb ih).cast (by simp) (by simp; omega)

/-- Count one symbol: `L - |c|` (register `9`) and the literals (register `10`). -/
def oip_scB (s : SatSym) : Cmd :=
  if s = zero then .pop 9 .skip .skip .skip else .seq (.pop 9 .skip .skip .skip) (.push 10 true)

def oip_scan : Cmd := .loop (disp 4 oip_scB)

theorem oip_ex_scan : ∀ (l : List SatSym) (v : ℕ → ℕ),
    ExecLe oip_scan (Clique.st2 W O (l.flatMap ic) o v)
      (.norm (Clique.st2 W O [] o (update (update v 9 (v 9 - l.length)) 10
        (v 10 + l.countP (· ≠ zero))))) (6 * l.length + 2)
  | [], v => (ex_disp_nil rfl).cast (by
      simp only [List.length_nil, Nat.sub_zero, update_eq_self, List.countP_nil, Nat.add_zero]
      rfl) (by simp)
  | s :: l, v => by
    have hb : ExecLe (disp 4 oip_scB) (Clique.st2 W O ((s :: l).flatMap ic) o v)
        (.norm (Clique.st2 W O (l.flatMap ic) o (update (update v 9 (v 9 - 1)) 10
          (v 10 + if s = zero then 0 else 1)))) 5 := by
      refine ex_disp (s := s) (Q' := l.flatMap ic) (by simp) ?_
      rw [upd2_4, oip_scB]
      by_cases hs : s = zero
      · rw [if_pos hs]
        refine (Pnp.Karp.Longest.lgp_ex_dec (r := 9) (by norm_num) v).cast ?_ (by omega)
        rw [if_pos hs, Nat.add_zero]; congr 2; funext j; simp only [update_apply]
        split_ifs <;> simp_all
      · rw [if_neg hs]
        refine ((Pnp.Karp.Longest.lgp_ex_dec (r := 9) (by norm_num) v).seq_norm
          (ex_push_reg (r := 10) (by norm_num) o _)).cast ?_ (by omega)
        rw [if_neg hs, update_of_ne (by norm_num)]
    have ih := oip_ex_scan l (update (update v 9 (v 9 - 1)) 10 (v 10 + if s = zero then 0 else 1))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 2; funext j
    simp only [update_apply, List.length_cons, List.countP_cons]
    split_ifs <;> simp_all <;> omega

end Scan


/-! ## Printing one row -/

section Row
variable {W O Q : Str}

/-- Selection step on a literal symbol `s` (after one mark of the countdown was popped). -/
def oip_selX (f : Bool) (s : SatSym) : Cmd :=
  .pop 12 (emL [oip_fl f s]) (.seq (.push 12 true) (emL [zero]))
    (.seq (.push 12 true) (emL [zero]))

/-- Selection step on a symbol `s`. -/
def oip_selB (f : Bool) (s : SatSym) : Cmd :=
  if s = zero then emL [zero] else .pop 12 (emL [zero]) (oip_selX f s) (oip_selX f s)

/-- Print `oip_sel f u l` for the symbols `l` of stack `4` (`u` on register `12`). -/
def oip_selL (f : Bool) : Cmd := .loop (disp 4 (oip_selB f))

theorem oip_ex_selB (f : Bool) (v : ℕ → ℕ) (s : SatSym) (l : List SatSym) (u : ℕ)
    (E : List SatSym) : ∃ a u1, u1 ≤ u ∧ oip_sel f u (s :: l) = a :: oip_sel f u1 l ∧
      ExecLe (oip_selB f s) (Clique.st2 W O Q (rv E) (update v 12 u))
        (.norm (Clique.st2 W O Q (rv (E ++ [a])) (update v 12 u1))) 6 := by
  by_cases hs : s = zero
  · refine ⟨zero, u, le_rfl, by simp [oip_sel, hs], ?_⟩
    rw [oip_selB, if_pos hs]; exact (ex_emL _ _ _).cast rfl (by simp)
  · rw [oip_selB, if_neg hs]
    rcases u with _ | _ | u
    · refine ⟨zero, 0, le_rfl, by simp [oip_sel, hs], ?_⟩
      exact (ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; simp)
        (ex_emL _ _ _)).cast rfl (by simp)
    · refine ⟨oip_fl f s, 0, by omega, by simp [oip_sel, hs], ?_⟩
      refine (ExecLe.pop_same (b := true) (s := [])
        (by rw [st2_reg (by norm_num)]; simp) ?_).cast rfl (show 4 + 1 ≤ 6 by omega)
      rw [show ([] : Str) = List.replicate 0 true from rfl, upd2_reg (by norm_num), update_idem]
      exact ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; simp) ((ex_emL _ _ _).cast rfl (by simp))
    · refine ⟨zero, u + 1, by omega, by simp [oip_sel, hs], ?_⟩
      refine (ExecLe.pop_same (b := true) (s := List.replicate (u + 1) true)
        (by rw [st2_reg (by norm_num)]; simp [List.replicate_succ]) ?_).cast rfl
        (show 5 + 1 ≤ 6 by omega)
      rw [upd2_reg (by norm_num), update_idem]
      refine ExecLe.pop_same (b := true) (s := List.replicate u true)
        (by rw [st2_reg (by norm_num)]; simp [List.replicate_succ]) ?_
      rw [upd2_reg (by norm_num), update_idem]
      have h1 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 12) (by norm_num) (rv E)
        (update v 12 u)
      rw [update_idem, update_self] at h1
      exact (h1.seq_norm (ex_emL _ _ _)).cast rfl (by simp)

theorem oip_ex_selL (f : Bool) (v : ℕ → ℕ) : ∀ (l : List SatSym) (u : ℕ) (E : List SatSym),
    ∃ u' ≤ u, ExecLe (oip_selL f) (Clique.st2 W O (l.flatMap ic) (rv E) (update v 12 u))
      (.norm (Clique.st2 W O [] (rv (E ++ oip_sel f u l)) (update v 12 u'))) (8 * l.length + 2)
  | [], u, E => ⟨u, le_rfl, (ex_disp_nil rfl).cast (by simp [oip_sel]) (by simp)⟩
  | s :: l, u, E => by
    obtain ⟨a, u1, hu1, he, hb⟩ := oip_ex_selB (W := W) (O := O) (Q := l.flatMap ic) f v s l u E
    obtain ⟨u', hu', ih⟩ := oip_ex_selL f v l u1 (E ++ [a])
    refine ⟨u', by omega, ?_⟩
    have hd := ex_disp (k := 4) (f := oip_selB f) (s := s) (Q' := l.flatMap ic)
      (σ := Clique.st2 W O ((s :: l).flatMap ic) (rv E) (update v 12 u)) (by simp)
      (by rw [upd2_4]; exact hb)
    refine (ExecLe.loop_norm hd ih).cast (by rw [he]; simp) (by simp; omega)

/-- Print one row `oip_rowO c (v 9) (v 7) (v 8) r` (the clause `c` on stack `3`). -/
def oip_rowCmd (r : ℕ × Bool × List SatSym) : Cmd :=
  .seq (copyVia 3 4 11) (.seq (pushList 12 (List.replicate r.1 true)) (.seq (oip_selL r.2.1)
    (.seq (drain 12) (.seq (oip_zr 9) (.seq (oip_zr 7) (.seq (emL r.2.2)
      (.seq (oip_zr 8) (emL [sep]))))))))

theorem oip_ex_rowC (c : List SatSym) (r : ℕ × Bool × List SatSym) (v : ℕ → ℕ) (h6 : v 6 = 0)
    (h11 : v 11 = 0) (h12 : v 12 = 0) (E : List SatSym) :
    ExecLe (oip_rowCmd r) (Clique.st2 W (c.flatMap ic) [] (rv E) v)
      (.norm (Clique.st2 W (c.flatMap ic) [] (rv (E ++ oip_rowO c (v 9) (v 7) (v 8) r)) v))
      (18 * c.length + 9 * (v 9 + v 7 + v 8) + 2 * r.2.2.length + 3 * r.1 + 40) := by
  have q1 := ExecLe.of (exec_copyVia (a := 3) (b := 4) (t := 11) (by decide) (by decide)
    (by decide) (Clique.st2 W (c.flatMap ic) [] (rv E) v) (by rw [st2_reg (by norm_num), h11]; rfl))
  rw [st2_3, st2_4, List.append_nil, upd2_4, length_flatMap_ic] at q1
  have q2 := oip_ex_pushR (W := W) (O := c.flatMap ic) (Q := c.flatMap ic) (o := rv E)
    (r := 12) (by norm_num) r.1 v
  rw [h12, Nat.zero_add] at q2
  obtain ⟨u', hu', q3⟩ := oip_ex_selL (W := W) (O := c.flatMap ic) r.2.1 v c r.1 E
  have q4 := oip_ex_drainR (W := W) (O := c.flatMap ic) (Q := []) (o := rv (E ++ oip_sel r.2.1 r.1 c))
    (r := 12) (by norm_num) (update v 12 u')
  rw [update_idem, update_self, show (0 : ℕ) = v 12 from h12.symm, update_eq_self] at q4
  set E1 := E ++ oip_sel r.2.1 r.1 c
  have q5 := oip_ex_zr (W := W) (O := c.flatMap ic) (Q := []) (a := 9) (by norm_num) (by norm_num)
    (by norm_num) v h6 h11 E1
  have q6 := oip_ex_zr (W := W) (O := c.flatMap ic) (Q := []) (a := 7) (by norm_num) (by norm_num)
    (by norm_num) v h6 h11 (E1 ++ List.replicate (v 9) zero)
  set E2 := E1 ++ List.replicate (v 9) zero ++ List.replicate (v 7) zero
  have q7 := ex_emL (W := W) (O := c.flatMap ic) (Q := []) r.2.2 E2 v
  have q8 := oip_ex_zr (W := W) (O := c.flatMap ic) (Q := []) (a := 8) (by norm_num) (by norm_num)
    (by norm_num) v h6 h11 (E2 ++ r.2.2)
  have q9 := ex_emL (W := W) (O := c.flatMap ic) (Q := []) [sep]
    (E2 ++ r.2.2 ++ List.replicate (v 8) zero) v
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm (q8.seq_norm q9)))))))).cast ?_ (by simp only [List.length_singleton]; omega)
  simp [E2, E1, oip_rowO, List.append_assoc]

end Row


/-! ## The rows of a clause -/

section Rows
variable {W : Str}

/-- Print the rows `rs`. -/
def oip_rowsC : List (ℕ × Bool × List SatSym) → Cmd
  | [] => .skip
  | r :: rs => .seq (oip_rowCmd r) (oip_rowsC rs)

theorem oip_ex_rowsC (c : List SatSym) (v : ℕ → ℕ) (h6 : v 6 = 0) (h11 : v 11 = 0)
    (h12 : v 12 = 0) : ∀ (rs : List (ℕ × Bool × List SatSym)) (E : List SatSym),
    (∀ r ∈ rs, r.1 ≤ 3 ∧ r.2.2.length ≤ 13) →
    ExecLe (oip_rowsC rs) (Clique.st2 W (c.flatMap ic) [] (rv E) v)
      (.norm (Clique.st2 W (c.flatMap ic) []
        (rv (E ++ rs.flatMap (oip_rowO c (v 9) (v 7) (v 8)))) v))
      (rs.length * (18 * c.length + 9 * (v 9 + v 7 + v 8) + 75) + 1)
  | [], E, _ => (ExecLe.skip _).cast (by simp) (by simp)
  | r :: rs, E, h => by
    have h1 := oip_ex_rowC (W := W) c r v h6 h11 h12 E
    have h2 := oip_ex_rowsC c v h6 h11 h12 rs (E ++ oip_rowO c (v 9) (v 7) (v 8) r)
      (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    have hr := h r List.mem_cons_self
    refine (h1.seq_norm h2).cast (by simp [List.append_assoc]) ?_
    simp only [List.length_cons]; nlinarith

theorem oip_spec_ok (n : ℕ) : ∀ r ∈ oip_spec n, r.1 ≤ 3 ∧ r.2.2.length ≤ 13 := by
  unfold oip_spec oip_padS; split_ifs <;> decide

theorem oip_spec_len (n : ℕ) : (oip_spec n).length ≤ 9 := by
  unfold oip_spec oip_padS; split_ifs <;> simp

theorem oip_spec_ge {n : ℕ} (h : 3 ≤ n) : oip_spec n = oip_spec 3 := by
  unfold oip_spec oip_padS
  simp [show 0 < n by omega, show 1 < n by omega, show 2 < n by omega]

def oip_d2 : Cmd :=
  .pop 10 (oip_rowsC (oip_spec 2)) (oip_rowsC (oip_spec 3)) (oip_rowsC (oip_spec 3))
def oip_d1 : Cmd := .pop 10 (oip_rowsC (oip_spec 1)) oip_d2 oip_d2

/-- Print the rows of a clause with `v 10` literals. -/
def oip_dispC : Cmd := .pop 10 (oip_rowsC (oip_spec 0)) oip_d1 oip_d1

theorem oip_ex_dispC (c : List SatSym) (v : ℕ → ℕ) (h6 : v 6 = 0) (h11 : v 11 = 0)
    (h12 : v 12 = 0) (E : List SatSym) (m : ℕ) :
    ExecLe oip_dispC (Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 m))
      (.norm (Clique.st2 W (c.flatMap ic) []
        (rv (E ++ (oip_spec m).flatMap (oip_rowO c (v 9) (v 7) (v 8))))
        (update v 10 (m - 3))))
      (9 * (18 * c.length + 9 * (v 9 + v 7 + v 8) + 75) + 4) := by
  have R : ∀ (n m j : ℕ), n ≤ 3 → oip_spec m = oip_spec n →
      ExecLe (oip_rowsC (oip_spec n)) (Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 j))
      (.norm (Clique.st2 W (c.flatMap ic) []
        (rv (E ++ (oip_spec m).flatMap (oip_rowO c (v 9) (v 7) (v 8)))) (update v 10 j)))
      (9 * (18 * c.length + 9 * (v 9 + v 7 + v 8) + 75) + 1) := by
    intro n m j _ hm
    have := oip_ex_rowsC (W := W) c (update v 10 j) (by simp [h6]) (by simp [h11])
      (by simp [h12]) (oip_spec n) E (oip_spec_ok n)
    simp only [update_of_ne (show (9 : ℕ) ≠ 10 by decide), update_of_ne (show (7 : ℕ) ≠ 10 by decide),
      update_of_ne (show (8 : ℕ) ≠ 10 by decide)] at this
    rw [hm]
    exact this.mono (by have := oip_spec_len n; nlinarith)
  have st : ∀ m, Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 m) 10 =
      List.replicate m true := fun m => by rw [st2_reg (by norm_num)]; simp
  have pp : ∀ m, Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 (m + 1)) 10 =
      true :: List.replicate m true := fun m => by rw [st]; rfl
  have uu : ∀ m, update (Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 (m + 1))) 10
      (List.replicate m true) = Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 m) := by
    intro m; rw [upd2_reg (by norm_num), update_idem]
  have popS : ∀ {c' cn : Cmd} {r : Res} {T : ℕ} (m : ℕ),
      ExecLe c' (Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 m)) r T →
      ExecLe (.pop 10 cn c' c') (Clique.st2 W (c.flatMap ic) [] (rv E) (update v 10 (m + 1))) r
        (T + 1) := fun m h => ExecLe.pop_same (pp m) (by rw [uu]; exact h)
  rcases m with _ | _ | _ | n
  · exact (ExecLe.pop_nil (st 0) (R 0 0 0 (by norm_num) rfl)).cast (by simp) (by omega)
  · exact (popS (cn := oip_rowsC (oip_spec 0)) 0
      (ExecLe.pop_nil (st 0) (R 1 1 0 (by norm_num) rfl))).cast (by simp) (by omega)
  · exact (popS (cn := oip_rowsC (oip_spec 0)) 1 (popS (cn := oip_rowsC (oip_spec 1)) 0
      (ExecLe.pop_nil (st 0) (R 2 2 0 (by norm_num) rfl)))).cast (by simp) (by omega)
  · exact (popS (cn := oip_rowsC (oip_spec 0)) (n + 2) (popS (cn := oip_rowsC (oip_spec 1)) (n + 1)
      (popS (cn := oip_rowsC (oip_spec 2)) n
        (R 3 (n + 1 + 1 + 1) n (by norm_num) (oip_spec_ge (by omega)))))).cast (by simp)
      (by omega)

end Rows


/-! ## One clause -/

/-- The registers between clauses: `5` `L`, `7` `P`, `8` `S`, `9` `D`, `10` `N`. -/
def oip_v (L P S D N : ℕ) : ℕ → ℕ := fun r =>
  if r = 5 then L else if r = 7 then P else if r = 8 then S else if r = 9 then D else
  if r = 10 then N else 0

local macro "oipv" : tactic =>
  `(tactic| (funext r; simp only [oip_v, update_apply]; split_ifs <;> simp_all))

section Clause
variable (L P S D N : ℕ)
@[simp] theorem oip_v5 : oip_v L P S D N 5 = L := rfl
@[simp] theorem oip_v6 : oip_v L P S D N 6 = 0 := rfl
@[simp] theorem oip_v7 : oip_v L P S D N 7 = P := rfl
@[simp] theorem oip_v8 : oip_v L P S D N 8 = S := rfl
@[simp] theorem oip_v9 : oip_v L P S D N 9 = D := rfl
@[simp] theorem oip_v10 : oip_v L P S D N 10 = N := rfl
@[simp] theorem oip_v11 : oip_v L P S D N 11 = 0 := rfl
@[simp] theorem oip_v12 : oip_v L P S D N 12 = 0 := rfl
theorem oip_vu5 (x : ℕ) : update (oip_v L P S D N) 5 x = oip_v x P S D N := by oipv
theorem oip_vu7 (x : ℕ) : update (oip_v L P S D N) 7 x = oip_v L x S D N := by oipv
theorem oip_vu8 (x : ℕ) : update (oip_v L P S D N) 8 x = oip_v L P x D N := by oipv
theorem oip_vu9 (x : ℕ) : update (oip_v L P S D N) 9 x = oip_v L P S x N := by oipv
theorem oip_vu10 (x : ℕ) : update (oip_v L P S D N) 10 x = oip_v L P S D x := by oipv
theorem oip_v_zero : (fun _ : ℕ => (0 : ℕ)) = oip_v 0 0 0 0 0 := by
  funext r; simp only [oip_v]; split_ifs <;> rfl
end Clause

/-- Process one clause. -/
def oip_clC : Cmd :=
  .seq oip_rd (.seq (move 4 3) (.seq (oip_decN 8 13) (.seq (copyVia 5 9 11)
    (.seq (copyVia 3 4 11) (.seq oip_scan (.seq oip_dispC (.seq (drain 10) (.seq (drain 9)
      (.seq (drain 3) (pushList 7 (List.replicate 13 true)))))))))))

/-- Time bound of one clause. -/
def oip_TC (n L P S : ℕ) : ℕ := 300 * n + 100 * (L + P + S) + 1000

theorem oip_ex_clC (L P S : ℕ) (c : List SatSym) (hc : sep ∉ c) (W' : Str) (E : List SatSym) :
    ExecLe oip_clC (Clique.st2 ((c ++ [sep]).flatMap ic ++ W') [] [] (rv E) (oip_v L P S 0 0))
      (.norm (Clique.st2 W' [] [] (rv (E ++ (oip_spec (c.countP (· ≠ zero))).flatMap
        (oip_rowO c (L - c.length) P (S - 13)))) (oip_v L (P + 13) (S - 13) 0 0)))
      (oip_TC c.length L P S) := by
  have p1 := oip_ex_rd [] (rv E) W' (oip_v L P S 0 0) c [] hc
  rw [rv_nil, List.nil_append] at p1
  have p2 := exec_move (a := 4) (b := 3) (by decide) (rv c)
    (Clique.st2 W' [] (rv c) (rv E) (oip_v L P S 0 0)) rfl
  rw [upd2_4, st2_3, List.append_nil, upd2_3,
    show (rv c).reverse = c.flatMap ic by simp [rv]] at p2
  have p3 := oip_ex_decN (W := W') (O := c.flatMap ic) (Q := []) (o := rv E) (r := 8)
    (by norm_num) 13 (oip_v L P S 0 0)
  rw [oip_v8, oip_vu8] at p3
  have p4 := ex_copy_reg (W := W') (O := c.flatMap ic) (Q := []) (a := 5) (b := 9) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) (oip_v L P (S - 13) 0 0) rfl
  rw [oip_v9, oip_v5, Nat.zero_add, oip_vu9] at p4
  have p5 := ExecLe.of (exec_copyVia (a := 3) (b := 4) (t := 11) (by decide) (by decide)
    (by decide) (Clique.st2 W' (c.flatMap ic) [] (rv E) (oip_v L P (S - 13) L 0))
    (by rw [st2_reg (by norm_num)]; rfl))
  rw [st2_3, st2_4, List.append_nil, upd2_4, length_flatMap_ic] at p5
  have p6 := oip_ex_scan (W := W') (O := c.flatMap ic) (o := rv E) c (oip_v L P (S - 13) L 0)
  rw [oip_v9, oip_v10, Nat.zero_add, oip_vu9, oip_vu10] at p6
  set n := c.countP (· ≠ zero)
  have p7 := oip_ex_dispC (W := W') c (oip_v L P (S - 13) (L - c.length) n) rfl rfl rfl E n
  rw [oip_vu10, oip_vu10, oip_v9, oip_v7, oip_v8] at p7
  set E1 := E ++ (oip_spec n).flatMap (oip_rowO c (L - c.length) P (S - 13))
  have p8 := oip_ex_drainR (W := W') (O := c.flatMap ic) (Q := []) (o := rv E1) (r := 10)
    (by norm_num) (oip_v L P (S - 13) (L - c.length) (n - 3))
  rw [oip_v10, oip_vu10] at p8
  have p9 := oip_ex_drainR (W := W') (O := c.flatMap ic) (Q := []) (o := rv E1) (r := 9)
    (by norm_num) (oip_v L P (S - 13) (L - c.length) 0)
  rw [oip_v9, oip_vu9] at p9
  have p10 := ExecLe.of (exec_drain 3 _ (Clique.st2 W' (c.flatMap ic) [] (rv E1)
    (oip_v L P (S - 13) 0 0)) rfl)
  rw [upd2_3, st2_3, length_flatMap_ic] at p10
  have p11 := oip_ex_pushR (W := W') (O := []) (Q := []) (o := rv E1) (r := 7) (by norm_num) 13
    (oip_v L P (S - 13) 0 0)
  rw [oip_v7, oip_vu7] at p11
  have hn : n ≤ c.length := List.countP_le_length
  refine (p1.seq_norm ((ExecLe.of p2).seq_norm (p3.seq_norm (p4.seq_norm
    (p5.seq_norm (p6.seq_norm (p7.seq_norm (p8.seq_norm (p9.seq_norm (p10.seq_norm
      p11)))))))))).cast rfl ?_
  unfold oip_TC
  rw [show (rv c).length = 2 * c.length by rw [rv, List.length_reverse, length_flatMap_ic]]
  omega


/-! ## The clause loop -/

/-- The clause loop. -/
def oip_mainL : Cmd := .loop (oip_pk 2 oip_clC)

theorem oip_ex_mainL (L M Z : ℕ) (hL : L ≤ Z) (hM : M ≤ Z) :
    ∀ (cs : List (List SatSym)) (k : ℕ) (E : List SatSym),
    (∀ c ∈ cs, sep ∉ c ∧ c.length ≤ Z) → k + cs.length = M →
    ExecLe oip_mainL (Clique.st2 ((cs.flatMap (· ++ [sep])).flatMap ic) [] [] (rv E)
        (oip_v L (13 * k) (13 * (M - k)) 0 0))
      (.norm (Clique.st2 [] [] [] (rv (E ++ oip_out L M k cs)) (oip_v L (13 * M) 0 0 0)))
      (cs.length * (oip_TC Z Z (13 * Z) (13 * Z) + 2) + 2)
  | [], k, E, _, hk => by
    simp only [List.length_nil, Nat.add_zero] at hk; subst hk
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast ?_ (by simp)
    simp [oip_out]
  | c :: cs, k, E, hcs, hk => by
    have hc := hcs c List.mem_cons_self
    simp only [List.length_cons] at hk
    have hW : (((c :: cs).flatMap (· ++ [sep])).flatMap ic) =
        (c ++ [sep]).flatMap ic ++ (cs.flatMap (· ++ [sep])).flatMap ic := by simp
    have hne : ((c ++ [sep]).flatMap ic ++ (cs.flatMap (· ++ [sep])).flatMap ic) ≠ [] := by
      simp [ic]
    obtain ⟨b, M', hbm⟩ := List.exists_cons_of_ne_nil hne
    have h1 := oip_ex_clC L (13 * k) (13 * (M - k)) c hc.1 ((cs.flatMap (· ++ [sep])).flatMap ic) E
    have h2 := oip_ex_pk (k := 2) _ (by rw [st2_2]; exact hbm) h1
    rw [show 13 * k + 13 = 13 * (k + 1) by ring,
      show 13 * (M - k) - 13 = 13 * (M - (k + 1)) by omega] at h2
    have ih := oip_ex_mainL L M Z hL hM cs (k + 1)
      (E ++ (oip_spec (c.countP (· ≠ zero))).flatMap
        (oip_rowO c (L - c.length) (13 * k) (13 * (M - (k + 1)))))
      (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) (by omega)
    rw [hW]
    refine (ExecLe.loop_norm h2 ih).cast ?_ ?_
    · simp only [oip_out, oip_clO, List.append_assoc]
      rw [show 13 * (M - (k + 1)) = 13 * (M - k - 1) by omega]
    · have : oip_TC c.length L (13 * k) (13 * (M - k)) ≤ oip_TC Z Z (13 * Z) (13 * Z) := by
        unfold oip_TC; have := hc.2; omega
      simp only [List.length_cons]; nlinarith

/-! ## The header and the whole program -/

/-- Header count: `|trunc x|` (register `5`) and `13 M` (register `8`). -/
def oip_cntB (s : SatSym) : Cmd :=
  if s = sep then .seq (.push 5 true) (pushList 8 (List.replicate 13 true)) else .push 5 true

def oip_cnt : Cmd := .loop (disp 4 oip_cntB)

theorem oip_ex_cnt {W O o : Str} : ∀ (l : List SatSym) (a S : ℕ),
    ExecLe oip_cnt (Clique.st2 W O (l.flatMap ic) o (oip_v a 0 S 0 0))
      (.norm (Clique.st2 W O [] o (oip_v (a + l.length) 0 (S + 13 * l.count sep) 0 0)))
      (20 * l.length + 2)
  | [], a, S => (ex_disp_nil rfl).cast (by simp) (by simp)
  | s :: l, a, S => by
    have hb : ExecLe (disp 4 oip_cntB) (Clique.st2 W O ((s :: l).flatMap ic) o (oip_v a 0 S 0 0))
        (.norm (Clique.st2 W O (l.flatMap ic) o
          (oip_v (a + 1) 0 (S + 13 * if s = sep then 1 else 0) 0 0))) 18 := by
      refine ex_disp (s := s) (Q' := l.flatMap ic) (by simp) ?_
      rw [upd2_4, oip_cntB]
      have h5 := ex_push_reg (W := W) (O := O) (Q := l.flatMap ic) (r := 5) (by norm_num) o
        (oip_v a 0 S 0 0)
      rw [oip_v5, oip_vu5] at h5
      by_cases hs : s = sep
      · rw [if_pos hs]
        have h8 := oip_ex_pushR (W := W) (O := O) (Q := l.flatMap ic) (o := o) (r := 8)
          (by norm_num) 13 (oip_v (a + 1) 0 S 0 0)
        rw [oip_v8, oip_vu8] at h8
        exact (h5.seq_norm h8).cast (by rw [if_pos hs]) (by omega)
      · rw [if_neg hs]; exact h5.cast (by simp [hs]) (by omega)
    have ih := oip_ex_cnt (W := W) (O := O) (o := o) l (a + 1)
      (S + 13 * if s = sep then 1 else 0)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 3
    · simp; omega
    · rw [List.count_cons]; split_ifs <;> simp_all; ring

/-- The main phase. -/
def oip_main : Cmd := .seq oip_cnt (.seq (.push 5 true) oip_mainL)

/-- The reduction program for `oiT`. -/
def oip_cmd : Cmd := Pnp.Karp.Longest.lgp_wrap oip_main

theorem oip_T_le (n : ℕ) : 5000 * (n + 2) ^ 2 ≤ tb 20 n := by
  unfold tb
  have h7 : 2 ^ 18 ≤ (n + 2) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have e : (n + 2) ^ 20 = (n + 2) ^ 18 * (n + 2) ^ 2 := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (le_trans (by norm_num) h7)

theorem oip_exec_cmd (x : Str) : ∃ σ', ExecLe oip_cmd (init [x]).stk (.norm σ') (tb 20 x.length) ∧
    σ' 1 = ((oiT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set cl := clauses w
  set T := trunc w
  set WW := T.flatMap ic
  set M := cl.length
  set L := T.length + 1
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hTw : T.length ≤ w.length := length_trunc_le w
  have hcnt : T.count sep = M := Pnp.Karp.Longest.lgp_cnt_trunc w
  have hMT : M ≤ T.length := by rw [← hcnt]; exact List.count_le_length
  have m1 := oip_ex_cnt (W := WW) (O := []) (o := rv []) T 0 0
  rw [Nat.zero_add, Nat.zero_add, hcnt] at m1
  have m2 := ex_push_reg (W := WW) (O := []) (Q := []) (r := 5) (by norm_num) (rv [])
    (oip_v T.length 0 (13 * M) 0 0)
  rw [oip_v5, oip_vu5] at m2
  have m3 := oip_ex_mainL L M (x.length + 1) (by omega) (by omega) cl 0 []
    (fun c hc => ⟨sep_not_mem_clauses w c hc, by
      have := oip_len_le cl c hc
      rw [show cl.flatMap (· ++ [sep]) = T from rfl] at this; omega⟩) (by simp [M])
  rw [Nat.mul_zero, Nat.sub_zero] at m3
  have mm := m1.seq_norm (m2.seq_norm m3)
  rw [← oip_v_zero] at mm
  refine ⟨_, (Pnp.Karp.Longest.lgp_ex_wrap x oip_main _ _ mm).mono ?_, ?_⟩
  · refine le_trans ?_ (oip_T_le _)
    unfold oip_TC
    have a1 : M ≤ x.length := by omega
    have a2 : T.length ≤ x.length := by omega
    nlinarith
  · simp only [st2_1, rv, List.nil_append]
    rw [oip_oiT]; rfl

/-! ## SAT ≤ₚ ONE-IN-THREE 3SAT -/

/-- **`oiT` is polynomial-time computable.** -/
theorem oip_oiT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    oiT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    oip_cmd 1 20 (fun x => oiT (FunBridge.dec2 x)) oip_exec_cmd
    oiT (fun t => (congrArg oiT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **`red` (SAT → 3-SAT, M34) is polynomial-time computable.** -/
theorem oip_red_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    Pnp.Karp.ThreeSAT.red) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    Pnp.Karp.ThreeSAT.redCmd 1 4 (fun x => Pnp.Karp.ThreeSAT.red (FunBridge.dec2 x)) Pnp.Karp.ThreeSAT.exec_redCmd
    Pnp.Karp.ThreeSAT.red (fun t => (congrArg Pnp.Karp.ThreeSAT.red (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ ONE-IN-THREE 3SAT**, given the correctness of `oiI = oiT ∘ red`. -/
theorem sat_le_oi_of (h : ∀ w, SATLang w ↔ OILang (oiI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang OILang := by
  obtain ⟨hR⟩ := oip_red_computable
  obtain ⟨hO⟩ := oip_oiT_computable
  exact ⟨oiT ∘ Pnp.Karp.ThreeSAT.red, Pnp.TM2Comp.comp hR hO, h⟩

end Pnp.Karp.OneInThree
