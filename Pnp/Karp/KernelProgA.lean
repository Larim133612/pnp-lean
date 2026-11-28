import Pnp.Karp.Kernel
import Pnp.Karp.SetSplitProg
import Pnp.Karp.SetSplitRed

/-!
# A polynomial-time program for the KERNEL transformer `kerT`, part 1: primitives and loops

Layout `st2` of `Pnp/Karp/CliqueGen.lean`.  Registers: `5` = `|w|` (countdown of the literal
loop), `6` = `3m` (clause loop), then `3M + 2i` (literal loop), `7` = remaining clauses,
`8` = `3·(remaining clauses)`, `11` = temporary.  Stack `3` holds the code of the rest of
`trunc w` (clause loop), stack `4` is the scratch copy for printing one clause row.
-/

namespace Pnp.Karp.Kernel

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SetSplit

/-! ## Register primitives -/

/-- Decrement register `r` (no effect at `0`). -/
def kp_dec (r : ℕ) : Cmd := .pop r .skip .skip .skip

theorem ex_kp_dec {r : ℕ} (hr : 5 ≤ r) (W O Q o : Str) (v : ℕ → ℕ) :
    ExecLe (kp_dec r) (st2 W O Q o v) (.norm (st2 W O Q o (update v r (v r - 1)))) 2 := by
  rcases h : v r with _ | n
  · refine (ExecLe.pop_nil (by rw [st2_reg hr, h]; rfl) (ExecLe.skip _)).cast ?_ le_rfl
    congr 1; apply st2_congr; intro j _; simp only [update_apply]; split_ifs <;> simp_all
  · refine (ExecLe.pop_same (b := true) (s := List.replicate n true)
      (by rw [st2_reg hr, h]; rfl) ?_).cast rfl le_rfl
    rw [upd2_reg hr]; exact (ExecLe.skip _).cast (by simp) le_rfl

theorem ex_move_reg {a b : ℕ} (ha : 5 ≤ a) (hb : 5 ≤ b) (hab : a ≠ b) (W O Q o : Str)
    (v : ℕ → ℕ) :
    ExecLe (move a b) (st2 W O Q o v)
      (.norm (st2 W O Q o (update (update v a 0) b (v b + v a)))) (2 * v a + 2) := by
  refine (ExecLe.of (exec_move hab _ _ (st2_reg ha))).cast ?_ (by simp)
  congr 1
  rw [show ([] : Str) = List.replicate 0 true from rfl, upd2_reg ha, st2_reg hb,
    List.reverse_replicate, ← List.replicate_add, upd2_reg hb]
  congr 1
  simp [Nat.add_comm]

/-- Print `v r` zeros (register `r` is restored, `11` is the temporary). -/
def kp_emZB : Cmd := .seq (.push 11 true) (emL [zero])
def kp_emZL (r : ℕ) : Cmd := .loop (.pop r .brk kp_emZB kp_emZB)
def kp_emZ (r : ℕ) : Cmd := .seq (kp_emZL r) (move 11 r)

theorem ex_kp_emZL {r : ℕ} (hr : 5 ≤ r) (hr11 : r ≠ 11) (W O Q : Str) :
    ∀ (n : ℕ) (E : List SatSym) (v : ℕ → ℕ), v r = n →
    ExecLe (kp_emZL r) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ List.replicate n zero))
        (update (update v r 0) 11 (v 11 + n)))) (6 * n + 2)
  | 0, E, v, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg hr, h]; rfl)
      (ExecLe.brk _))).cast ?_ (by simp)
    rw [List.replicate_zero, List.append_nil]
    congr 1; apply st2_congr; intro j _; simp only [update_apply]; split_ifs <;> simp_all
  | n + 1, E, v, h => by
    have hb : ExecLe (.pop r .brk kp_emZB kp_emZB) (st2 W O Q (rv E) v)
        (.norm (st2 W O Q (rv (E ++ [zero])) (update (update v r n) 11 (v 11 + 1)))) 5 := by
      refine (ExecLe.pop_same (s := List.replicate n true) (T := 4)
        (by rw [st2_reg hr, h]; rfl) ?_).cast rfl le_rfl
      rw [upd2_reg hr]
      have h1 := ex_push_reg (W := W) (O := O) (Q := Q) (show 5 ≤ 11 by norm_num) (rv E)
        (update v r n)
      have h2 := ex_emL (W := W) (O := O) (Q := Q) [zero] E
        (update (update v r n) 11 (update v r n 11 + 1))
      refine (h1.seq_norm h2).cast ?_ (by norm_num)
      rw [update_of_ne (Ne.symm hr11)]
    have ih := ex_kp_emZL hr hr11 W O Q n (E ++ [zero]) (update (update v r n) 11 (v 11 + 1))
      (by rw [update_of_ne hr11, update_self])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    have e1 : E ++ [zero] ++ List.replicate n zero = E ++ List.replicate (n + 1) zero := by
      simp [List.replicate_succ]
    have e2 : update (update (update (update v r n) 11 (v 11 + 1)) r 0) 11
        (update (update v r n) 11 (v 11 + 1) 11 + n) =
        update (update v r 0) 11 (v 11 + (n + 1)) := by
      funext j; simp only [update_apply]; split_ifs <;> simp_all <;> omega
    rw [e1, e2]

theorem ex_kp_emZ {r : ℕ} (hr : 5 ≤ r) (hr11 : r ≠ 11) (W O Q : Str) (E : List SatSym)
    (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (kp_emZ r) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ List.replicate (v r) zero)) v)) (8 * v r + 4) := by
  have h1 := ex_kp_emZL hr hr11 W O Q (v r) E v rfl
  have h2 := ex_move_reg (a := 11) (b := r) (by norm_num) hr (Ne.symm hr11) W O Q
    (rv (E ++ List.replicate (v r) zero)) (update (update v r 0) 11 (v 11 + v r))
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 2
    funext j; simp only [update_apply]; split_ifs <;> simp_all
  · simp [hv]; omega

/-! ## Scanning one clause -/

/-- Print `dblS s` up to the first `sep`. -/
def kp_rg : SatSym → Cmd
  | sep => .brk
  | s => emL (dblS s)

def kp_rowL : Cmd := .loop (disp 4 kp_rg)

theorem ex_kp_rowL (W O : Str) (v : ℕ → ℕ) : ∀ (c rest E : List SatSym), sep ∉ c →
    ExecLe kp_rowL (st2 W O ((c ++ sep :: rest).flatMap ic) (rv E) v)
      (.norm (st2 W O (rest.flatMap ic) (rv (E ++ SetSplit.dbl c)) v)) (7 * c.length + 3)
  | [], rest, E, _ => by
    refine (ExecLe.loop_brk (ex_disp (k := 4) (f := kp_rg) (s := sep) (Q' := rest.flatMap ic)
      (by simp) (ExecLe.brk _))).cast ?_ (by simp)
    rw [upd2_4]; simp [SetSplit.dbl]
  | s :: c, rest, E, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hg : kp_rg s = emL (dblS s) := by cases s <;> simp_all [kp_rg]
    have hl : (dblS s).length = 2 := by cases s <;> rfl
    have hb := ex_disp (k := 4) (f := kp_rg) (s := s) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := st2 W O ((s :: c ++ sep :: rest).flatMap ic) (rv E) v) (by simp)
      (by rw [upd2_4, hg]; exact ex_emL (dblS s) E v)
    have ih := ex_kp_rowL W O v c rest (E ++ dblS s) hc
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [hl]; simp; omega)
    simp [SetSplit.dbl, List.append_assoc]

/-- Skip stack `3` past the first `sep`. -/
def kp_sg : SatSym → Cmd
  | sep => .brk
  | _ => .skip

def kp_skipL : Cmd := .loop (disp 3 kp_sg)

theorem ex_kp_skipL (W Q o : Str) (v : ℕ → ℕ) : ∀ (c rest : List SatSym), sep ∉ c →
    ExecLe kp_skipL (st2 W ((c ++ sep :: rest).flatMap ic) Q o v)
      (.norm (st2 W (rest.flatMap ic) Q o v)) (3 * c.length + 3)
  | [], rest, _ => by
    refine (ExecLe.loop_brk (ex_disp (k := 3) (f := kp_sg) (s := sep) (Q' := rest.flatMap ic)
      (by simp) (ExecLe.brk _))).cast ?_ (by simp)
    rw [upd2_3]
  | s :: c, rest, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hg : kp_sg s = .skip := by cases s <;> simp_all [kp_sg]
    have hb := ex_disp (k := 3) (f := kp_sg) (s := s) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := st2 W ((s :: c ++ sep :: rest).flatMap ic) Q o v) (by simp)
      (by rw [upd2_3, hg]; exact ExecLe.skip _)
    have ih := ex_kp_skipL W Q o v c rest hc
    refine (ExecLe.loop_norm hb ih).cast rfl (by simp; omega)

/-! ## Counting the clauses -/

def kp_cg : SatSym → Cmd
  | sep => .seq (.push 7 true) (.seq (.push 8 true) (.seq (.push 8 true) (.push 8 true)))
  | _ => .skip

def kp_cntL : Cmd := .loop (disp 4 kp_cg)

theorem ex_kp_cntL (W O o : Str) : ∀ (l : List SatSym) (v : ℕ → ℕ),
    ExecLe kp_cntL (st2 W O (l.flatMap ic) o v)
      (.norm (st2 W O [] o (update (update v 7 (v 7 + l.count sep)) 8
        (v 8 + 3 * l.count sep)))) (6 * l.length + 2)
  | [], v => by
    refine (ex_disp_nil rfl).cast ?_ (by simp)
    congr 1; apply st2_congr; intro j _; simp
  | s :: l, v => by
    by_cases hs : s = sep
    · subst hs
      set v1 := update (update v 7 (v 7 + 1)) 8 (v 8 + 3)
      have hb : ExecLe (disp 4 kp_cg) (st2 W O ((sep :: l).flatMap ic) o v)
          (.norm (st2 W O (l.flatMap ic) o v1)) 6 := by
        refine ex_disp (k := 4) (s := sep) (Q' := l.flatMap ic) (by simp) ?_
        rw [upd2_4]
        have h1 := ex_push_reg (W := W) (O := O) (Q := l.flatMap ic) (show 5 ≤ 7 by norm_num) o v
        have h2 := ex_push_reg (W := W) (O := O) (Q := l.flatMap ic) (show 5 ≤ 8 by norm_num) o
          (update v 7 (v 7 + 1))
        have h3 := ex_push_reg (W := W) (O := O) (Q := l.flatMap ic) (show 5 ≤ 8 by norm_num) o
          (update (update v 7 (v 7 + 1)) 8 (update v 7 (v 7 + 1) 8 + 1))
        have h4 := ex_push_reg (W := W) (O := O) (Q := l.flatMap ic) (show 5 ≤ 8 by norm_num) o
          (update (update (update v 7 (v 7 + 1)) 8 (update v 7 (v 7 + 1) 8 + 1)) 8
            (update (update v 7 (v 7 + 1)) 8 (update v 7 (v 7 + 1) 8 + 1) 8 + 1))
        refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ le_rfl
        congr 1; apply st2_congr; intro j _; simp only [v1, update_apply]
        split_ifs <;> simp_all
      have ih := ex_kp_cntL W O o l v1
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      congr 1; apply st2_congr; intro j _; simp only [v1, update_apply, List.count_cons_self]
      split_ifs <;> simp_all <;> omega
    · have hg : kp_cg s = .skip := by cases s <;> simp_all [kp_cg]
      have hb := ex_disp (k := 4) (f := kp_cg) (s := s) (Q' := l.flatMap ic)
        (σ := st2 W O ((s :: l).flatMap ic) o v) (by simp)
        (by rw [upd2_4, hg]; exact ExecLe.skip _)
      have ih := ex_kp_cntL W O o l v
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp [hs]

theorem count_sep_rows : ∀ L : List (List SatSym), (∀ c ∈ L, sep ∉ c) →
    (L.flatMap (· ++ [sep])).count sep = L.length
  | [], _ => rfl
  | c :: L, h => by
    rw [List.flatMap_cons, List.count_append, count_sep_rows L (fun c' hc' => h c' (by simp [hc'])),
      List.count_append, List.count_eq_zero_of_not_mem (h c (by simp))]
    simp; omega

end Pnp.Karp.Kernel
