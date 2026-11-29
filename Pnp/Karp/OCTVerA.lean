import Pnp.Karp.OCT
import Pnp.Karp.FeedbackVSVer

/-!
# ODD CYCLE TRANSVERSAL ∈ NP: the verifier, part A (semantics, columns, rows)

A variant of the directed FEEDBACK VERTEX SET verifier (`Pnp/Karp/FeedbackVSVer.lean`), with the
same certificate format: one block `f :: true^ρ ++ [false]` per vertex (`f`: the vertex is in
`F`; `ρ`: its color, `0` or not).  A vertex is *checked* iff its block starts with `false`; every
unchecked vertex `v < n` consumes one unit of the budget `|kr|`, and for every `pos` entry
`(i, j)` with `i ≠ j` and both `i`, `j` checked exactly one of the values `ρ` of `i` and `j` must be `0`.
Only the column check changes (`ocv_chk`, loop-free); the
stack layout `fvv_st` and all other pieces are those of the FEEDBACK VERTEX SET verifier.
-/

namespace Pnp.Karp.OCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS

/-! ## Semantics -/

/-- A violation at a column: `pos`, not diagonal, the column checked, both or neither value
`0`. -/
def ocv_bad (a : ℕ) (s : SatSym) (Y D : Str) : Bool :=
  decide (s = pos ∧ D.head? ≠ some false ∧ Y.head? = some false ∧ (a = 0 ↔ fvv_rk Y = 0))

/-- Check a row of value `a` (`Y`: the column blocks, `D`: the diagonal counter). -/
def ocv_rowOk (a : ℕ) : List SatSym → Str → Str → Bool
  | [], _, _ => true
  | s :: r, Y, D => !ocv_bad a s Y D && ocv_rowOk a r (fvv_nx Y) D.tail

/-- What the row loop computes (`R`: the block of row `i`, `c`: the remaining budget). -/
def ocv_go (y : Str) : List (List SatSym) → Str → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | r :: rows, R, c, i =>
    if R.head? = some false then
      ocv_rowOk (fvv_rk R) r y (List.replicate i true ++ [false]) &&
        ocv_go y rows (fvv_nx R) c (i + 1)
    else decide (0 < c) && ocv_go y rows (fvv_nx R) (c - 1) (i + 1)

/-- The answer of the verifier on `(w, y)`. -/
def ocv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => ocv_go y rows y kr.length 0

/-! ## Comparing values -/

/-- The column has value `0`: the row value must be nonzero (it is restored). -/
def ocv_cE : Cmd := .pop 4 (.halt false) (.push 4 true) (.push 4 true)

/-- The column has a nonzero value: the row value must be `0`; skip the column units. -/
def ocv_cG : Cmd := .pop 4 fvv_su (.halt false) (.halt false)

/-- Check a column (the block on stack `7`) against the row value: exactly one is `0`. -/
def ocv_chk : Cmd := .pop 7 .skip (.pop 7 ocv_cE ocv_cE ocv_cG) fvv_su

theorem ocv_ex_cE (R y Q I D C Y : Str) (a : ℕ) :
    ExecLe ocv_cE (fvv_st R y Q (List.replicate a true) [] Y I D C)
      (if a = 0 then .halt false else .norm (fvv_st R y Q (List.replicate a true) [] Y I D C))
      2 := by
  rcases a with _ | a
  · exact (ExecLe.pop_nil rfl (ExecLe.halt false _)).cast (by simp) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := List.replicate a true)
      (by simp [List.replicate_succ]) ?_
    rw [fvv_u4]
    have h := ExecLe.push 4 true (fvv_st R y Q (List.replicate a true) [] Y I D C)
    rw [fvv_st_4, fvv_u4] at h
    exact h.cast (by simp [List.replicate_succ]) le_rfl

theorem ocv_ex_chk (R y Q I D C Y : Str) (a : ℕ) :
    ExecLe ocv_chk (fvv_st R y Q (List.replicate a true) [] Y I D C)
      (if Y.head? = some false ∧ (a = 0 ↔ fvv_rk Y = 0) then .halt false
        else .norm (fvv_st R y Q (List.replicate a true) [] (fvv_nx Y) I D C))
      (3 * Y.length + 2 * a + 12) := by
  rcases Y with _ | ⟨_ | _, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [fvv_nx]) (by omega)
  · refine ExecLe.pop_cons (b := false) (s := s) rfl ?_
    rw [fvv_u7]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases s with _ | ⟨_ | _, s⟩
    · exact (ExecLe.pop_nil rfl (ocv_ex_cE R y Q I D C [] a)).cast
        (by by_cases ha : a = 0 <;> simp [ha, fvv_rk, fvv_nx, fvv_units]) (by omega)
    · refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
        rw [fvv_u7]; exact ocv_ex_cE R y Q I D C s a)).cast ?_ (by simp)
      by_cases ha : a = 0 <;> simp [ha, fvv_rk, fvv_nx, fvv_units]
    · refine ExecLe.pop_cons (b := true) (s := s) rfl ?_
      rw [fvv_u7]
      simp only [↓reduceIte]
      rcases a with _ | a
      · exact (ExecLe.pop_nil rfl (fvv_ex_su R y Q [] [] I D C s)).cast
          (by simp [fvv_rk, fvv_nx, fvv_units]) (by simp; omega)
      · exact (ExecLe.pop_cons (b := true) (s := List.replicate a true)
          (by simp [List.replicate_succ]) (ExecLe.halt false _)).cast
          (by simp [fvv_rk, fvv_units]) (by omega)
  · refine (ExecLe.pop_cons (b := true) (s := s) rfl (by
      rw [fvv_u7]; exact fvv_ex_su R y Q _ [] I D C s)).cast ?_ ?_
    · simp [fvv_nx]
    · simp; omega


/-! ## One column -/

def ocv_colP : Cmd := .pop 10 ocv_chk fvv_sb ocv_chk

theorem ocv_ex_col (R y Q I C Y D : Str) (a : ℕ) {s : SatSym} (hs : s ≠ sep) :
    ExecLe (hsv_sel s .brk fvv_colS ocv_colP fvv_colS)
      (fvv_st R y Q (List.replicate a true) [] Y I D C)
      (if ocv_bad a s Y D then .halt false
        else .norm (fvv_st R y Q (List.replicate a true) [] (fvv_nx Y) I D.tail C))
      (3 * Y.length + 2 * a + 14) := by
  have hS : ExecLe fvv_colS (fvv_st R y Q (List.replicate a true) [] Y I D C)
      (.norm (fvv_st R y Q (List.replicate a true) [] (fvv_nx Y) I D.tail C))
      (3 * Y.length + 2 * a + 14) := by
    have h1 : ExecLe (.pop 10 .skip .skip .skip) (fvv_st R y Q (List.replicate a true) [] Y I D C)
        (.norm (fvv_st R y Q (List.replicate a true) [] Y I D.tail C)) 2 :=
      fvv_pop3 (by rw [fvv_st_10, fvv_u10]; exact ExecLe.skip _)
    exact (h1.seq_norm (fvv_ex_sb _ _ _ _ _ _ _ _ _)).cast rfl (by omega)
  cases s with
  | sep => exact absurd rfl hs
  | zero => exact hS.cast (by simp [ocv_bad]) le_rfl
  | neg => exact hS.cast (by simp [ocv_bad]) le_rfl
  | pos =>
    show ExecLe ocv_colP _ _ _
    rcases D with _ | ⟨_ | _, d⟩
    · exact (ExecLe.pop_nil rfl (ocv_ex_chk R y Q I [] C Y a)).cast
        (by simp [ocv_bad]) (by omega)
    · exact (ExecLe.pop_cons (b := false) (s := d) rfl (by
        rw [fvv_u10]; exact fvv_ex_sb _ _ _ _ _ _ _ _ _)).cast (by simp [ocv_bad]) (by omega)
    · exact (ExecLe.pop_cons (b := true) (s := d) rfl (by
        rw [fvv_u10]; exact ocv_ex_chk R y Q I d C Y a)).cast (by simp [ocv_bad]) (by omega)

/-! ## The row loops -/

def ocv_kB : Cmd :=
  .pop 3 (.halt true) (.pop 3 (.halt true) .brk fvv_colS) (.pop 3 (.halt true) ocv_colP fvv_colS)

def ocv_kL : Cmd := .loop ocv_kB

theorem ocv_ex_kL (R y Q' I C : Str) (a N : ℕ) (ha : a ≤ N) : ∀ (r : List SatSym) (Y D : Str),
    sep ∉ r → Y.length ≤ N →
    ExecLe ocv_kL
      (fvv_st R y (r.flatMap ic ++ false :: false :: Q') (List.replicate a true) [] Y I D C)
      (if ocv_rowOk a r Y D then
        .norm (fvv_st R y Q' (List.replicate a true) [] (fvv_nx^[r.length] Y) I
          (D.drop r.length) C)
      else .halt false)
      (r.length * (5 * N + 16) + 3)
  | [], Y, D, _, _ => by
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) (cS := .brk) (cZ := fvv_colS)
      (cP := ocv_colP) (cN := fvv_colS) (Q := Q') sep
      (σ := fvv_st R y (false :: false :: Q') (List.replicate a true) [] Y I D C) rfl
      (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp [ocv_rowOk]) (by simp)
  | s :: r, Y, D, hr, hY => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hc := ocv_ex_col R y (r.flatMap ic ++ false :: false :: Q') I C Y D a hs
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) s
      (Q := r.flatMap ic ++ false :: false :: Q')
      (σ := fvv_st R y ((s :: r).flatMap ic ++ false :: false :: Q') (List.replicate a true) []
        Y I D C) (by simp) (by rw [fvv_u3]; exact hc)
    simp only [List.flatMap_cons, List.append_assoc] at hb ⊢
    by_cases hbad : ocv_bad a s Y D = true
    · rw [if_pos hbad] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [ocv_rowOk, hbad]) (by simp; nlinarith)
    · rw [if_neg hbad] at hb
      have ih := ocv_ex_kL R y Q' I C a N ha r (fvv_nx Y) D.tail
        (fun e => hr (List.mem_cons_of_mem _ e)) ((fvv_nx_length Y).trans hY)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; nlinarith)
      simp only [ocv_rowOk, hbad, Bool.not_false, Bool.true_and, List.length_cons,
        iterate_succ_apply]
      cases D <;> simp

end Pnp.Karp.OCT
