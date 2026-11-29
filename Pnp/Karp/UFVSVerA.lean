import Pnp.Karp.UFVS
import Pnp.Karp.FeedbackVSVer

/-!
# UNDIRECTED FEEDBACK VERTEX SET ∈ NP: the verifier, part A (semantics, columns)

The verifier is a variant of the directed FEEDBACK VERTEX SET verifier
(`Pnp/Karp/FeedbackVSVer.lean`).  The certificate `y` is a sequence of *blocks*, one per vertex:
`f :: true^ρ ++ false :: true^π ++ [false]` (`f`: the vertex is in `F`; `ρ`: its rank;
`π`: its parent, the only neighbour of smaller rank).  A vertex is *checked* iff its block
starts with `false`.  For every `pos` entry `(a, t)`, `a ≠ t`, between checked vertices:
if `π a = t` then `ρ t < ρ a`, otherwise `ρ a < ρ t` and `π t = a`.

Stack layout (`ufv_st`): as `fvv_st`, plus `11`: the parent counter `P = true^(π a) ++ [false]`
of the current row (dropped by every column, like the diagonal counter `D` on stack `10`).
Stack `5` is a temporary (for the rank comparison and the parent comparison with the row index
on stack `9`).
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS

/-! ## Semantics -/

/-- Skip one block. -/
def ufv_nx : Str → Str
  | [] => []
  | _ :: s => (fvv_units (fvv_units s).2).2

/-- The parent of the block on top. -/
def ufv_pa (Y : Str) : ℕ := (fvv_units (fvv_units Y.tail).2).1

/-- A violation at a column (`a`: the row rank, `i`: the row index). -/
def ufv_bad (a i : ℕ) (s : SatSym) (Y D P : Str) : Bool :=
  decide (s = pos ∧ D.head? ≠ some false ∧ Y.head? = some false ∧
    (if P.head? = some false then ¬ fvv_rk Y < a else (fvv_rk Y ≤ a ∨ ufv_pa Y ≠ i)))

/-- Check a row. -/
def ufv_rowOk (a i : ℕ) : List SatSym → Str → Str → Str → Bool
  | [], _, _, _ => true
  | s :: r, Y, D, P => !ufv_bad a i s Y D P && ufv_rowOk a i r (ufv_nx Y) D.tail P.tail

/-- What the row loop computes. -/
def ufv_go (y : Str) : List (List SatSym) → Str → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | r :: rows, R, c, i =>
    if R.head? = some false then
      ufv_rowOk (fvv_rk R) i r y (List.replicate i true ++ [false])
          (List.replicate (ufv_pa R) true ++ [false]) &&
        ufv_go y rows (ufv_nx R) c (i + 1)
    else decide (0 < c) && ufv_go y rows (ufv_nx R) (c - 1) (i + 1)

/-- The answer of the verifier on `(w, y)`. -/
def ufv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => ufv_go y rows y kr.length 0

theorem ufv_nx_length (Y : Str) : (ufv_nx Y).length ≤ Y.length := by
  rcases Y with _ | ⟨b, s⟩
  · simp [ufv_nx]
  · have h1 := fvv_units_length s
    have h2 := fvv_units_length (fvv_units s).2
    simp [ufv_nx]; omega

theorem ufv_pa_le (Y : Str) : ufv_pa Y ≤ Y.length := by
  rcases Y with _ | ⟨b, s⟩
  · simp [ufv_pa, fvv_units]
  · have h1 := fvv_units_length s
    have h2 := fvv_units_length (fvv_units s).2
    simp [ufv_pa]; omega

theorem ufv_nx_iter_length : ∀ (k : ℕ) (Y : Str), (ufv_nx^[k] Y).length ≤ Y.length
  | 0, _ => le_rfl
  | k + 1, Y => by
    rw [iterate_succ_apply]
    exact (ufv_nx_iter_length k _).trans (ufv_nx_length Y)

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
def ufv_st (R y Q K T Y I D C P : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 1 then y else if j = 3 then Q else if j = 4 then K else
  if j = 5 then T else if j = 6 then C else if j = 7 then Y else if j = 9 then I else
  if j = 10 then D else if j = 11 then P else []

local macro "ufv_stx " k:term : tactic =>
  `(tactic| (funext j; by_cases h : j = $k <;>
    [ (subst h; rfl); (rw [update_of_ne h]; simp only [ufv_st, h, if_false]) ]))

section St
variable {R y Q K T Y I D C P : Str}
@[simp] theorem ufv_st_0 : ufv_st R y Q K T Y I D C P 0 = R := rfl
@[simp] theorem ufv_st_1 : ufv_st R y Q K T Y I D C P 1 = y := rfl
@[simp] theorem ufv_st_2 : ufv_st R y Q K T Y I D C P 2 = [] := rfl
@[simp] theorem ufv_st_3 : ufv_st R y Q K T Y I D C P 3 = Q := rfl
@[simp] theorem ufv_st_4 : ufv_st R y Q K T Y I D C P 4 = K := rfl
@[simp] theorem ufv_st_5 : ufv_st R y Q K T Y I D C P 5 = T := rfl
@[simp] theorem ufv_st_6 : ufv_st R y Q K T Y I D C P 6 = C := rfl
@[simp] theorem ufv_st_7 : ufv_st R y Q K T Y I D C P 7 = Y := rfl
@[simp] theorem ufv_st_8 : ufv_st R y Q K T Y I D C P 8 = [] := rfl
@[simp] theorem ufv_st_9 : ufv_st R y Q K T Y I D C P 9 = I := rfl
@[simp] theorem ufv_st_10 : ufv_st R y Q K T Y I D C P 10 = D := rfl
@[simp] theorem ufv_st_11 : ufv_st R y Q K T Y I D C P 11 = P := rfl
@[simp] theorem ufv_u0 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 0 X = ufv_st X y Q K T Y I D C P := by ufv_stx 0
@[simp] theorem ufv_u1 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 1 X = ufv_st R X Q K T Y I D C P := by ufv_stx 1
@[simp] theorem ufv_u3 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 3 X = ufv_st R y X K T Y I D C P := by ufv_stx 3
@[simp] theorem ufv_u4 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 4 X = ufv_st R y Q X T Y I D C P := by ufv_stx 4
@[simp] theorem ufv_u5 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 5 X = ufv_st R y Q K X Y I D C P := by ufv_stx 5
@[simp] theorem ufv_u6 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 6 X = ufv_st R y Q K T Y I D X P := by ufv_stx 6
@[simp] theorem ufv_u7 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 7 X = ufv_st R y Q K T X I D C P := by ufv_stx 7
@[simp] theorem ufv_u8 :
    update (ufv_st R y Q K T Y I D C P) 8 [] = ufv_st R y Q K T Y I D C P := update_eq_self 8 _
@[simp] theorem ufv_u9 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 9 X = ufv_st R y Q K T Y X D C P := by ufv_stx 9
@[simp] theorem ufv_u10 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 10 X = ufv_st R y Q K T Y I X C P := by ufv_stx 10
@[simp] theorem ufv_u11 (X : Str) :
    update (ufv_st R y Q K T Y I D C P) 11 X = ufv_st R y Q K T Y I D C X := by ufv_stx 11
end St

/-! ## Skipping -/

theorem ufv_ex_su (R y Q K T I D C P : Str) : ∀ Y : Str,
    ExecLe fvv_su (ufv_st R y Q K T Y I D C P)
      (.norm (ufv_st R y Q K T (fvv_units Y).2 I D C P)) (2 * Y.length + 2)
  | [] => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp [fvv_units])
      (by simp)
  | false :: s => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := s) rfl
      (by rw [ufv_u7]; exact ExecLe.brk _))).cast (by simp [fvv_units]) (by simp)
  | true :: s => by
    have ih := ufv_ex_su R y Q K T I D C P s
    have hb : ExecLe (.pop 7 .brk .brk .skip) (ufv_st R y Q K T (true :: s) I D C P)
        (.norm (ufv_st R y Q K T s I D C P)) 2 :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by rw [ufv_u7]; exact ExecLe.skip _)
    exact (ExecLe.loop_norm hb ih).cast (by simp [fvv_units]) (by simp; omega)

/-- Skip two unary fields. -/
theorem ufv_ex_su2 (R y Q K T I D C P : Str) (Y : Str) :
    ExecLe (.seq fvv_su fvv_su) (ufv_st R y Q K T Y I D C P)
      (.norm (ufv_st R y Q K T (fvv_units (fvv_units Y).2).2 I D C P)) (4 * Y.length + 4) := by
  have h1 := ufv_ex_su R y Q K T I D C P Y
  have h2 := ufv_ex_su R y Q K T I D C P (fvv_units Y).2
  have := fvv_units_length Y
  exact (h1.seq_norm h2).cast rfl (by omega)

/-- Skip the column block. -/
def ufv_sb : Cmd := .pop 7 .skip (.seq fvv_su fvv_su) (.seq fvv_su fvv_su)

theorem ufv_ex_sb (R y Q K T I D C P Y : Str) :
    ExecLe ufv_sb (ufv_st R y Q K T Y I D C P) (.norm (ufv_st R y Q K T (ufv_nx Y) I D C P))
      (4 * Y.length + 5) := by
  rcases Y with _ | ⟨b, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [ufv_nx]) (by simp)
  · exact (ExecLe.pop_same (b := b) (s := s) rfl
      (by rw [ufv_u7]; exact ufv_ex_su2 R y Q K T I D C P s)).cast (by simp [ufv_nx])
      (by simp only [List.length_cons]; omega)

/-! ## Comparisons -/

theorem ufv_ex_cL (R y Q I D C P : Str) : ∀ (Y : Str) (a b : ℕ),
    ExecLe fvv_cL (ufv_st R y Q (List.replicate a true) (List.replicate b true) Y I D C P)
      (if a < (fvv_units Y).1 then
        .norm (ufv_st R y Q [] (List.replicate (a + b) true) (fvv_units Y).2 I D C P)
      else .halt false)
      (3 * Y.length + 5)
  | [], a, b => (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.halt false _))).cast
      (by simp [fvv_units]) (by omega)
  | false :: s, a, b => (ExecLe.loop_halt (ExecLe.pop_cons (b := false) (s := s) rfl
      (by rw [ufv_u7]; exact ExecLe.halt false _))).cast (by simp [fvv_units]) (by simp)
  | true :: s, 0, b => by
    have h1 := ufv_ex_su R y Q [] (List.replicate b true) I D C P s
    have hb : ExecLe fvv_cB (ufv_st R y Q [] (List.replicate b true) (true :: s) I D C P)
        (.brk (ufv_st R y Q [] (List.replicate b true) (fvv_units s).2 I D C P))
        (2 * s.length + 5) :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by
        rw [ufv_u7]
        exact (ExecLe.pop_nil rfl (h1.seq_norm (ExecLe.brk _))).cast rfl (by omega))
    exact (ExecLe.loop_brk hb).cast (by simp [fvv_units]) (by simp; omega)
  | true :: s, a + 1, b => by
    have ih := ufv_ex_cL R y Q I D C P s a (b + 1)
    have hb : ExecLe fvv_cB
        (ufv_st R y Q (List.replicate (a + 1) true) (List.replicate b true) (true :: s) I D C P)
        (.norm (ufv_st R y Q (List.replicate a true) (List.replicate (b + 1) true) s I D C P))
        3 := by
      refine ExecLe.pop_cons (b := true) (s := s) rfl ?_
      rw [ufv_u7]
      refine ExecLe.pop_cons (b := true) (s := List.replicate a true)
        (by simp [List.replicate_succ]) ?_
      rw [ufv_u4]
      exact (ExecLe.push 5 true _).cast (by simp [List.replicate_succ]) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [fvv_units]
    by_cases h : a < (fvv_units s).1
    · rw [if_pos h, if_pos (by omega), show a + (b + 1) = a + 1 + b by omega]
    · rw [if_neg h, if_neg (by omega)]

/-- The end of the column rank (in `ufv_dL`): the row rank must not be exhausted. -/
def ufv_dE : Cmd := .pop 4 (.halt false) (.seq (.push 4 true) .brk) (.seq (.push 4 true) .brk)

def ufv_dB : Cmd := .pop 7 ufv_dE ufv_dE (.pop 4 (.halt false) (.push 5 true) (.push 5 true))

/-- Check that the column rank is smaller than the row rank. -/
def ufv_dL : Cmd := .loop ufv_dB

theorem ufv_ex_dE (R y Q I D C P T Y : Str) (a : ℕ) :
    ExecLe ufv_dE (ufv_st R y Q (List.replicate a true) T Y I D C P)
      (if 0 < a then .brk (ufv_st R y Q (List.replicate a true) T Y I D C P) else .halt false)
      4 := by
  rcases a with _ | a
  · exact (ExecLe.pop_nil rfl (ExecLe.halt false _)).cast (by simp) (by omega)
  · rw [if_pos (by omega)]
    refine ExecLe.pop_cons (b := true) (s := List.replicate a true)
      (by simp [List.replicate_succ]) ?_
    rw [ufv_u4]
    have h := ExecLe.push 4 true (ufv_st R y Q (List.replicate a true) T Y I D C P)
    rw [ufv_st_4, ufv_u4, ← List.replicate_succ] at h
    exact (h.seq_norm (ExecLe.brk _)).cast rfl (by omega)

theorem ufv_ex_dL (R y Q I D C P : Str) : ∀ (Y : Str) (a b : ℕ),
    ExecLe ufv_dL (ufv_st R y Q (List.replicate a true) (List.replicate b true) Y I D C P)
      (if (fvv_units Y).1 < a then
        .norm (ufv_st R y Q (List.replicate (a - (fvv_units Y).1) true)
          (List.replicate (b + (fvv_units Y).1) true) (fvv_units Y).2 I D C P)
      else .halt false)
      (3 * Y.length + 5)
  | [], a, b => by
    have h := ufv_ex_dE R y Q I D C P (List.replicate b true) [] a
    have hb : ExecLe ufv_dB (ufv_st R y Q (List.replicate a true) (List.replicate b true) []
        I D C P) _ 5 := ExecLe.pop_nil rfl h
    by_cases ha : 0 < a
    · rw [if_pos ha] at hb
      exact (ExecLe.loop_brk hb).cast (by simp [fvv_units, ha]) (by omega)
    · rw [if_neg ha] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [fvv_units, ha]) (by omega)
  | false :: s, a, b => by
    have h := ufv_ex_dE R y Q I D C P (List.replicate b true) s a
    have hb : ExecLe ufv_dB (ufv_st R y Q (List.replicate a true) (List.replicate b true)
        (false :: s) I D C P) _ 5 :=
      ExecLe.pop_cons (b := false) (s := s) rfl (by rw [ufv_u7]; exact h)
    by_cases ha : 0 < a
    · rw [if_pos ha] at hb
      exact (ExecLe.loop_brk hb).cast (by simp [fvv_units, ha]) (by simp)
    · rw [if_neg ha] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [fvv_units, ha]) (by simp)
  | true :: s, 0, b => by
    have hb : ExecLe ufv_dB (ufv_st R y Q [] (List.replicate b true) (true :: s) I D C P)
        (.halt false) 3 :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by
        rw [ufv_u7]; exact ExecLe.pop_nil rfl (ExecLe.halt false _))
    exact (ExecLe.loop_halt hb).cast (by simp [fvv_units]) (by simp)
  | true :: s, a + 1, b => by
    have ih := ufv_ex_dL R y Q I D C P s a (b + 1)
    have hb : ExecLe ufv_dB
        (ufv_st R y Q (List.replicate (a + 1) true) (List.replicate b true) (true :: s) I D C P)
        (.norm (ufv_st R y Q (List.replicate a true) (List.replicate (b + 1) true) s I D C P))
        3 := by
      refine ExecLe.pop_cons (b := true) (s := s) rfl ?_
      rw [ufv_u7]
      refine ExecLe.pop_cons (b := true) (s := List.replicate a true)
        (by simp [List.replicate_succ]) ?_
      rw [ufv_u4]
      exact (ExecLe.push 5 true _).cast (by simp [List.replicate_succ]) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [fvv_units]
    by_cases h : (fvv_units s).1 < a
    · rw [if_pos h, if_pos (by omega), show b + 1 + (fvv_units s).1 = b + ((fvv_units s).1 + 1)
        by omega, show a - (fvv_units s).1 = a + 1 - ((fvv_units s).1 + 1) by omega]
    · rw [if_neg h, if_neg (by omega)]

/-- The end of the parent field (in `ufv_eL`): the row index must be exhausted too. -/
def ufv_eE : Cmd := .pop 9 .brk (.halt false) (.halt false)

def ufv_eB : Cmd := .pop 7 ufv_eE ufv_eE (.pop 9 (.halt false) (.push 5 true) (.push 5 true))

/-- Check that the parent field equals the row index. -/
def ufv_eL : Cmd := .loop ufv_eB

theorem ufv_ex_eE (R y Q K D C P T Y : Str) (a : ℕ) :
    ExecLe ufv_eE (ufv_st R y Q K T Y (List.replicate a true) D C P)
      (if a = 0 then .brk (ufv_st R y Q K T Y [] D C P) else .halt false) 2 := by
  rcases a with _ | a
  · exact (ExecLe.pop_nil rfl (ExecLe.brk _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := true) (s := List.replicate a true)
      (by simp [List.replicate_succ]) (ExecLe.halt false _)).cast (by simp) le_rfl

theorem ufv_ex_eL (R y Q K D C P : Str) : ∀ (Y : Str) (a b : ℕ),
    ExecLe ufv_eL (ufv_st R y Q K (List.replicate b true) Y (List.replicate a true) D C P)
      (if (fvv_units Y).1 = a then
        .norm (ufv_st R y Q K (List.replicate (a + b) true) (fvv_units Y).2 [] D C P)
      else .halt false)
      (3 * Y.length + 3)
  | [], a, b => by
    have h := ufv_ex_eE R y Q K D C P (List.replicate b true) [] a
    have hb : ExecLe ufv_eB (ufv_st R y Q K (List.replicate b true) [] (List.replicate a true)
        D C P) _ 3 := ExecLe.pop_nil rfl h
    by_cases ha : a = 0
    · rw [if_pos ha] at hb
      exact (ExecLe.loop_brk hb).cast (by simp [fvv_units, ha]) (by omega)
    · rw [if_neg ha] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [fvv_units, Ne.symm ha]) (by omega)
  | false :: s, a, b => by
    have h := ufv_ex_eE R y Q K D C P (List.replicate b true) s a
    have hb : ExecLe ufv_eB (ufv_st R y Q K (List.replicate b true) (false :: s)
        (List.replicate a true) D C P) _ 3 :=
      ExecLe.pop_cons (b := false) (s := s) rfl (by rw [ufv_u7]; exact h)
    by_cases ha : a = 0
    · rw [if_pos ha] at hb
      exact (ExecLe.loop_brk hb).cast (by simp [fvv_units, ha]) (by simp)
    · rw [if_neg ha] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [fvv_units, Ne.symm ha]) (by simp)
  | true :: s, 0, b => by
    have hb : ExecLe ufv_eB (ufv_st R y Q K (List.replicate b true) (true :: s) [] D C P)
        (.halt false) 3 :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by
        rw [ufv_u7]; exact ExecLe.pop_nil rfl (ExecLe.halt false _))
    exact (ExecLe.loop_halt hb).cast (by simp [fvv_units]) (by simp)
  | true :: s, a + 1, b => by
    have ih := ufv_ex_eL R y Q K D C P s a (b + 1)
    have hb : ExecLe ufv_eB
        (ufv_st R y Q K (List.replicate b true) (true :: s) (List.replicate (a + 1) true) D C P)
        (.norm (ufv_st R y Q K (List.replicate (b + 1) true) s (List.replicate a true) D C P))
        3 := by
      refine ExecLe.pop_cons (b := true) (s := s) rfl ?_
      rw [ufv_u7]
      refine ExecLe.pop_cons (b := true) (s := List.replicate a true)
        (by simp [List.replicate_succ]) ?_
      rw [ufv_u9]
      exact (ExecLe.push 5 true _).cast (by simp [List.replicate_succ]) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [fvv_units]
    by_cases h : (fvv_units s).1 = a
    · rw [if_pos h, if_pos (by omega), show a + (b + 1) = a + 1 + b by omega]
    · rw [if_neg h, if_neg (by omega)]

end Pnp.Karp.UFVS
