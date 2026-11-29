import Pnp.Karp.MinKey
import Pnp.Karp.UFVSVerC

/-!
# MINIMUM CARDINALITY KEY ∈ NP: the verifier, part A (semantics, columns, row scans)

The certificate `y` is a sequence of blocks in the format of `Pnp/Karp/UFVSVerA.lean`
(`f :: true^p ++ false :: true^q ++ [false]`); blocks `2t` (`mkv_nx2^[t] y`) belong to the
attributes, blocks `2j + 1` to the dependency rows.

* attribute block `(f, π, ρ)`: `f = true`: not claimed; `f = false`: claimed derivable, with
  `π = 0`: a key attribute, `π = j + 1`: derived by the row `j`; `ρ`: its rank;
* row block `(f, ρ, _)`: `f = false`: the row is *used*, with rank `ρ`.

Scanning the row `j` (row index `i = j + 1` on stack `9`, unary), the column `t` (attribute
block `Y` on stack `7`) is bad (`mkv_bad`) if

* `pos` (used rows only): `Y` is not claimed, or `π = i`, or its rank is not smaller than the
  row rank;
* `neg`: `Y` is claimed, `π = i` and the row rank is not smaller than its rank;
* `zero` (and every column after the end of the row, `mkv_tL`; every column of an unused row):
  `Y` is claimed with `π = i`.

`mkv_q c₁ c₂` compares the first field of `Y` with the row index (`mkv_qL`, the answer is a
flag pushed onto stack `11`) and then runs `c₁` (equal) or `c₂`.
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS Pnp.Karp.UFVS

/-! ## Semantics -/

/-- Skip two blocks. -/
def mkv_nx2 (Y : Str) : Str := ufv_nx (ufv_nx Y)

theorem mkv_nx2_length (Y : Str) : (mkv_nx2 Y).length ≤ Y.length :=
  (ufv_nx_length _).trans (ufv_nx_length _)

theorem mkv_nx2_lt : ∀ {Y : Str}, Y ≠ [] → (mkv_nx2 Y).length < Y.length
  | [], h => absurd rfl h
  | b :: s, _ => by
    have h1 := ufv_nx_length (ufv_nx (b :: s))
    have h2 := fvv_units_length s
    have h3 := fvv_units_length (fvv_units s).2
    simp only [mkv_nx2, ufv_nx, List.length_cons] at h1 ⊢
    omega

theorem mkv_nx2_nil : mkv_nx2 [] = [] := rfl

theorem mkv_nx2_iter_nil : ∀ (k : ℕ) (Y : Str), Y.length ≤ k → mkv_nx2^[k] Y = []
  | 0, Y, h => by simp only [iterate_zero, id]; exact List.eq_nil_of_length_eq_zero (by omega)
  | k + 1, Y, h => by
    rw [iterate_succ_apply]
    apply mkv_nx2_iter_nil k
    by_cases hY : Y = []
    · subst hY; simp [mkv_nx2_nil]
    · have := mkv_nx2_lt hY; omega

theorem mkv_nx2_iter_length : ∀ (k : ℕ) (Y : Str), (mkv_nx2^[k] Y).length ≤ Y.length
  | 0, _ => le_rfl
  | k + 1, Y => by
    rw [iterate_succ_apply]
    exact (mkv_nx2_iter_length k _).trans (mkv_nx2_length Y)

/-- A property of all the blocks `mkv_nx2^[k] Y`. -/
def mkv_all (p : Str → Prop) [DecidablePred p] (Y : Str) : Bool :=
  decide (∀ k < Y.length, p (mkv_nx2^[k] Y))

theorem mkv_all_iff (p : Str → Prop) [DecidablePred p] (hp : p []) (Y : Str) :
    mkv_all p Y = true ↔ ∀ k, p (mkv_nx2^[k] Y) := by
  unfold mkv_all
  rw [decide_eq_true_iff]
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  by_cases hk : k < Y.length
  · exact h k hk
  · rw [mkv_nx2_iter_nil k Y (by omega)]; exact hp

theorem mkv_all_step (p : Str → Prop) [DecidablePred p] (hp : p []) (Y : Str) :
    mkv_all p Y = (decide (p Y) && mkv_all p (mkv_nx2 Y)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, mkv_all_iff p hp, mkv_all_iff p hp, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨h 0, fun k => by rw [← iterate_succ_apply]; exact h (k + 1)⟩
  · rintro ⟨h0, h1⟩ k
    rcases k with _ | k
    · exact h0
    · rw [iterate_succ_apply]; exact h1 k

/-- A violation of a zero column: claimed by the row `i`. -/
def mkv_zb (i : ℕ) (Y : Str) : Bool := decide (Y.head? = some false ∧ fvv_rk Y = i)

/-- No block from `Y` on is claimed by the row `i`. -/
def mkv_tl (i : ℕ) (Y : Str) : Bool := mkv_all (fun Z => mkv_zb i Z = false) Y

theorem mkv_tl_iff (i : ℕ) (Y : Str) :
    mkv_tl i Y = true ↔ ∀ k, mkv_zb i (mkv_nx2^[k] Y) = false :=
  mkv_all_iff _ (by simp [mkv_zb]) Y

theorem mkv_tl_step (i : ℕ) (Y : Str) :
    mkv_tl i Y = (!mkv_zb i Y && mkv_tl i (mkv_nx2 Y)) := by
  unfold mkv_tl
  rw [mkv_all_step _ (by simp [mkv_zb])]
  cases mkv_zb i Y <;> simp

/-- A violation at a column (`a`: the row rank, `i`: the row index). -/
def mkv_bad (a i : ℕ) (s : SatSym) (Y : Str) : Bool :=
  match s with
  | pos => decide (¬ (Y.head? = some false ∧ fvv_rk Y ≠ i ∧ ufv_pa Y < a))
  | neg => decide (Y.head? = some false ∧ fvv_rk Y = i ∧ ¬ a < ufv_pa Y)
  | _ => mkv_zb i Y

/-- The columns of a used row. -/
def mkv_rowC (a i : ℕ) : List SatSym → Str → Bool
  | [], _ => true
  | s :: r, Y => !mkv_bad a i s Y && mkv_rowC a i r (mkv_nx2 Y)

/-- A used row: its columns, then no later block claimed by it. -/
def mkv_rowOk (a i : ℕ) (r : List SatSym) (Y : Str) : Bool :=
  mkv_rowC a i r Y && mkv_tl i (mkv_nx2^[r.length] Y)

/-! ## The comparison of the first field with the row index -/

def mkv_qX : Cmd := .pop 9 (.seq (move 5 9) (.seq (.push 11 true) .brk)) .skip
  (.seq (.push 9 true) (.seq (move 5 9) (.seq (.push 11 false) .brk)))

def mkv_qB : Cmd := .pop 7 mkv_qX mkv_qX
  (.pop 9 (.seq fvv_su (.seq (move 5 9) (.seq (.push 11 false) .brk))) (.push 5 true)
    (.push 5 true))

def mkv_qL : Cmd := .loop mkv_qB

theorem mkv_ex_mv59 (R y Q K Y D C P : Str) (j b : ℕ) :
    ExecLe (move 5 9) (ufv_st R y Q K (List.replicate b true) Y (List.replicate j true) D C P)
      (.norm (ufv_st R y Q K [] Y (List.replicate (j + b) true) D C P)) (2 * b + 2) := by
  have hM := exec_move (a := 5) (b := 9) (by decide) (List.replicate b true)
    (ufv_st R y Q K (List.replicate b true) Y (List.replicate j true) D C P) rfl
  rw [ufv_u5, ufv_u9, ufv_st_9, List.reverse_replicate, List.replicate_append_replicate,
    Nat.add_comm b j] at hM
  exact (ExecLe.of hM).cast rfl (by simp)

theorem mkv_ex_qX (R y Q K Y D C P : Str) (j b : ℕ) :
    ExecLe mkv_qX (ufv_st R y Q K (List.replicate b true) Y (List.replicate j true) D C P)
      (.brk (ufv_st R y Q K [] Y (List.replicate (j + b) true) D C (decide (0 = j) :: P)))
      (2 * b + 8) := by
  rcases j with _ | j
  · have hM := mkv_ex_mv59 R y Q K Y D C P 0 b
    have hP := ExecLe.push 11 true (ufv_st R y Q K [] Y (List.replicate (0 + b) true) D C P)
    rw [ufv_st_11, ufv_u11] at hP
    exact (ExecLe.pop_nil rfl (hM.seq_norm (hP.seq_norm (ExecLe.brk _)))).cast
      (by simp) (by omega)
  · have hP9 := ExecLe.push 9 true (ufv_st R y Q K (List.replicate b true) Y
      (List.replicate j true) D C P)
    rw [ufv_st_9, ufv_u9, ← List.replicate_succ] at hP9
    have hM := mkv_ex_mv59 R y Q K Y D C P (j + 1) b
    have hP := ExecLe.push 11 false
      (ufv_st R y Q K [] Y (List.replicate (j + 1 + b) true) D C P)
    rw [ufv_st_11, ufv_u11] at hP
    refine (ExecLe.pop_cons (b := true) (s := List.replicate j true)
      (by simp [List.replicate_succ]) (by
        rw [ufv_u9]
        exact hP9.seq_norm (hM.seq_norm (hP.seq_norm (ExecLe.brk _))))).cast
      (by simp) (by omega)

theorem mkv_ex_qL (R y Q K D C P : Str) : ∀ (Y : Str) (j b : ℕ),
    ExecLe mkv_qL (ufv_st R y Q K (List.replicate b true) Y (List.replicate j true) D C P)
      (.norm (ufv_st R y Q K [] (fvv_units Y).2 (List.replicate (j + b) true) D C
        (decide ((fvv_units Y).1 = j) :: P)))
      (3 * Y.length + 2 * (j + b) + 10)
  | [], j, b => (ExecLe.loop_brk (ExecLe.pop_nil rfl (mkv_ex_qX R y Q K [] D C P j b))).cast
      (by simp [fvv_units, eq_comm]) (by omega)
  | false :: s, j, b => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := s) rfl (by
      rw [ufv_u7]; exact mkv_ex_qX R y Q K s D C P j b))).cast
      (by simp [fvv_units, eq_comm]) (by simp <;> omega)
  | true :: s, 0, b => by
    have h1 := ufv_ex_su R y Q K (List.replicate b true) [] D C P s
    have hM := mkv_ex_mv59 R y Q K (fvv_units s).2 D C P 0 b
    have hP := ExecLe.push 11 false
      (ufv_st R y Q K [] (fvv_units s).2 (List.replicate (0 + b) true) D C P)
    rw [ufv_st_11, ufv_u11] at hP
    have hs := fvv_units_length s
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := true) (s := s) rfl (by
      rw [ufv_u7]
      exact ExecLe.pop_nil rfl (h1.seq_norm (hM.seq_norm (hP.seq_norm (ExecLe.brk _))))))).cast
      (by simp [fvv_units]) (by simp <;> omega)
  | true :: s, j + 1, b => by
    have ih := mkv_ex_qL R y Q K D C P s j (b + 1)
    have hb : ExecLe mkv_qB
        (ufv_st R y Q K (List.replicate b true) (true :: s) (List.replicate (j + 1) true) D C P)
        (.norm (ufv_st R y Q K (List.replicate (b + 1) true) s (List.replicate j true) D C P))
        3 := by
      refine ExecLe.pop_cons (b := true) (s := s) rfl ?_
      rw [ufv_u7]
      refine ExecLe.pop_cons (b := true) (s := List.replicate j true)
        (by simp [List.replicate_succ]) ?_
      rw [ufv_u9]
      exact (ExecLe.push 5 true _).cast (by simp [List.replicate_succ]) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp <;> omega)
    simp only [fvv_units, Nat.add_right_cancel_iff, show j + (b + 1) = j + 1 + b by omega]

/-- Compare the first field with the row index: `c₁` if equal, else `c₂`. -/
def mkv_q (c₁ c₂ : Cmd) : Cmd := .seq mkv_qL (.pop 11 c₂ c₂ c₁)

theorem mkv_ex_q {c₁ c₂ : Cmd} (R y Q K D C P Y : Str) (j : ℕ) {r₁ r₂ : Res} {T₁ T₂ : ℕ}
    (h₁ : ExecLe c₁ (ufv_st R y Q K [] (fvv_units Y).2 (List.replicate j true) D C P) r₁ T₁)
    (h₂ : ExecLe c₂ (ufv_st R y Q K [] (fvv_units Y).2 (List.replicate j true) D C P) r₂ T₂) :
    ExecLe (mkv_q c₁ c₂) (ufv_st R y Q K [] Y (List.replicate j true) D C P)
      (if (fvv_units Y).1 = j then r₁ else r₂) (3 * Y.length + 2 * j + 11 + T₁ + T₂) := by
  have hq := mkv_ex_qL R y Q K D C P Y j 0
  rw [List.replicate_zero, Nat.add_zero] at hq
  by_cases he : (fvv_units Y).1 = j
  · rw [if_pos he]
    simp only [he, decide_true] at hq
    exact (hq.seq_norm (ExecLe.pop_cons (b := true) (s := P) rfl (by
      rw [ufv_u11]; exact h₁))).cast rfl (by omega)
  · rw [if_neg he]
    simp only [he, decide_false] at hq
    exact (hq.seq_norm (ExecLe.pop_cons (b := false) (s := P) rfl (by
      rw [ufv_u11]; exact h₂))).cast rfl (by omega)

/-! ## Rank comparisons with restore -/

theorem mkv_ex_dLr (R y Q I D C P Y : Str) (a : ℕ) :
    ExecLe (.seq ufv_dL (move 5 4)) (ufv_st R y Q (List.replicate a true) [] Y I D C P)
      (if (fvv_units Y).1 < a then
        .norm (ufv_st R y Q (List.replicate a true) [] (fvv_units Y).2 I D C P)
      else .halt false)
      (5 * Y.length + 7) := by
  have h1 := ufv_ex_dL R y Q I D C P Y a 0
  rw [List.replicate_zero, Nat.zero_add] at h1
  have hs := fvv_units_length Y
  by_cases ha : (fvv_units Y).1 < a
  · rw [if_pos ha] at h1
    rw [if_pos ha]
    have hM := exec_move (a := 5) (b := 4) (by decide) (List.replicate (fvv_units Y).1 true)
      (ufv_st R y Q (List.replicate (a - (fvv_units Y).1) true)
        (List.replicate (fvv_units Y).1 true) (fvv_units Y).2 I D C P) rfl
    rw [ufv_u5, ufv_u4, ufv_st_4, List.reverse_replicate, List.replicate_append_replicate,
      show (fvv_units Y).1 + (a - (fvv_units Y).1) = a by omega] at hM
    exact (h1.seq_norm (ExecLe.of hM)).cast rfl (by simp <;> omega)
  · rw [if_neg ha] at h1
    rw [if_neg ha]
    exact (ExecLe.seq_halt h1).mono (by omega)

theorem mkv_ex_cLr (R y Q I D C P Y : Str) (a : ℕ) :
    ExecLe (.seq fvv_cL (move 5 4)) (ufv_st R y Q (List.replicate a true) [] Y I D C P)
      (if a < (fvv_units Y).1 then
        .norm (ufv_st R y Q (List.replicate a true) [] (fvv_units Y).2 I D C P)
      else .halt false)
      (3 * Y.length + 2 * a + 7) := by
  have h1 := ufv_ex_cL R y Q I D C P Y a 0
  rw [List.replicate_zero, Nat.add_zero] at h1
  by_cases ha : a < (fvv_units Y).1
  · rw [if_pos ha] at h1
    rw [if_pos ha]
    have hM := exec_move (a := 5) (b := 4) (by decide) (List.replicate a true)
      (ufv_st R y Q [] (List.replicate a true) (fvv_units Y).2 I D C P) rfl
    rw [ufv_u5, ufv_u4, ufv_st_4, List.reverse_replicate, List.append_nil] at hM
    exact (h1.seq_norm (ExecLe.of hM)).cast rfl (by simp <;> omega)
  · rw [if_neg ha] at h1
    rw [if_neg ha]
    exact (ExecLe.seq_halt h1).mono (by omega)

/-! ## Columns -/

/-- A claimed block whose first field is not the row index (else halt). -/
def mkv_cA : Cmd := .seq (mkv_q (.halt false) fvv_su) ufv_sb

/-- An unclaimed block. -/
def mkv_cB : Cmd := .seq (.seq fvv_su fvv_su) ufv_sb

def mkv_cZ : Cmd := .pop 7 .skip mkv_cA mkv_cB

def mkv_cP : Cmd := .pop 7 (.halt false)
  (.seq (mkv_q (.halt false) (.seq ufv_dL (move 5 4))) ufv_sb) (.halt false)

def mkv_cN : Cmd := .pop 7 .skip
  (.seq (mkv_q (.seq fvv_cL (move 5 4)) fvv_su) ufv_sb) mkv_cB

theorem mkv_ex_cA (R y Q K D C P : Str) (i : ℕ) (s : Str) :
    ExecLe mkv_cA (ufv_st R y Q K [] s (List.replicate i true) D C P)
      (if (fvv_units s).1 = i then .halt false
        else .norm (ufv_st R y Q K [] (mkv_nx2 (false :: s)) (List.replicate i true) D C P))
      (12 * s.length + 2 * i + 20) := by
  have hs1 := fvv_units_length s
  have hs2 := fvv_units_length (fvv_units s).2
  have hq := mkv_ex_q (c₁ := .halt false) (c₂ := fvv_su) R y Q K D C P s i
    (ExecLe.halt false _) (ufv_ex_su R y Q K [] _ D C P (fvv_units s).2)
  by_cases he : (fvv_units s).1 = i
  · rw [if_pos he] at hq ⊢
    exact (ExecLe.seq_halt hq).mono (by omega)
  · rw [if_neg he] at hq ⊢
    have hb := ufv_ex_sb R y Q K [] (List.replicate i true) D C P (fvv_units (fvv_units s).2).2
    exact (hq.seq_norm hb).cast (by simp [mkv_nx2, ufv_nx]) (by omega)

theorem mkv_ex_cB (R y Q K I D C P : Str) (b : Bool) (s : Str) :
    ExecLe mkv_cB (ufv_st R y Q K [] s I D C P)
      (.norm (ufv_st R y Q K [] (mkv_nx2 (b :: s)) I D C P)) (8 * s.length + 9) := by
  have hs1 := fvv_units_length s
  have hs2 := fvv_units_length (fvv_units s).2
  have h1 := ufv_ex_su2 R y Q K [] I D C P s
  have hb := ufv_ex_sb R y Q K [] I D C P (fvv_units (fvv_units s).2).2
  exact (h1.seq_norm hb).cast (by simp [mkv_nx2, ufv_nx]) (by omega)

theorem mkv_ex_cZ (R y Q K D C P : Str) (i : ℕ) (Y : Str) :
    ExecLe mkv_cZ (ufv_st R y Q K [] Y (List.replicate i true) D C P)
      (if mkv_zb i Y then .halt false
        else .norm (ufv_st R y Q K [] (mkv_nx2 Y) (List.replicate i true) D C P))
      (12 * Y.length + 2 * i + 22) := by
  rcases Y with _ | ⟨_ | _, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [mkv_zb, mkv_nx2, ufv_nx])
      (by omega)
  · refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
      rw [ufv_u7]; exact mkv_ex_cA R y Q K D C P i s)).cast ?_ (by simp <;> omega)
    simp [mkv_zb, fvv_rk]
  · refine (ExecLe.pop_cons (b := true) (s := s) rfl (by
      rw [ufv_u7]; exact mkv_ex_cB R y Q K _ D C P true s)).cast ?_ (by simp <;> omega)
    simp [mkv_zb]

theorem mkv_ex_cP (R y Q D C P : Str) (a i : ℕ) (Y : Str) :
    ExecLe mkv_cP (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (if mkv_bad a i pos Y then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (mkv_nx2 Y) (List.replicate i true)
          D C P))
      (12 * Y.length + 2 * a + 2 * i + 40) := by
  rcases Y with _ | ⟨_ | _, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.halt false _)).cast (by simp [mkv_bad]) (by omega)
  · have hs1 := fvv_units_length s
    have hs2 := fvv_units_length (fvv_units s).2
    have hq := mkv_ex_q (c₁ := .halt false) (c₂ := .seq ufv_dL (move 5 4)) R y Q
      (List.replicate a true) D C P s i (ExecLe.halt false _)
      (mkv_ex_dLr R y Q (List.replicate i true) D C P (fvv_units s).2 a)
    have hb := ufv_ex_sb R y Q (List.replicate a true) [] (List.replicate i true) D C P
      (fvv_units (fvv_units s).2).2
    refine (ExecLe.pop_cons (b := false) (s := s) rfl (by rw [ufv_u7]; exact
      (show ExecLe (.seq (mkv_q (.halt false) (.seq ufv_dL (move 5 4))) ufv_sb) _
        (if (fvv_units s).1 = i ∨ ¬ (fvv_units (fvv_units s).2).1 < a then .halt false
          else .norm (ufv_st R y Q (List.replicate a true) [] (mkv_nx2 (false :: s))
            (List.replicate i true) D C P)) (12 * s.length + 2 * a + 2 * i + 38) from by
        by_cases he : (fvv_units s).1 = i
        · rw [if_pos he] at hq
          rw [if_pos (Or.inl he)]
          exact (ExecLe.seq_halt hq).mono (by omega)
        · rw [if_neg he] at hq
          by_cases hr : (fvv_units (fvv_units s).2).1 < a
          · rw [if_pos hr] at hq
            rw [if_neg (by tauto)]
            exact (hq.seq_norm hb).cast (by simp [mkv_nx2, ufv_nx]) (by omega)
          · rw [if_neg hr] at hq
            rw [if_pos (Or.inr hr)]
            exact (ExecLe.seq_halt hq).mono (by omega)))).cast ?_ (by simp <;> omega)
    clear hq hb hs1 hs2
    by_cases he : (fvv_units s).1 = i <;> by_cases hr : a < (fvv_units (fvv_units s).2).1 <;>
      simp [mkv_bad, fvv_rk, ufv_pa, he, hr]
  · exact (ExecLe.pop_cons (b := true) (s := s) rfl (ExecLe.halt false _)).cast
      (by simp [mkv_bad]) (by omega)

theorem mkv_ex_cN (R y Q D C P : Str) (a i : ℕ) (Y : Str) :
    ExecLe mkv_cN (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (if mkv_bad a i neg Y then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (mkv_nx2 Y) (List.replicate i true)
          D C P))
      (12 * Y.length + 2 * a + 2 * i + 40) := by
  rcases Y with _ | ⟨_ | _, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [mkv_bad, mkv_nx2, ufv_nx])
      (by omega)
  · have hs1 := fvv_units_length s
    have hs2 := fvv_units_length (fvv_units s).2
    have hq := mkv_ex_q (c₁ := .seq fvv_cL (move 5 4)) (c₂ := fvv_su) R y Q
      (List.replicate a true) D C P s i
      (mkv_ex_cLr R y Q (List.replicate i true) D C P (fvv_units s).2 a)
      (ufv_ex_su R y Q (List.replicate a true) [] (List.replicate i true) D C P (fvv_units s).2)
    have hb := ufv_ex_sb R y Q (List.replicate a true) [] (List.replicate i true) D C P
      (fvv_units (fvv_units s).2).2
    refine (ExecLe.pop_cons (b := false) (s := s) rfl (by rw [ufv_u7]; exact
      (show ExecLe (.seq (mkv_q (.seq fvv_cL (move 5 4)) fvv_su) ufv_sb) _
        (if (fvv_units s).1 = i ∧ ¬ a < (fvv_units (fvv_units s).2).1 then .halt false
          else .norm (ufv_st R y Q (List.replicate a true) [] (mkv_nx2 (false :: s))
            (List.replicate i true) D C P)) (12 * s.length + 2 * a + 2 * i + 38) from by
        by_cases he : (fvv_units s).1 = i
        · rw [if_pos he] at hq
          by_cases hr : a < (fvv_units (fvv_units s).2).1
          · rw [if_pos hr] at hq
            rw [if_neg (by tauto)]
            exact (hq.seq_norm hb).cast (by simp [mkv_nx2, ufv_nx]) (by omega)
          · rw [if_neg hr] at hq
            rw [if_pos ⟨he, hr⟩]
            exact (ExecLe.seq_halt hq).mono (by omega)
        · rw [if_neg he] at hq
          rw [if_neg (by tauto)]
          exact (hq.seq_norm hb).cast (by simp [mkv_nx2, ufv_nx]) (by omega)))).cast ?_
      (by simp <;> omega)
    clear hq hb hs1 hs2
    by_cases he : (fvv_units s).1 = i <;> by_cases hr : a < (fvv_units (fvv_units s).2).1 <;>
      simp [mkv_bad, fvv_rk, ufv_pa, he, hr]
  · refine (ExecLe.pop_cons (b := true) (s := s) rfl (by
      rw [ufv_u7]; exact mkv_ex_cB R y Q _ _ D C P true s)).cast ?_ (by simp <;> omega)
    simp [mkv_bad]

theorem mkv_ex_col (R y Q C Y D P : Str) (a i : ℕ) {s : SatSym} (hs : s ≠ sep) :
    ExecLe (hsv_sel s .brk mkv_cZ mkv_cP mkv_cN)
      (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (if mkv_bad a i s Y then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (mkv_nx2 Y) (List.replicate i true)
          D C P))
      (12 * Y.length + 2 * a + 2 * i + 40) := by
  cases s with
  | sep => exact absurd rfl hs
  | zero => exact (mkv_ex_cZ R y Q _ D C P i Y).mono (by omega)
  | pos => exact (mkv_ex_cP R y Q D C P a i Y).mono (by omega)
  | neg => exact mkv_ex_cN R y Q D C P a i Y

/-! ## The column loop of a used row, the tail loop -/

def mkv_kB : Cmd :=
  .pop 3 (.halt true) (.pop 3 (.halt true) .brk mkv_cZ) (.pop 3 (.halt true) mkv_cP mkv_cN)

def mkv_kL : Cmd := .loop mkv_kB

theorem mkv_ex_kL (R y Q' C D P : Str) (a i N : ℕ) (ha : a ≤ N) (hi : i ≤ N) :
    ∀ (r : List SatSym) (Y : Str), sep ∉ r → Y.length ≤ N →
    ExecLe mkv_kL
      (ufv_st R y (r.flatMap ic ++ false :: false :: Q') (List.replicate a true) [] Y
        (List.replicate i true) D C P)
      (if mkv_rowC a i r Y then
        .norm (ufv_st R y Q' (List.replicate a true) [] (mkv_nx2^[r.length] Y)
          (List.replicate i true) D C P)
      else .halt false)
      (r.length * (16 * N + 45) + 3)
  | [], Y, _, _ => by
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) (cS := .brk) (cZ := mkv_cZ)
      (cP := mkv_cP) (cN := mkv_cN) (Q := Q') sep
      (σ := ufv_st R y (false :: false :: Q') (List.replicate a true) [] Y
        (List.replicate i true) D C P) rfl (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp [mkv_rowC]) (by simp)
  | s :: r, Y, hr, hY => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hc := mkv_ex_col R y (r.flatMap ic ++ false :: false :: Q') C Y D P a i hs
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) s
      (Q := r.flatMap ic ++ false :: false :: Q')
      (σ := ufv_st R y ((s :: r).flatMap ic ++ false :: false :: Q') (List.replicate a true) []
        Y (List.replicate i true) D C P) (by simp) (by rw [ufv_u3]; exact hc)
    simp only [List.flatMap_cons, List.append_assoc] at hb ⊢
    by_cases hbad : mkv_bad a i s Y = true
    · rw [if_pos hbad] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [mkv_rowC, hbad]) (by simp; nlinarith)
    · rw [if_neg hbad] at hb
      have ih := mkv_ex_kL R y Q' C D P a i N ha hi r (mkv_nx2 Y)
        (fun e => hr (List.mem_cons_of_mem _ e)) ((mkv_nx2_length Y).trans hY)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; nlinarith)
      simp only [mkv_rowC, hbad, Bool.not_false, Bool.true_and, List.length_cons,
        iterate_succ_apply]

def mkv_tB : Cmd := .pop 7 .brk mkv_cA mkv_cB

def mkv_tL : Cmd := .loop mkv_tB

theorem mkv_ex_tL (R y Q K C D P : Str) (i N : ℕ) (hi : i ≤ N) : ∀ (m : ℕ) (Y : Str),
    Y.length ≤ m → m ≤ N →
    ExecLe mkv_tL (ufv_st R y Q K [] Y (List.replicate i true) D C P)
      (if mkv_tl i Y then .norm (ufv_st R y Q K [] [] (List.replicate i true) D C P)
        else .halt false)
      ((m + 1) * (14 * N + 30))
  | m, [], _, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [mkv_tl, mkv_all]) (by nlinarith)
  | 0, b :: s, h, _ => by simp at h
  | m + 1, b :: s, hY, hm => by
    have hlt := mkv_nx2_lt (Y := b :: s) (by simp)
    have ih := mkv_ex_tL R y Q K C D P i N hi m (mkv_nx2 (b :: s)) (by omega) (by omega)
    rw [mkv_tl_step]
    simp only [List.length_cons] at hY
    rcases b with _ | _
    · have hA := mkv_ex_cA R y Q K D C P i s
      by_cases he : (fvv_units s).1 = i
      · rw [if_pos he] at hA
        refine (ExecLe.loop_halt (ExecLe.pop_cons (b := false) (s := s) rfl (by
          rw [ufv_u7]; exact hA))).cast ?_ (by nlinarith)
        simp [mkv_zb, fvv_rk, he]
      · rw [if_neg he] at hA
        refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := s) rfl (by
          rw [ufv_u7]; exact hA)) ih).cast ?_ (by nlinarith)
        simp [mkv_zb, fvv_rk, he]
    · have hB := mkv_ex_cB R y Q K (List.replicate i true) D C P true s
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := s) rfl (by
        rw [ufv_u7]; exact hB)) ih).cast ?_ (by nlinarith)
      simp [mkv_zb]

end Pnp.Karp.MinKey
