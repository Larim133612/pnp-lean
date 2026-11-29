import Pnp.Karp.OpenShop
import Pnp.Karp.JobSeqNP

/-!
# OPEN-SHOP SCHEDULING ∈ NP: semantics, stack layout and small commands

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `mr :: dr :: J`, `Pnp/Karp/OpenShop.lean`) and a certificate `y`: a sequence of
`seg`-segments, segment `t` giving the start time `s t` of task `t` in binary (as for
`Pnp/Karp/JobSeqNP.lean`).

The verifier works with `m' = |mr|`, or `m' = |enc J|` (at least the number of tasks) if
`m = 0`, and processes the tasks in order.  For task `t` it computes `E = s t + ℓ t` (adder of
`Pnp/Karp/SubVer.lean`), checks `E ≤ D`, and then walks the *history* (the intervals of the
earlier tasks, most recent first, as bit-pair segments): the task at distance `k` is of the
same job iff `k ≤ t % m'` (the counter `AC`, a copy of `t % m'`) and of the same processor iff
`m' ∣ k` (the counter `CC`, reloaded with `m'` when it runs out); for such tasks the intervals
must be disjoint.  Finally `(s t, E)` is pushed onto the history and the counters `P = t % m'`,
`B = m' - t % m'` advance.

This file: the semantics (`osv_walk`, `osv_go`, `osv_res`), the stack layout `osv_S`, and the
small commands with their execution lemmas.
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.JobSeq

/-! ## Semantics -/

/-- The code of a history (most recent task first): per task its start and its end, as
segments. -/
def osv_hc : List (Str × Str) → Str
  | [] => []
  | p :: H => dbl p.1.reverse ++ true :: true :: (dbl p.2.reverse ++ true :: true :: osv_hc H)

/-- The intervals `[S, E)` and `[su, eu)` are disjoint (as the program checks it). -/
def osv_dj (S E su eu : Str) : Bool := kv_leF true E su || kv_leF true eu S

/-- The walk over the history for the task `[S, E)` (`A`: same-job counter, `C`:
same-processor counter, `MM`: its reload). -/
def osv_walk (S E MM : Str) : Str → Str → List (Str × Str) → Bool
  | _, _, [] => true
  | A, C, p :: H =>
    (if A = [] ∧ C.tail ≠ [] then true else osv_dj S E p.1 p.2) &&
      osv_walk S E MM A.tail (if C.tail = [] then MM else C.tail) H

/-- The end of a task with start `S` and length row `r`. -/
def osv_E (S : Str) (r : List SatSym) : Str := sv_addL false S (sv_bits r)

/-- The main loop (`D`: deadline bits, `MM`: the unary `m'`; history `H`, counters `P`, `B`,
the unread rows and certificate). -/
def osv_go (D MM : Str) : List (Str × Str) → Str → Str → List (List SatSym) → Str → Bool
  | _, _, _, [], _ => true
  | H, P, B, r :: rows, R =>
    kv_leF true (osv_E (seg R).1.reverse r) D &&
      osv_walk (seg R).1.reverse (osv_E (seg R).1.reverse r) MM P MM H &&
      osv_go D MM (((seg R).1.reverse, osv_E (seg R).1.reverse r) :: H)
        (if B.tail = [] then [] else true :: P) (if B.tail = [] then MM else B.tail) rows (seg R).2

/-- The unary `m'`. -/
def osv_MM (mr : List SatSym) (J : List (List SatSym)) : Str :=
  if mr = [] then enc J else (sv_bits mr).reverse

/-- The answer of the verifier on `(w, y)`. -/
def osv_res (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | mr :: dr :: J => osv_go (sv_bits dr) (osv_MM mr J) [] [] (osv_MM mr J) J y
  | _ => false

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
structure osv_S where
  R : Str
  M : Str
  H : Str
  Q : Str
  N : Str
  A : Str
  X : Str
  Y : Str
  S : Str
  MM : Str
  T : Str
  D : Str
  P : Str
  B : Str
  HC : Str
  AC : Str
  CC : Str
  SU : Str
  EU : Str
  X1 : Str
  X2 : Str
  FL : Str

/-- The stack assignment of a record. -/
def osv_S.st (s : osv_S) : ℕ → Str := fun j =>
  if j = 0 then s.R else
  if j = 1 then s.M else
  if j = 2 then s.H else
  if j = 3 then s.Q else
  if j = 4 then s.N else
  if j = 5 then s.A else
  if j = 6 then s.X else
  if j = 7 then s.Y else
  if j = 8 then s.S else
  if j = 9 then s.MM else
  if j = 10 then s.T else
  if j = 11 then s.D else
  if j = 12 then s.P else
  if j = 13 then s.B else
  if j = 14 then s.HC else
  if j = 15 then s.AC else
  if j = 16 then s.CC else
  if j = 17 then s.SU else
  if j = 18 then s.EU else
  if j = 19 then s.X1 else
  if j = 20 then s.X2 else
  if j = 21 then s.FL else []

theorem osv_st_big (s : osv_S) (j : ℕ) (h : 22 ≤ j) : s.st j = [] := by
  unfold osv_S.st; repeat rw [if_neg (by omega)]

local macro "osvx" : tactic =>
  `(tactic| (funext j; by_cases h : j < 22
             · interval_cases j <;> rfl
             · rw [update_of_ne (by omega), osv_st_big _ _ (by omega), osv_st_big _ _ (by omega)]))

section St
variable (s : osv_S) (v : Str)
@[simp] theorem osv_st0 : s.st 0 = s.R := rfl
@[simp] theorem osv_st1 : s.st 1 = s.M := rfl
@[simp] theorem osv_st2 : s.st 2 = s.H := rfl
@[simp] theorem osv_st3 : s.st 3 = s.Q := rfl
@[simp] theorem osv_st4 : s.st 4 = s.N := rfl
@[simp] theorem osv_st5 : s.st 5 = s.A := rfl
@[simp] theorem osv_st6 : s.st 6 = s.X := rfl
@[simp] theorem osv_st7 : s.st 7 = s.Y := rfl
@[simp] theorem osv_st8 : s.st 8 = s.S := rfl
@[simp] theorem osv_st9 : s.st 9 = s.MM := rfl
@[simp] theorem osv_st10 : s.st 10 = s.T := rfl
@[simp] theorem osv_st11 : s.st 11 = s.D := rfl
@[simp] theorem osv_st12 : s.st 12 = s.P := rfl
@[simp] theorem osv_st13 : s.st 13 = s.B := rfl
@[simp] theorem osv_st14 : s.st 14 = s.HC := rfl
@[simp] theorem osv_st15 : s.st 15 = s.AC := rfl
@[simp] theorem osv_st16 : s.st 16 = s.CC := rfl
@[simp] theorem osv_st17 : s.st 17 = s.SU := rfl
@[simp] theorem osv_st18 : s.st 18 = s.EU := rfl
@[simp] theorem osv_st19 : s.st 19 = s.X1 := rfl
@[simp] theorem osv_st20 : s.st 20 = s.X2 := rfl
@[simp] theorem osv_st21 : s.st 21 = s.FL := rfl
@[simp] theorem osv_u0 : update s.st 0 v = {s with R := v}.st := by osvx
@[simp] theorem osv_u1 : update s.st 1 v = {s with M := v}.st := by osvx
@[simp] theorem osv_u2 : update s.st 2 v = {s with H := v}.st := by osvx
@[simp] theorem osv_u3 : update s.st 3 v = {s with Q := v}.st := by osvx
@[simp] theorem osv_u4 : update s.st 4 v = {s with N := v}.st := by osvx
@[simp] theorem osv_u5 : update s.st 5 v = {s with A := v}.st := by osvx
@[simp] theorem osv_u6 : update s.st 6 v = {s with X := v}.st := by osvx
@[simp] theorem osv_u7 : update s.st 7 v = {s with Y := v}.st := by osvx
@[simp] theorem osv_u8 : update s.st 8 v = {s with S := v}.st := by osvx
@[simp] theorem osv_u9 : update s.st 9 v = {s with MM := v}.st := by osvx
@[simp] theorem osv_u10 : update s.st 10 v = {s with T := v}.st := by osvx
@[simp] theorem osv_u11 : update s.st 11 v = {s with D := v}.st := by osvx
@[simp] theorem osv_u12 : update s.st 12 v = {s with P := v}.st := by osvx
@[simp] theorem osv_u13 : update s.st 13 v = {s with B := v}.st := by osvx
@[simp] theorem osv_u14 : update s.st 14 v = {s with HC := v}.st := by osvx
@[simp] theorem osv_u15 : update s.st 15 v = {s with AC := v}.st := by osvx
@[simp] theorem osv_u16 : update s.st 16 v = {s with CC := v}.st := by osvx
@[simp] theorem osv_u17 : update s.st 17 v = {s with SU := v}.st := by osvx
@[simp] theorem osv_u18 : update s.st 18 v = {s with EU := v}.st := by osvx
@[simp] theorem osv_u19 : update s.st 19 v = {s with X1 := v}.st := by osvx
@[simp] theorem osv_u20 : update s.st 20 v = {s with X2 := v}.st := by osvx
@[simp] theorem osv_u21 : update s.st 21 v = {s with FL := v}.st := by osvx
end St

/-- Close a cost inequality (after simplifying the record projections if needed). -/
macro "osv_le" : tactic => `(tactic| first | omega | (simp <;> omega))

/-! ## Results with a check -/

/-- Normal termination if the check `b` passes, otherwise halt `false`. -/
def osv_ok (b : Bool) (σ : ℕ → Str) : Res := if b then .norm σ else .halt false

theorem osv_ok_true (σ : ℕ → Str) : osv_ok true σ = .norm σ := rfl
theorem osv_ok_false (σ : ℕ → Str) : osv_ok false σ = .halt false := rfl

theorem osv_seq_ok {c d : Cmd} {σ σ' σ'' : ℕ → Str} {b b' : Bool} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (osv_ok b σ') T₁) (h2 : b = true → ExecLe d σ' (osv_ok b' σ'') T₂) :
    ExecLe (.seq c d) σ (osv_ok (b && b') σ'') (T₁ + T₂) := by
  cases b
  · exact (ExecLe.seq_halt h1).cast rfl (by omega)
  · exact ExecLe.seq_norm h1 (h2 rfl)

theorem osv_seq_okH {c d : Cmd} {σ σ' : ℕ → Str} {b b' : Bool} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (osv_ok b σ') T₁) (h2 : b = true → ExecLe d σ' (.halt b') T₂) :
    ExecLe (.seq c d) σ (.halt (b && b')) (T₁ + T₂) := by
  cases b
  · exact (ExecLe.seq_halt h1).cast rfl (by omega)
  · exact ExecLe.seq_norm h1 (h2 rfl)

theorem osv_seq_okN {c d : Cmd} {σ σ' σ'' : ℕ → Str} {b : Bool} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (osv_ok b σ') T₁) (h2 : ExecLe d σ' (.norm σ'') T₂) :
    ExecLe (.seq c d) σ (osv_ok b σ'') (T₁ + T₂) := by
  have := osv_seq_ok (b' := true) h1 (fun _ => h2)
  simpa using this

theorem osv_loop_ok {c : Cmd} {σ σ' σ'' : ℕ → Str} {b b' : Bool} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (osv_ok b σ') T₁)
    (h2 : b = true → ExecLe (.loop c) σ' (osv_ok b' σ'') T₂) :
    ExecLe (.loop c) σ (osv_ok (b && b') σ'') (T₁ + T₂) := by
  cases b
  · exact (ExecLe.loop_halt h1).cast rfl (by omega)
  · exact ExecLe.loop_norm h1 (h2 rfl)

theorem osv_loop_okH {c : Cmd} {σ σ' : ℕ → Str} {b b' : Bool} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (osv_ok b σ') T₁)
    (h2 : b = true → ExecLe (.loop c) σ' (.halt b') T₂) :
    ExecLe (.loop c) σ (.halt (b && b')) (T₁ + T₂) := by
  cases b
  · exact (ExecLe.loop_halt h1).cast rfl (by omega)
  · exact ExecLe.loop_norm h1 (h2 rfl)

theorem osv_ok_norm {c : Cmd} {σ σ' : ℕ → Str} {T : ℕ} (h : ExecLe c σ (.norm σ') T) :
    ExecLe c σ (osv_ok true σ') T := h

/-! ## Pushing a segment -/

/-- One step of `osv_dpush`: a bit `x` of `a` becomes `[false, x]` on `b`. -/
def osv_dpB (a b : ℕ) : Cmd :=
  .pop a .brk (.seq (.push b false) (.push b false)) (.seq (.push b true) (.push b false))

/-- Push the bits of stack `a` (emptied) onto stack `b` as one segment. -/
def osv_dpush (a b : ℕ) : Cmd := .seq (.push b true) (.seq (.push b true) (.loop (osv_dpB a b)))

theorem osv_ex_dpL {a b : ℕ} (hab : a ≠ b) : ∀ (X : Str) (σ : ℕ → Str), σ a = X →
    ExecLe (.loop (osv_dpB a b)) σ (.norm (update (update σ a []) b (dbl X.reverse ++ σ b)))
      (3 * X.length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by
        congr 1; funext j; simp only [update_apply]
        split_ifs <;> simp_all) (by simp)
  | x :: X, σ, h => by
    have hb : ExecLe (osv_dpB a b) σ
        (.norm (update (update σ a X) b (false :: x :: σ b))) 3 := by
      refine ExecLe.pop_cons h ?_
      have e : ∀ y : Bool, ExecLe (.seq (.push b y) (.push b false)) (update σ a X)
          (.norm (update (update σ a X) b (false :: y :: σ b))) 2 := by
        intro y
        have h1 := ExecLe.push b y (update σ a X)
        have h2 := ExecLe.push b false (update (update σ a X) b (y :: (update σ a X) b))
        refine (h1.seq_norm h2).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]
        split_ifs <;> simp_all
      cases x
      · exact e false
      · exact e true
    have ih := osv_ex_dpL hab X (update (update σ a X) b (false :: x :: σ b))
      (by rw [update_of_ne hab, update_self])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j
    simp only [update_apply, List.reverse_cons, dbl, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_assoc]
    split_ifs <;> simp_all

theorem osv_ex_dpush {a b : ℕ} (hab : a ≠ b) (σ : ℕ → Str) :
    ExecLe (osv_dpush a b) σ
      (.norm (update (update σ a []) b (dbl (σ a).reverse ++ true :: true :: σ b)))
      (3 * (σ a).length + 4) := by
  have h1 := ExecLe.push b true σ
  have h2 := ExecLe.push b true (update σ b (true :: σ b))
  have h3 := osv_ex_dpL hab (σ a) (update (update σ b (true :: σ b)) b
    (true :: (update σ b (true :: σ b)) b)) (by simp [update_of_ne hab])
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  congr 1; funext j; simp only [update_apply]
  split_ifs <;> simp_all

/-! ## The adder -/

theorem osv_mix (s : osv_S) (R Q Tv A S : Str) (c : Bool) :
    kv_mix tv_Fa (sv_st R Q Tv A S c) s.st =
      {s with Q := Q, N := Tv, A := A, X := S, Y := CookLevin.fl c}.st := by
  funext j
  by_cases hj : j < 22
  · interval_cases j <;> rfl
  · have hF : tv_Fa j = true := by simp [tv_Fa]; omega
    simp only [kv_mix, hF, if_true]
    rw [osv_st_big _ _ (by omega), osv_st_big _ _ (by omega)]

/-- Add the row on `Q` (stack `3`) to `A` (stack `5`). -/
theorem osv_ex_add (s : osv_S) (Nacc : ℕ) (t : List SatSym) (Q' : Str) (hsep : sep ∉ t)
    (hQ : s.Q = t.flatMap ic ++ false :: false :: Q') (hN : s.N = []) (hX : s.X = [])
    (hY : s.Y = []) (hl : s.A.length + t.length ≤ Nacc) :
    ExecLe sv_addLoop s.st (.norm {s with Q := Q', A := sv_addL false s.A (sv_bits t)}.st)
      (7 * t.length + 8 * Nacc + 20) := by
  have h := sv_ex_addRow (R := s.R) (T := []) Nacc Q' t s.A [] false hsep (by simp; omega)
  have h' := kv_mix_le s.st h tv_av_add
  simp only [kv_rmap] at h'
  rw [osv_mix, osv_mix] at h'
  have e0 : ({s with
      N := [], X := [], Y := CookLevin.fl false,
      Q := t.flatMap ic ++ false :: false :: Q'} : osv_S) = s := by
    cases s; simp_all [CookLevin.fl]

  rw [e0] at h'
  refine h'.cast ?_ le_rfl
  congr 1; cases s; simp_all [CookLevin.fl]

end Pnp.Karp.OpenShop
