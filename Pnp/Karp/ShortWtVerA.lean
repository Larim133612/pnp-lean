import Pnp.Karp.ShortWt
import Pnp.Karp.KnapNP
import Pnp.Karp.SubNP

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP: semantics and small commands

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `kr :: wr :: sr :: tr :: E`, `Pnp/Karp/ShortWt.lean`) and a certificate `y`.  The
certificate describes a walk from `s = |sr|` as a sequence of *passes*: a pass starts with the
bit `true` (a missing or `false` bit ends the walk) and then has one bit per group of four
rows of `E` (missing bits are `false`); a set bit at the group of edge `e` takes the edge `e`
from the current vertex `c` (if its first endpoint is `c`, to its second, else, if its second
endpoint is `c`, to its first; otherwise the certificate is rejected) and adds its length and
weight to the binary accumulators `AL`, `AW` (ripple-carry adder of `Pnp/Karp/SubVer.lean`).
At the end the verifier checks `c = |tr|`, `AL ≤ K`, `AW ≤ W`.

This file: the semantics (`swv_pass`, `swv_outer`, `swv_res`), the stack layout `swv_S`, and the
small commands with their execution lemmas.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack

/-! ## Semantics -/

/-- One pass over the edge rows (`R`: certificate bits, `c`: current vertex, `AL`, `AW`: the
accumulators). -/
def swv_pass : Str → ℕ → Str → Str → List (List SatSym) → Option (Str × ℕ × Str × Str)
  | R, c, AL, AW, [] => some (R, c, AL, AW)
  | R, c, AL, AW, r0 :: rest =>
    if R.headD false then
      match rest with
      | r1 :: r2 :: r3 :: E =>
        if r0.length = c then
          swv_pass R.tail r1.length (sv_addL false AL (sv_bits r2)) (sv_addL false AW (sv_bits r3)) E
        else if r1.length = c then
          swv_pass R.tail r0.length (sv_addL false AL (sv_bits r2)) (sv_addL false AW (sv_bits r3)) E
        else none
      | _ => none
    else swv_pass R.tail c AL AW (rest.drop 3)
termination_by _ _ _ _ rows => rows.length
decreasing_by all_goals simp_wf; all_goals omega

/-- The passes (fuel `n`); returns the unread certificate bits, the vertex and the
accumulators. -/
def swv_outer (E : List (List SatSym)) : ℕ → Str → ℕ → Str → Str → Option (Str × ℕ × Str × Str)
  | 0, R, c, AL, AW => some (R.tail, c, AL, AW)
  | n + 1, R, c, AL, AW =>
    match R with
    | true :: R' =>
      match swv_pass R' c AL AW E with
      | none => none
      | some (R'', c', AL', AW') => swv_outer E n R'' c' AL' AW'
    | _ => some (R.tail, c, AL, AW)

/-- The answer of the verifier. -/
def swv_res (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | kr :: wr :: sr :: tr :: E =>
    match swv_outer E y.length y sr.length [] [] with
    | none => false
    | some (_, c, AL, AW) =>
      decide (c = tr.length) && kv_leF true AL (sv_bits kr) && kv_leF true AW (sv_bits wr)
  | _ => false

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
structure swv_S where
  R : Str
  Q : Str
  K : Str
  AL : Str
  C : Str
  U : Str
  AW : Str
  V : Str
  Wb : Str
  Tt : Str
  M : Str
  X : Str
  Y : Str
  F : Str
  Tm : Str

/-- The stack assignment of a record. -/
def swv_S.st (s : swv_S) : ℕ → Str := fun j =>
  if j = 0 then s.R else if j = 3 then s.Q else if j = 4 then s.K else if j = 5 then s.AL else
  if j = 8 then s.C else if j = 9 then s.U else if j = 10 then s.AW else if j = 11 then s.V else
  if j = 12 then s.Wb else if j = 13 then s.Tt else if j = 14 then s.M else
  if j = 15 then s.X else if j = 16 then s.Y else if j = 17 then s.F else
  if j = 18 then s.Tm else []

theorem swv_st_big (s : swv_S) (j : ℕ) (h : 19 ≤ j) : s.st j = [] := by
  unfold swv_S.st; repeat rw [if_neg (by omega)]

local macro "swx" : tactic =>
  `(tactic| (funext j; by_cases h : j < 19
             · interval_cases j <;> rfl
             · rw [update_of_ne (by omega), swv_st_big _ _ (by omega), swv_st_big _ _ (by omega)]))

section St
variable (s : swv_S) (v : Str)
@[simp] theorem swv_st0 : s.st 0 = s.R := rfl
@[simp] theorem swv_st1 : s.st 1 = [] := rfl
@[simp] theorem swv_st2 : s.st 2 = [] := rfl
@[simp] theorem swv_st3 : s.st 3 = s.Q := rfl
@[simp] theorem swv_st4 : s.st 4 = s.K := rfl
@[simp] theorem swv_st5 : s.st 5 = s.AL := rfl
@[simp] theorem swv_st6 : s.st 6 = [] := rfl
@[simp] theorem swv_st7 : s.st 7 = [] := rfl
@[simp] theorem swv_st8 : s.st 8 = s.C := rfl
@[simp] theorem swv_st9 : s.st 9 = s.U := rfl
@[simp] theorem swv_st10 : s.st 10 = s.AW := rfl
@[simp] theorem swv_st11 : s.st 11 = s.V := rfl
@[simp] theorem swv_st12 : s.st 12 = s.Wb := rfl
@[simp] theorem swv_st13 : s.st 13 = s.Tt := rfl
@[simp] theorem swv_st14 : s.st 14 = s.M := rfl
@[simp] theorem swv_st15 : s.st 15 = s.X := rfl
@[simp] theorem swv_st16 : s.st 16 = s.Y := rfl
@[simp] theorem swv_st17 : s.st 17 = s.F := rfl
@[simp] theorem swv_st18 : s.st 18 = s.Tm := rfl
@[simp] theorem swv_u0 : update s.st 0 v = {s with R := v}.st := by swx
@[simp] theorem swv_u3 : update s.st 3 v = {s with Q := v}.st := by swx
@[simp] theorem swv_u4 : update s.st 4 v = {s with K := v}.st := by swx
@[simp] theorem swv_u5 : update s.st 5 v = {s with AL := v}.st := by swx
@[simp] theorem swv_u8 : update s.st 8 v = {s with C := v}.st := by swx
@[simp] theorem swv_u9 : update s.st 9 v = {s with U := v}.st := by swx
@[simp] theorem swv_u10 : update s.st 10 v = {s with AW := v}.st := by swx
@[simp] theorem swv_u11 : update s.st 11 v = {s with V := v}.st := by swx
@[simp] theorem swv_u12 : update s.st 12 v = {s with Wb := v}.st := by swx
@[simp] theorem swv_u13 : update s.st 13 v = {s with Tt := v}.st := by swx
@[simp] theorem swv_u14 : update s.st 14 v = {s with M := v}.st := by swx
@[simp] theorem swv_u15 : update s.st 15 v = {s with X := v}.st := by swx
@[simp] theorem swv_u16 : update s.st 16 v = {s with Y := v}.st := by swx
@[simp] theorem swv_u17 : update s.st 17 v = {s with F := v}.st := by swx
@[simp] theorem swv_u18 : update s.st 18 v = {s with Tm := v}.st := by swx
end St

/-! ## Generic commands -/

/-- Equal lengths: empty `a` and `b`, push `true` onto `f` if `|σ a| = |σ b|`. -/
def swv_eqB (a b f : ℕ) : Cmd :=
  .pop a (.pop b (.seq (.push f true) .brk) (.seq (drain b) .brk) (.seq (drain b) .brk))
    (.pop b (.seq (drain a) .brk) .skip .skip)
    (.pop b (.seq (drain a) .brk) .skip .skip)

def swv_eqF (a b f : ℕ) : Cmd := .loop (swv_eqB a b f)

section EqF
variable {a b f : ℕ} (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f)
include hab haf hbf

theorem swv_ex_eqF : ∀ (A B : Str) (σ : ℕ → Str), σ a = A → σ b = B →
    ExecLe (swv_eqF a b f) σ
      (.norm (update (update (update σ a []) b []) f
        ((if A.length = B.length then [true] else []) ++ σ f)))
      (5 * (A.length + B.length) + 6)
  | [], [], σ, ha, hb => by
    have e1 : update σ a [] = σ := update_eq_self_iff.mpr ha.symm
    have e2 : update σ b [] = σ := update_eq_self_iff.mpr hb.symm
    refine (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.pop_nil hb
      ((ExecLe.push f true σ).seq_norm (ExecLe.brk _))))).cast ?_ (by simp)
    rw [e1, e2]; simp
  | [], y :: B, σ, ha, hb => by
    have e1 : update σ a [] = σ := update_eq_self_iff.mpr ha.symm
    have hd := exec_drain b B (update σ b B) (by simp)
    have h1 : ExecLe (swv_eqB a b f) σ (.brk (update σ b [])) (2 * B.length + 5) := by
      rw [update_idem] at hd
      exact (ExecLe.pop_nil ha (ExecLe.pop_same hb ((ExecLe.of hd).seq_norm (ExecLe.brk _)))).cast
        rfl (by omega)
    refine (ExecLe.loop_brk h1).cast ?_ (by simp; omega)
    rw [e1]; simp [hbf.symm]
  | x :: A, [], σ, ha, hb => by
    have hd := exec_drain a A (update σ a A) (by simp)
    have hb' : update σ a A b = [] := by simp [hab.symm, hb]
    have e2 : update σ b [] = σ := update_eq_self_iff.mpr hb.symm
    have h1 : ExecLe (swv_eqB a b f) σ (.brk (update σ a [])) (2 * A.length + 5) := by
      rw [update_idem] at hd
      exact (ExecLe.pop_same ha (ExecLe.pop_nil hb' ((ExecLe.of hd).seq_norm (ExecLe.brk _)))).cast
        rfl (by omega)
    refine (ExecLe.loop_brk h1).cast ?_ (by simp; omega)
    rw [update_comm hab, e2]; simp [haf.symm]
  | x :: A, y :: B, σ, ha, hb => by
    have ih := swv_ex_eqF A B (update (update σ a A) b B) (by simp [hab]) (by simp)
    have hb' : update σ a A b = y :: B := by simp [hab.symm, hb]
    have h1 : ExecLe (swv_eqB a b f) σ (.norm (update (update σ a A) b B)) 3 := by
      refine ExecLe.pop_cons ha ?_
      cases x <;> cases y <;> exact ExecLe.pop_cons hb' (ExecLe.skip _)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    congr 1
    have e1 : update (update σ a A) b B f = σ f := by simp [haf.symm, hbf.symm]
    rw [e1]
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    congr 1
    funext j; simp only [update_apply]; split_ifs <;> rfl

end EqF

theorem swv_pop2 {cE cX0 cX1 c0 c1 c2 c3 : Cmd} {σ : ℕ → Str} {x : SatSym} {Q : Str}
    {r : Res} {T : ℕ} (h3 : σ 3 = ic x ++ Q)
    (h : ExecLe (sv_sel x c0 c1 c2 c3) (update σ 3 Q) r T) :
    ExecLe (.pop 3 cE (.pop 3 cX0 c0 c1) (.pop 3 cX1 c2 c3)) σ r (T + 2) := by
  cases x with
  | sep => exact (ExecLe.pop_cons (b := false) (s := false :: Q) (by simpa [ic] using h3)
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (by simpa [update_idem, sv_sel] using h))).cast rfl le_rfl
  | zero => exact (ExecLe.pop_cons (b := false) (s := true :: Q) (by simpa [ic] using h3)
      (ExecLe.pop_cons (b := true) (s := Q) (by simp) (by simpa [update_idem, sv_sel] using h))).cast rfl le_rfl
  | pos => exact (ExecLe.pop_cons (b := true) (s := false :: Q) (by simpa [ic] using h3)
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (by simpa [update_idem, sv_sel] using h))).cast rfl le_rfl
  | neg => exact (ExecLe.pop_cons (b := true) (s := true :: Q) (by simpa [ic] using h3)
      (ExecLe.pop_cons (b := true) (s := Q) (by simp) (by simpa [update_idem, sv_sel] using h))).cast rfl le_rfl

/-- Read one row from stack `3`, pushing `g x` onto `k` for each symbol `x` (halt `false` if
stack `3` is empty). -/
def swv_rdB (k : ℕ) (g : SatSym → Bool) : Cmd :=
  .pop 3 (.halt false) (.pop 3 (.halt false) .brk (.push k (g zero)))
    (.pop 3 (.halt false) (.push k (g pos)) (.push k (g neg)))

def swv_rd (k : ℕ) (g : SatSym → Bool) : Cmd := .loop (swv_rdB k g)

theorem swv_ex_rd_nil (k : ℕ) (g : SatSym → Bool) (σ : ℕ → Str) (h : σ 3 = []) :
    ExecLe (swv_rd k g) σ (.halt false) 2 :=
  ExecLe.loop_halt (ExecLe.pop_nil h (ExecLe.halt false _))

theorem swv_ex_rd {k : ℕ} (hk : k ≠ 3) (g : SatSym → Bool) (Q' : Str) : ∀ (r : List SatSym)
    (σ : ℕ → Str), σ 3 = r.flatMap ic ++ false :: false :: Q' → sep ∉ r →
    ExecLe (swv_rd k g) σ (.norm (update (update σ 3 Q') k ((r.map g).reverse ++ σ k)))
      (3 * r.length + 3)
  | [], σ, h, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q') (by simpa using h)
      (ExecLe.pop_cons (b := false) (s := Q') (by simp) (ExecLe.brk _)))).cast ?_ (by simp)
    simp [update_idem, update_of_ne hk]
  | x :: r, σ, h, hr => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have h3 : σ 3 = ic x ++ (r.flatMap ic ++ false :: false :: Q') := by
      rw [h, List.flatMap_cons, List.append_assoc]
    have ih := swv_ex_rd hk g Q' r
      (update (update σ 3 (r.flatMap ic ++ false :: false :: Q')) k (g x :: σ k))
      (by simp [hk.symm]) hr'
    have hp := ExecLe.push k (g x) (update σ 3 (r.flatMap ic ++ false :: false :: Q'))
    rw [update_of_ne hk] at hp
    have hb := swv_pop2 (cE := .halt false) (cX0 := .halt false) (cX1 := .halt false)
      (c0 := .brk) (c1 := .push k (g zero)) (c2 := .push k (g pos)) (c3 := .push k (g neg)) h3
      (r := .norm (update (update σ 3 (r.flatMap ic ++ false :: false :: Q')) k (g x :: σ k)))
      (T := 1) (by cases x <;> first | exact absurd rfl hx | exact hp)
    refine (ExecLe.loop_norm (c := swv_rdB k g) (σ' := update (update σ 3 (r.flatMap ic ++ false :: false :: Q')) k (g x :: σ k)) hb ih).cast ?_ (by simp; omega)
    congr 1
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [update_comm hk, update_idem, update_self, update_idem]

/-- Skip one row of stack `3` (nothing if it is empty). -/
def swv_skB : Cmd := .pop 3 .brk (.pop 3 .brk .brk .skip) (.pop 3 .brk .skip .skip)

def swv_sk : Cmd := .loop swv_skB

theorem swv_ex_sk_nil (σ : ℕ → Str) (h : σ 3 = []) : ExecLe swv_sk σ (.norm σ) 2 :=
  ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))

theorem swv_ex_sk (Q' : Str) : ∀ (r : List SatSym) (σ : ℕ → Str),
    σ 3 = r.flatMap ic ++ false :: false :: Q' → sep ∉ r →
    ExecLe swv_sk σ (.norm (update σ 3 Q')) (3 * r.length + 3)
  | [], σ, h, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q') (by simpa using h)
      (ExecLe.pop_cons (b := false) (s := Q') (by simp) (ExecLe.brk _)))).cast ?_ (by simp)
    simp [update_idem]
  | x :: r, σ, h, hr => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have h3 : σ 3 = ic x ++ (r.flatMap ic ++ false :: false :: Q') := by
      rw [h, List.flatMap_cons, List.append_assoc]
    have ih := swv_ex_sk Q' r (update σ 3 (r.flatMap ic ++ false :: false :: Q')) (by simp) hr'
    have hb := swv_pop2 (cE := .brk) (cX0 := .brk) (cX1 := .brk)
      (c0 := .brk) (c1 := .skip) (c2 := .skip) (c3 := .skip) h3
      (r := .norm _) (T := 1) (by cases x <;> first | exact absurd rfl hx | exact ExecLe.skip _)
    exact (ExecLe.loop_norm (c := swv_skB) hb ih).cast (by simp [update_idem]) (by simp; omega)

/-- Skipping a row of the code of a list of rows. -/
theorem swv_ex_skE (σ : ℕ → Str) : ∀ (rows : List (List SatSym)), σ 3 = enc rows →
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe swv_sk σ (.norm (update σ 3 (enc rows.tail))) (3 * (rows.headD []).length + 3)
  | [], h, _ => (swv_ex_sk_nil σ h).cast (by rw [List.tail_nil, ← h, update_eq_self]) (by omega)
  | r :: rows, h, hs => (swv_ex_sk (enc rows) r σ (by rw [h, enc_cons]) (hs r (by simp))).cast
      rfl (by simp)

/-- Continue with `c` if stack `3` is not empty, else with `cE`. -/
def swv_pk (cE c : Cmd) : Cmd := .pop 3 cE (.seq (.push 3 false) c) (.seq (.push 3 true) c)

theorem swv_ex_pk {cE c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ} {b : Bool} {s : Str}
    (h3 : σ 3 = b :: s) (h : ExecLe c σ r T) : ExecLe (swv_pk cE c) σ r (T + 2) := by
  have hp := ExecLe.push 3 b (update σ 3 s)
  rw [update_self, update_idem, ← h3, update_eq_self] at hp
  have h2 : ExecLe (if b then Cmd.seq (.push 3 true) c else Cmd.seq (.push 3 false) c)
      (update σ 3 s) r (1 + T) := by
    cases b <;> exact hp.seq_norm h
  exact (ExecLe.pop_cons h3 h2).cast rfl (by omega)

theorem swv_ex_pk_nil {cE c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ} (h3 : σ 3 = [])
    (h : ExecLe cE σ r T) : ExecLe (swv_pk cE c) σ r (T + 1) := ExecLe.pop_nil h3 h

theorem swv_enc_ne {r : List SatSym} {rows : List (List SatSym)} :
    ∃ b s, enc (r :: rows) = b :: s := by
  rw [enc_cons]
  cases r with
  | nil => exact ⟨false, _, rfl⟩
  | cons x r => cases x <;> exact ⟨_, _, rfl⟩

end Pnp.Karp.ShortWt
