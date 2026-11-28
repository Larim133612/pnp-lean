import Pnp.Karp.DisjPaths
import Pnp.Karp.HamGen

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 1: registers, primitives, loops

Layout `st2` of `Pnp/Karp/CliqueGen.lean`: stack `1` the output, `2` the code `W` of `trunc w`,
`3` / `4` the rest of `trunc w` for the outer / inner scans.  Unary registers (`dpp_rg`):
`5 ↦ L`, `6 ↦ M`, `8 ↦ C` (clauses left, outer), `9 ↦ K` (clause index, outer),
`10 ↦ D` (positions left, outer), `12 ↦ J` (position, outer), `13 ↦ C2` (clauses left, inner),
`14 ↦ X` (position test, inner), `15 ↦ D2` (padding, inner), `16 ↦ Kc` (clause test, inner);
`7` is the countdown of `Color.zLoop`, `11` the copy temporary.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Registers and states -/

/-- The register values. -/
structure dpp_R where
  L : ℕ
  M : ℕ
  C : ℕ
  K : ℕ
  D : ℕ
  J : ℕ
  C2 : ℕ
  X : ℕ
  D2 : ℕ
  Kc : ℕ

/-- The register function. -/
def dpp_rg (s : dpp_R) : ℕ → ℕ := fun r =>
  if r = 5 then s.L else if r = 6 then s.M else if r = 8 then s.C else if r = 9 then s.K else
  if r = 10 then s.D else if r = 12 then s.J else if r = 13 then s.C2 else if r = 14 then s.X
  else if r = 15 then s.D2 else if r = 16 then s.Kc else 0

/-- Setting one register. -/
def dpp_set (s : dpp_R) (r n : ℕ) : dpp_R :=
  if r = 5 then {s with L := n} else if r = 6 then {s with M := n} else
  if r = 8 then {s with C := n} else if r = 9 then {s with K := n} else
  if r = 10 then {s with D := n} else if r = 12 then {s with J := n} else
  if r = 13 then {s with C2 := n} else if r = 14 then {s with X := n} else
  if r = 15 then {s with D2 := n} else if r = 16 then {s with Kc := n} else s

/-- The used registers. -/
def dpp_ok (r : ℕ) : Prop :=
  r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16

section RG
variable (s : dpp_R) (n : ℕ)
@[simp] theorem dpp_rg5 : dpp_rg s 5 = s.L := by simp [dpp_rg]
@[simp] theorem dpp_rg6 : dpp_rg s 6 = s.M := by simp [dpp_rg]
@[simp] theorem dpp_rg7 : dpp_rg s 7 = 0 := by simp [dpp_rg]
@[simp] theorem dpp_rg8 : dpp_rg s 8 = s.C := by simp [dpp_rg]
@[simp] theorem dpp_rg9 : dpp_rg s 9 = s.K := by simp [dpp_rg]
@[simp] theorem dpp_rg10 : dpp_rg s 10 = s.D := by simp [dpp_rg]
@[simp] theorem dpp_rg11 : dpp_rg s 11 = 0 := by simp [dpp_rg]
@[simp] theorem dpp_rg12 : dpp_rg s 12 = s.J := by simp [dpp_rg]
@[simp] theorem dpp_rg13 : dpp_rg s 13 = s.C2 := by simp [dpp_rg]
@[simp] theorem dpp_rg14 : dpp_rg s 14 = s.X := by simp [dpp_rg]
@[simp] theorem dpp_rg15 : dpp_rg s 15 = s.D2 := by simp [dpp_rg]
@[simp] theorem dpp_rg16 : dpp_rg s 16 = s.Kc := by simp [dpp_rg]

@[simp] theorem dpp_set5 : dpp_set s 5 n = {s with L := n} := by simp [dpp_set]
@[simp] theorem dpp_set6 : dpp_set s 6 n = {s with M := n} := by simp [dpp_set]
@[simp] theorem dpp_set8 : dpp_set s 8 n = {s with C := n} := by simp [dpp_set]
@[simp] theorem dpp_set9 : dpp_set s 9 n = {s with K := n} := by simp [dpp_set]
@[simp] theorem dpp_set10 : dpp_set s 10 n = {s with D := n} := by simp [dpp_set]
@[simp] theorem dpp_set12 : dpp_set s 12 n = {s with J := n} := by simp [dpp_set]
@[simp] theorem dpp_set13 : dpp_set s 13 n = {s with C2 := n} := by simp [dpp_set]
@[simp] theorem dpp_set14 : dpp_set s 14 n = {s with X := n} := by simp [dpp_set]
@[simp] theorem dpp_set15 : dpp_set s 15 n = {s with D2 := n} := by simp [dpp_set]
@[simp] theorem dpp_set16 : dpp_set s 16 n = {s with Kc := n} := by simp [dpp_set]
end RG

theorem dpp_ok.ge {r : ℕ} (h : dpp_ok r) : 5 ≤ r := by
  rcases h with h | h | h | h | h | h | h | h | h | h <;> omega
theorem dpp_ok.ne7 {r : ℕ} (h : dpp_ok r) : r ≠ 7 := by
  rcases h with h | h | h | h | h | h | h | h | h | h <;> omega
theorem dpp_ok.ne11 {r : ℕ} (h : dpp_ok r) : r ≠ 11 := by
  rcases h with h | h | h | h | h | h | h | h | h | h <;> omega

theorem dpp_upd {r : ℕ} (h : dpp_ok r) (s : dpp_R) (n : ℕ) :
    update (dpp_rg s) r n = dpp_rg (dpp_set s r n) := by
  funext i
  by_cases hi : i = r
  · subst hi; rw [update_self]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [update_of_ne hi]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dpp_set5, dpp_set6, dpp_set8, dpp_set9, dpp_set10, dpp_set12, dpp_set13,
        dpp_set14, dpp_set15, dpp_set16] <;> simp [dpp_rg, hi]

theorem dpp_set_set {r : ℕ} (h : dpp_ok r) (s : dpp_R) (n k : ℕ) :
    dpp_set (dpp_set s r n) r k = dpp_set s r k := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dpp_set_self {r : ℕ} (h : dpp_ok r) (s : dpp_R) : dpp_set s r (dpp_rg s r) = s := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dpp_rg_set {r : ℕ} (h : dpp_ok r) (s : dpp_R) (n : ℕ) : dpp_rg (dpp_set s r n) r = n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dpp_ok5 : dpp_ok 5 := by unfold dpp_ok; omega
theorem dpp_ok6 : dpp_ok 6 := by unfold dpp_ok; omega
theorem dpp_ok8 : dpp_ok 8 := by unfold dpp_ok; omega
theorem dpp_ok9 : dpp_ok 9 := by unfold dpp_ok; omega
theorem dpp_ok10 : dpp_ok 10 := by unfold dpp_ok; omega
theorem dpp_ok12 : dpp_ok 12 := by unfold dpp_ok; omega
theorem dpp_ok13 : dpp_ok 13 := by unfold dpp_ok; omega
theorem dpp_ok14 : dpp_ok 14 := by unfold dpp_ok; omega
theorem dpp_ok15 : dpp_ok 15 := by unfold dpp_ok; omega
theorem dpp_ok16 : dpp_ok 16 := by unfold dpp_ok; omega

/-- The states. -/
def dpp_S (W O Q : Str) (E : List SatSym) (s : dpp_R) : ℕ → Str := st2 W O Q (rv E) (dpp_rg s)

section S
variable (W O Q : Str) (E : List SatSym) (s : dpp_R)
@[simp] theorem dpp_S1 : dpp_S W O Q E s 1 = rv E := rfl
@[simp] theorem dpp_S2 : dpp_S W O Q E s 2 = W := rfl
@[simp] theorem dpp_S3 : dpp_S W O Q E s 3 = O := rfl
@[simp] theorem dpp_S4 : dpp_S W O Q E s 4 = Q := rfl

theorem dpp_Sreg {r : ℕ} (hr : 5 ≤ r) : dpp_S W O Q E s r = List.replicate (dpp_rg s r) true :=
  st2_reg hr

theorem dpp_updS3 (O' : Str) : update (dpp_S W O Q E s) 3 O' = dpp_S W O' Q E s := upd2_3 O'
theorem dpp_updS4 (Q' : Str) : update (dpp_S W O Q E s) 4 Q' = dpp_S W O Q' E s := upd2_4 Q'

theorem dpp_updS {r : ℕ} (h : dpp_ok r) (n : ℕ) :
    update (dpp_S W O Q E s) r (List.replicate n true) = dpp_S W O Q E (dpp_set s r n) := by
  unfold dpp_S; rw [upd2_reg h.ge, dpp_upd h]
end S

/-! ## Register steps -/

section Reg
variable (W O Q : Str) (E : List SatSym) (s : dpp_R)

theorem dpp_push {r : ℕ} (h : dpp_ok r) :
    ExecLe (.push r true) (dpp_S W O Q E s)
      (.norm (dpp_S W O Q E (dpp_set s r (dpp_rg s r + 1)))) 1 :=
  (ex_push_reg h.ge _ _).cast (by unfold dpp_S; rw [dpp_upd h]) le_rfl

theorem dpp_dec {r : ℕ} (h : dpp_ok r) :
    ExecLe (hg_dec r) (dpp_S W O Q E s)
      (.norm (dpp_S W O Q E (dpp_set s r (dpp_rg s r - 1)))) 2 := by
  rcases hs : dpp_rg s r with _ | n
  · refine (ExecLe.pop_nil (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs]; rfl) (ExecLe.skip _)).cast ?_
      le_rfl
    rw [Nat.zero_sub, ← hs, dpp_set_self h]
  · refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs, List.replicate_succ]) ?_
    rw [if_pos rfl, dpp_updS _ _ _ _ _ h, Nat.add_sub_cancel]
    exact ExecLe.skip _

theorem dpp_copy {a b : ℕ} (ha : dpp_ok a) (hb : dpp_ok b) (hab : a ≠ b) :
    ExecLe (copyVia a b 11) (dpp_S W O Q E s)
      (.norm (dpp_S W O Q E (dpp_set s b (dpp_rg s b + dpp_rg s a)))) (5 * dpp_rg s a + 4) :=
  (ex_copy_reg ha.ge hb.ge hab ha.ne11 hb.ne11 _ _ (dpp_rg11 s)).cast
    (by unfold dpp_S; rw [dpp_upd hb]) le_rfl

theorem dpp_drain {r : ℕ} (h : dpp_ok r) :
    ExecLe (drain r) (dpp_S W O Q E s) (.norm (dpp_S W O Q E (dpp_set s r 0)))
      (2 * dpp_rg s r + 2) :=
  (ex_drain_reg h.ge _ _).cast (by unfold dpp_S; rw [dpp_upd h]) le_rfl

end Reg

/-! ## Printing -/

/-- `c` prints `out` within `T` steps, leaving everything else unchanged. -/
def dpp_Em (c : Cmd) (s : dpp_R) (out : List SatSym) (T : ℕ) : Prop :=
  ∀ W O Q E, ExecLe c (dpp_S W O Q E s) (.norm (dpp_S W O Q (E ++ out) s)) T

theorem dpp_Em.seq {c d : Cmd} {s : dpp_R} {o₁ o₂ : List SatSym} {T₁ T₂ : ℕ}
    (h1 : dpp_Em c s o₁ T₁) (h2 : dpp_Em d s o₂ T₂) :
    dpp_Em (.seq c d) s (o₁ ++ o₂) (T₁ + T₂) := fun W O Q E =>
  ((h1 W O Q E).seq_norm (h2 W O Q (E ++ o₁))).cast (by rw [List.append_assoc]) le_rfl

theorem dpp_Em.cast {c : Cmd} {s : dpp_R} {o o' : List SatSym} {T T' : ℕ} (h : dpp_Em c s o T)
    (ho : o = o') (hT : T ≤ T') : dpp_Em c s o' T' := fun W O Q E =>
  (h W O Q E).cast (by rw [ho]) hT

theorem dpp_em_emL (L : List SatSym) (s : dpp_R) : dpp_Em (emL L) s L (2 * L.length + 1) :=
  fun _ _ _ E => ex_emL L E _

/-- Print `v r` zeros. -/
def dpp_zs (r : ℕ) : Cmd := .seq (copyVia r 7 11) Color.zLoop

theorem dpp_em_zs {r : ℕ} (h : dpp_ok r) (s : dpp_R) :
    dpp_Em (dpp_zs r) s (List.replicate (dpp_rg s r) zero) (9 * dpp_rg s r + 6) := by
  intro W O Q E
  have h1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := r) (b := 7) h.ge (by norm_num) h.ne7
    h.ne11 (by norm_num) (rv E) (dpp_rg s) (dpp_rg11 s)
  have h2 := Color.ex_zLoop W O Q (dpp_rg s r) E
    (update (dpp_rg s) 7 (dpp_rg s 7 + dpp_rg s r)) (by simp)
  refine (h1.seq_norm h2).cast ?_ (by omega)
  rw [update_idem, update_eq_self_iff.2 (dpp_rg7 s)]; rfl

/-- Print `2 v r` zeros. -/
def dpp_z2 (r : ℕ) : Cmd := .seq (dpp_zs r) (dpp_zs r)

theorem dpp_em_z2 {r : ℕ} (h : dpp_ok r) (s : dpp_R) :
    dpp_Em (dpp_z2 r) s (List.replicate (2 * dpp_rg s r) zero) (18 * dpp_rg s r + 12) :=
  ((dpp_em_zs h s).seq (dpp_em_zs h s)).cast (by rw [two_mul, List.replicate_add]) (by omega)

/-! ## Zero tests -/

/-- Run `c₁` if register `r` is `0`, else `c₂`. -/
def dpp_ifz (r : ℕ) (c₁ c₂ : Cmd) : Cmd := .pop r c₁ .skip (.seq (.push r true) c₂)

theorem dpp_em_ifz {r : ℕ} (h : dpp_ok r) {c₁ c₂ : Cmd} {s : dpp_R} {o₁ o₂ : List SatSym}
    {T : ℕ} (h1 : dpp_Em c₁ s o₁ T) (h2 : dpp_Em c₂ s o₂ T) :
    dpp_Em (dpp_ifz r c₁ c₂) s (if dpp_rg s r = 0 then o₁ else o₂) (T + 2) := by
  intro W O Q E
  rcases hs : dpp_rg s r with _ | n
  · exact (ExecLe.pop_nil (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs]; rfl) (h1 W O Q E)).cast
      (by simp) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs, List.replicate_succ]) ?_
    rw [if_pos rfl, dpp_updS _ _ _ _ _ h]
    have p := dpp_push W O Q E (dpp_set s r n) h
    rw [dpp_set_set h, dpp_rg_set h, ← hs, dpp_set_self h] at p
    exact (p.seq_norm (h2 W O Q E)).cast (by simp) (by omega)

/-! ## Class dispatch on `Kc` -/

/-- The class of a counter value. -/
def dpp_cl (n : ℕ) : ℕ := min n 4

def dpp_p16 : ℕ → Cmd
  | 0 => .skip
  | n + 1 => .seq (.push 16 true) (dpp_p16 n)

/-- The dispatch after `m` pops (`k` more allowed). -/
def dpp_cg (f : ℕ → Cmd) : ℕ → ℕ → Cmd
  | m, 0 => .seq (dpp_p16 m) (f m)
  | m, k + 1 => .pop 16 (.seq (dpp_p16 m) (f m)) .skip (dpp_cg f (m + 1) k)

/-- Run `f (dpp_cl Kc)` (with `Kc` restored). -/
def dpp_cls (f : ℕ → Cmd) : Cmd := dpp_cg f 0 4

theorem dpp_ex_p16 (W O Q : Str) (E : List SatSym) : ∀ (n : ℕ) (s : dpp_R),
    ExecLe (dpp_p16 n) (dpp_S W O Q E s) (.norm (dpp_S W O Q E {s with Kc := s.Kc + n})) (n + 1)
  | 0, s => (ExecLe.skip _).cast (by simp) le_rfl
  | n + 1, s => by
    have p := (dpp_push W O Q E s dpp_ok16).seq_norm (dpp_ex_p16 W O Q E n _)
    refine p.cast ?_ (by omega)
    simp only [dpp_rg16, dpp_set16, Nat.add_assoc, Nat.add_comm 1 n]

theorem dpp_ex_cg (f : ℕ → Cmd) (W O Q : Str) (E : List SatSym) (s : dpp_R) (r : Res) (B : ℕ) :
    ∀ (k m n : ℕ), s.Kc = n + m → ExecLe (f (min s.Kc (m + k))) (dpp_S W O Q E s) r B →
    ExecLe (dpp_cg f m k) (dpp_S W O Q E {s with Kc := n}) r (B + 2 * k + m + 2)
  | 0, m, n, hn, h => by
    have p := dpp_ex_p16 W O Q E m {s with Kc := n}
    have e2 : ({ ({s with Kc := n} : dpp_R) with Kc := n + m } : dpp_R) = s := by
      cases s; simp_all
    rw [e2] at p
    rw [show min s.Kc (m + 0) = m by omega] at h
    exact (p.seq_norm h).cast rfl (by omega)
  | k + 1, m, 0, hn, h => by
    have p := dpp_ex_p16 W O Q E m {s with Kc := 0}
    have e2 : ({ ({s with Kc := 0} : dpp_R) with Kc := 0 + m } : dpp_R) = s := by
      cases s; simp_all
    rw [e2] at p
    rw [show min s.Kc (m + (k + 1)) = m by omega] at h
    exact (ExecLe.pop_nil (by simp [dpp_S, st2_reg]) (p.seq_norm h)).cast rfl (by omega)
  | k + 1, m, n + 1, hn, h => by
    refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by simp [dpp_S, st2_reg, List.replicate_succ]) ?_
    rw [if_pos rfl, dpp_updS _ _ _ _ _ dpp_ok16]
    have ih := dpp_ex_cg f W O Q E s r B k (m + 1) n (by omega)
      (by rw [show m + 1 + k = m + (k + 1) by omega]; exact h)
    exact ih.cast (by simp) (by omega)

theorem dpp_ex_cls (f : ℕ → Cmd) (W O Q : Str) (E : List SatSym) (s : dpp_R) (r : Res) (B : ℕ)
    (h : ExecLe (f (dpp_cl s.Kc)) (dpp_S W O Q E s) r B) :
    ExecLe (dpp_cls f) (dpp_S W O Q E s) r (B + 10) := by
  have := dpp_ex_cg f W O Q E s r B 4 0 s.Kc (by omega) h
  have e : ({s with Kc := s.Kc} : dpp_R) = s := rfl
  rw [e] at this
  exact this.cast rfl (by omega)

/-! ## Counter loops -/

/-- Output of `n` iterations of a state-dependent loop body (with the counter `r` set to the
remaining count before each body). -/
def dpp_ro (r : ℕ) (o : dpp_R → List SatSym) (nx : dpp_R → dpp_R) : ℕ → dpp_R → List SatSym
  | 0, _ => []
  | n + 1, st => o (dpp_set st r n) ++ dpp_ro r o nx n (nx (dpp_set st r n))

/-- Final state of `n` iterations. -/
def dpp_rn (r : ℕ) (nx : dpp_R → dpp_R) : ℕ → dpp_R → dpp_R
  | 0, st => st
  | n + 1, st => dpp_rn r nx n (nx (dpp_set st r n))

/-- A counter loop over register `r` with a state-dependent body. -/
theorem dpp_repS {r : ℕ} (h : dpp_ok r) {c : Cmd} (o : dpp_R → List SatSym)
    (nx : dpp_R → dpp_R) (P : ℕ → dpp_R → Prop) (B : ℕ) (W O Q : Str)
    (hb : ∀ n st, P (n + 1) st → dpp_rg st r = n + 1 →
      P n (nx (dpp_set st r n)) ∧ dpp_rg (nx (dpp_set st r n)) r = n ∧ ∀ E,
      ExecLe c (dpp_S W O Q E (dpp_set st r n))
        (.norm (dpp_S W O Q (E ++ o (dpp_set st r n)) (nx (dpp_set st r n)))) B) :
    ∀ (n : ℕ) (E : List SatSym) (st : dpp_R), dpp_rg st r = n → P n st →
    ExecLe (.loop (.pop r .brk c c)) (dpp_S W O Q E st)
      (.norm (dpp_S W O Q (E ++ dpp_ro r o nx n st) (dpp_rn r nx n st))) (n * (B + 1) + 2)
  | 0, E, st, hs, _ => (hg_cend (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs]; rfl)).cast
      (by simp [dpp_ro, dpp_rn]) (by simp)
  | n + 1, E, st, hs, hP => by
    obtain ⟨h1, h2, h3⟩ := hb n st hP hs
    have ih := dpp_repS h o nx P B W O Q hb n (E ++ o (dpp_set st r n)) _ h2 h1
    refine (hg_cstep (n := n) (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs])
      (by rw [dpp_updS _ _ _ _ _ h]; exact h3 E) ih).cast ?_ ?_
    · simp [dpp_ro, dpp_rn, List.append_assoc]
    · nlinarith

/-- A counter loop over register `r` whose body prints a constant `o`. -/
theorem dpp_rep {r : ℕ} (h : dpp_ok r) {c : Cmd} {o : List SatSym} {B : ℕ} (W O Q : Str) :
    ∀ (n : ℕ) (E : List SatSym) (s : dpp_R), dpp_rg s r = n →
    (∀ k, dpp_Em c (dpp_set s r k) o B) →
    ExecLe (.loop (.pop r .brk c c)) (dpp_S W O Q E s)
      (.norm (dpp_S W O Q (E ++ (List.replicate n o).flatten) (dpp_set s r 0))) (n * (B + 1) + 2)
  | 0, E, s, hs, _ => (hg_cend (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs]; rfl)).cast
      (by simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
          rw [← hs, dpp_set_self h]) (by simp)
  | n + 1, E, s, hs, hc => by
    have hb := hc n W O Q E
    have ih := dpp_rep h W O Q n (E ++ o) (dpp_set s r n) (dpp_rg_set h s n)
      (fun k => by rw [dpp_set_set h]; exact hc k)
    refine (hg_cstep (n := n) (by rw [dpp_Sreg _ _ _ _ _ h.ge, hs])
      (by rw [dpp_updS _ _ _ _ _ h]; exact hb) ih).cast ?_ ?_
    · rw [dpp_set_set h]; simp [List.replicate_succ, List.append_assoc]
    · nlinarith

/-! ## Scans -/

/-- Output of a scan. -/
def dpp_out (o : SatSym → dpp_R → List SatSym) (nx : SatSym → dpp_R → dpp_R) :
    dpp_R → List SatSym → List SatSym
  | _, [] => []
  | st, a :: c => o a st ++ dpp_out o nx (nx a st) c

/-- Final state of a scan. -/
def dpp_nx (nx : SatSym → dpp_R → dpp_R) : dpp_R → List SatSym → dpp_R
  | st, [] => st
  | st, a :: c => dpp_nx nx (nx a st) c

theorem dpp_scan3 (f : SatSym → Cmd) (hf : f sep = .brk) (o : SatSym → dpp_R → List SatSym)
    (nx : SatSym → dpp_R → dpp_R) (P : ℕ → dpp_R → Prop) (B : ℕ) (W Q : Str)
    (hb : ∀ a, a ≠ sep → ∀ n st, P (n + 1) st → P n (nx a st) ∧ ∀ O E,
      ExecLe (f a) (dpp_S W O Q E st) (.norm (dpp_S W O Q (E ++ o a st) (nx a st))) B) :
    ∀ (c : List SatSym), sep ∉ c → ∀ (rest E : List SatSym) (st : dpp_R), P c.length st →
    ExecLe (.loop (disp 3 f)) (dpp_S W ((c ++ sep :: rest).flatMap ic) Q E st)
      (.norm (dpp_S W (rest.flatMap ic) Q (E ++ dpp_out o nx st c) (dpp_nx nx st c)))
      (c.length * (B + 2) + 3)
  | [], _, rest, E, st, _ => by
    have h := ex_disp (k := 3) (f := f) (s := sep) (Q' := rest.flatMap ic)
      (σ := dpp_S W (([] ++ sep :: rest).flatMap ic) Q E st) (by simp)
      (by rw [hf]; exact ExecLe.brk _)
    refine (ExecLe.loop_brk h).cast ?_ (by simp)
    rw [dpp_updS3]; simp [dpp_out, dpp_nx]
  | a :: c, hc, rest, E, st, hP => by
    have ha : a ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hc' : sep ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
    obtain ⟨hP', h1⟩ := hb a ha c.length st hP
    have hd := ex_disp (k := 3) (f := f) (s := a) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := dpp_S W ((a :: c ++ sep :: rest).flatMap ic) Q E st) (by simp)
      (by rw [dpp_updS3]; exact h1 _ E)
    have ih := dpp_scan3 f hf o nx P B W Q hb c hc' rest (E ++ o a st) (nx a st) hP'
    refine (ExecLe.loop_norm hd ih).cast ?_ ?_
    · simp [dpp_out, dpp_nx, List.append_assoc]
    · simp only [List.length_cons]; nlinarith

theorem dpp_scan4 (f : SatSym → Cmd) (hf : f sep = .brk) (o : SatSym → dpp_R → List SatSym)
    (nx : SatSym → dpp_R → dpp_R) (P : ℕ → dpp_R → Prop) (B : ℕ) (W O : Str)
    (hb : ∀ a, a ≠ sep → ∀ n st, P (n + 1) st → P n (nx a st) ∧ ∀ Q E,
      ExecLe (f a) (dpp_S W O Q E st) (.norm (dpp_S W O Q (E ++ o a st) (nx a st))) B) :
    ∀ (c : List SatSym), sep ∉ c → ∀ (rest E : List SatSym) (st : dpp_R), P c.length st →
    ExecLe (.loop (disp 4 f)) (dpp_S W O ((c ++ sep :: rest).flatMap ic) E st)
      (.norm (dpp_S W O (rest.flatMap ic) (E ++ dpp_out o nx st c) (dpp_nx nx st c)))
      (c.length * (B + 2) + 3)
  | [], _, rest, E, st, _ => by
    have h := ex_disp (k := 4) (f := f) (s := sep) (Q' := rest.flatMap ic)
      (σ := dpp_S W O (([] ++ sep :: rest).flatMap ic) E st) (by simp)
      (by rw [hf]; exact ExecLe.brk _)
    refine (ExecLe.loop_brk h).cast ?_ (by simp)
    rw [dpp_updS4]; simp [dpp_out, dpp_nx]
  | a :: c, hc, rest, E, st, hP => by
    have ha : a ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hc' : sep ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
    obtain ⟨hP', h1⟩ := hb a ha c.length st hP
    have hd := ex_disp (k := 4) (f := f) (s := a) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := dpp_S W O ((a :: c ++ sep :: rest).flatMap ic) E st) (by simp)
      (by rw [dpp_updS4]; exact h1 _ E)
    have ih := dpp_scan4 f hf o nx P B W O hb c hc' rest (E ++ o a st) (nx a st) hP'
    refine (ExecLe.loop_norm hd ih).cast ?_ ?_
    · simp [dpp_out, dpp_nx, List.append_assoc]
    · simp only [List.length_cons]; nlinarith

/-- Code of rows (with separators). -/
def dpp_code (cs : List (List SatSym)) : Str := (cs.flatMap (· ++ [sep])).flatMap ic

theorem dpp_code_cons (c : List SatSym) (cs : List (List SatSym)) :
    dpp_code (c :: cs) = (c ++ sep :: cs.flatMap (· ++ [sep])).flatMap ic := by
  simp [dpp_code]

end Pnp.Karp.DisjPaths
