import Pnp.Karp.PathForb
import Pnp.Karp.HamGen

/-!
# The PATH WITH FORBIDDEN PAIRS reduction program, part 1: registers, primitives, scans

Layout `st2` of `Pnp/Karp/CliqueGen.lean`: stack `1` the output, `2` the code `W` of `trunc w`,
`3` / `4` the rest of `trunc w` for the outer / inner scans.  Unary registers (`pfp_rg`):
`5 ↦ L`, `6 ↦ M`, `8 ↦ C` (clauses left, outer), `9 ↦ A` (offset), `10 ↦ D` (padding, outer),
`12 ↦ J` (position, outer), `13 ↦ C2` (clauses left, inner), `14 ↦ X` (position test, inner),
`15 ↦ D2` (padding, inner); `7` is the countdown of `Color.zLoop`, `11` the copy temporary.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Registers and states -/

/-- The register values. -/
structure pfp_R where
  L : ℕ
  M : ℕ
  C : ℕ
  A : ℕ
  D : ℕ
  J : ℕ
  C2 : ℕ
  X : ℕ
  D2 : ℕ

/-- The register function. -/
def pfp_rg (s : pfp_R) : ℕ → ℕ := fun r =>
  if r = 5 then s.L else if r = 6 then s.M else if r = 8 then s.C else if r = 9 then s.A else
  if r = 10 then s.D else if r = 12 then s.J else if r = 13 then s.C2 else if r = 14 then s.X
  else if r = 15 then s.D2 else 0

/-- Setting one register. -/
def pfp_set (s : pfp_R) (r n : ℕ) : pfp_R :=
  if r = 5 then {s with L := n} else if r = 6 then {s with M := n} else
  if r = 8 then {s with C := n} else if r = 9 then {s with A := n} else
  if r = 10 then {s with D := n} else if r = 12 then {s with J := n} else
  if r = 13 then {s with C2 := n} else if r = 14 then {s with X := n} else
  if r = 15 then {s with D2 := n} else s

/-- The used registers. -/
def pfp_ok (r : ℕ) : Prop :=
  r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15

section RG
variable (s : pfp_R) (n : ℕ)
@[simp] theorem pfp_rg5 : pfp_rg s 5 = s.L := by simp [pfp_rg]
@[simp] theorem pfp_rg6 : pfp_rg s 6 = s.M := by simp [pfp_rg]
@[simp] theorem pfp_rg7 : pfp_rg s 7 = 0 := by simp [pfp_rg]
@[simp] theorem pfp_rg8 : pfp_rg s 8 = s.C := by simp [pfp_rg]
@[simp] theorem pfp_rg9 : pfp_rg s 9 = s.A := by simp [pfp_rg]
@[simp] theorem pfp_rg10 : pfp_rg s 10 = s.D := by simp [pfp_rg]
@[simp] theorem pfp_rg11 : pfp_rg s 11 = 0 := by simp [pfp_rg]
@[simp] theorem pfp_rg12 : pfp_rg s 12 = s.J := by simp [pfp_rg]
@[simp] theorem pfp_rg13 : pfp_rg s 13 = s.C2 := by simp [pfp_rg]
@[simp] theorem pfp_rg14 : pfp_rg s 14 = s.X := by simp [pfp_rg]
@[simp] theorem pfp_rg15 : pfp_rg s 15 = s.D2 := by simp [pfp_rg]

@[simp] theorem pfp_set5 : pfp_set s 5 n = {s with L := n} := by simp [pfp_set]
@[simp] theorem pfp_set6 : pfp_set s 6 n = {s with M := n} := by simp [pfp_set]
@[simp] theorem pfp_set8 : pfp_set s 8 n = {s with C := n} := by simp [pfp_set]
@[simp] theorem pfp_set9 : pfp_set s 9 n = {s with A := n} := by simp [pfp_set]
@[simp] theorem pfp_set10 : pfp_set s 10 n = {s with D := n} := by simp [pfp_set]
@[simp] theorem pfp_set12 : pfp_set s 12 n = {s with J := n} := by simp [pfp_set]
@[simp] theorem pfp_set13 : pfp_set s 13 n = {s with C2 := n} := by simp [pfp_set]
@[simp] theorem pfp_set14 : pfp_set s 14 n = {s with X := n} := by simp [pfp_set]
@[simp] theorem pfp_set15 : pfp_set s 15 n = {s with D2 := n} := by simp [pfp_set]
end RG

theorem pfp_ok.ge {r : ℕ} (h : pfp_ok r) : 5 ≤ r := by
  rcases h with h | h | h | h | h | h | h | h | h <;> omega
theorem pfp_ok.ne7 {r : ℕ} (h : pfp_ok r) : r ≠ 7 := by
  rcases h with h | h | h | h | h | h | h | h | h <;> omega
theorem pfp_ok.ne11 {r : ℕ} (h : pfp_ok r) : r ≠ 11 := by
  rcases h with h | h | h | h | h | h | h | h | h <;> omega

theorem pfp_upd {r : ℕ} (h : pfp_ok r) (s : pfp_R) (n : ℕ) :
    update (pfp_rg s) r n = pfp_rg (pfp_set s r n) := by
  funext i
  by_cases hi : i = r
  · subst hi; rw [update_self]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [update_of_ne hi]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [pfp_set5, pfp_set6, pfp_set8, pfp_set9, pfp_set10, pfp_set12, pfp_set13,
        pfp_set14, pfp_set15] <;> simp [pfp_rg, hi]

theorem pfp_set_set {r : ℕ} (h : pfp_ok r) (s : pfp_R) (n k : ℕ) :
    pfp_set (pfp_set s r n) r k = pfp_set s r k := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem pfp_set_self {r : ℕ} (h : pfp_ok r) (s : pfp_R) : pfp_set s r (pfp_rg s r) = s := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem pfp_rg_set {r : ℕ} (h : pfp_ok r) (s : pfp_R) (n : ℕ) : pfp_rg (pfp_set s r n) r = n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The states. -/
def pfp_S (W O Q : Str) (E : List SatSym) (s : pfp_R) : ℕ → Str := st2 W O Q (rv E) (pfp_rg s)

section S
variable (W O Q : Str) (E : List SatSym) (s : pfp_R)
@[simp] theorem pfp_S1 : pfp_S W O Q E s 1 = rv E := rfl
@[simp] theorem pfp_S2 : pfp_S W O Q E s 2 = W := rfl
@[simp] theorem pfp_S3 : pfp_S W O Q E s 3 = O := rfl
@[simp] theorem pfp_S4 : pfp_S W O Q E s 4 = Q := rfl

theorem pfp_Sreg {r : ℕ} (hr : 5 ≤ r) : pfp_S W O Q E s r = List.replicate (pfp_rg s r) true :=
  st2_reg hr

theorem pfp_updS3 (O' : Str) : update (pfp_S W O Q E s) 3 O' = pfp_S W O' Q E s := upd2_3 O'
theorem pfp_updS4 (Q' : Str) : update (pfp_S W O Q E s) 4 Q' = pfp_S W O Q' E s := upd2_4 Q'

theorem pfp_updS {r : ℕ} (h : pfp_ok r) (n : ℕ) :
    update (pfp_S W O Q E s) r (List.replicate n true) = pfp_S W O Q E (pfp_set s r n) := by
  unfold pfp_S; rw [upd2_reg h.ge, pfp_upd h]
end S

/-! ## Register steps -/

section Reg
variable (W O Q : Str) (E : List SatSym) (s : pfp_R)

theorem pfp_push {r : ℕ} (h : pfp_ok r) :
    ExecLe (.push r true) (pfp_S W O Q E s)
      (.norm (pfp_S W O Q E (pfp_set s r (pfp_rg s r + 1)))) 1 :=
  (ex_push_reg h.ge _ _).cast (by unfold pfp_S; rw [pfp_upd h]) le_rfl

theorem pfp_dec {r : ℕ} (h : pfp_ok r) :
    ExecLe (hg_dec r) (pfp_S W O Q E s)
      (.norm (pfp_S W O Q E (pfp_set s r (pfp_rg s r - 1)))) 2 := by
  rcases hs : pfp_rg s r with _ | n
  · refine (ExecLe.pop_nil (by rw [pfp_Sreg _ _ _ _ _ h.ge, hs]; rfl) (ExecLe.skip _)).cast ?_
      le_rfl
    rw [Nat.zero_sub, ← hs, pfp_set_self h]
  · refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [pfp_Sreg _ _ _ _ _ h.ge, hs, List.replicate_succ]) ?_
    rw [if_pos rfl, pfp_updS _ _ _ _ _ h, Nat.add_sub_cancel]
    exact ExecLe.skip _

theorem pfp_copy {a b : ℕ} (ha : pfp_ok a) (hb : pfp_ok b) (hab : a ≠ b) :
    ExecLe (copyVia a b 11) (pfp_S W O Q E s)
      (.norm (pfp_S W O Q E (pfp_set s b (pfp_rg s b + pfp_rg s a)))) (5 * pfp_rg s a + 4) :=
  (ex_copy_reg ha.ge hb.ge hab ha.ne11 hb.ne11 _ _ (pfp_rg11 s)).cast
    (by unfold pfp_S; rw [pfp_upd hb]) le_rfl

theorem pfp_drain {r : ℕ} (h : pfp_ok r) :
    ExecLe (drain r) (pfp_S W O Q E s) (.norm (pfp_S W O Q E (pfp_set s r 0)))
      (2 * pfp_rg s r + 2) :=
  (ex_drain_reg h.ge _ _).cast (by unfold pfp_S; rw [pfp_upd h]) le_rfl

end Reg

/-! ## Printing -/

/-- `c` prints `out` within `T` steps, leaving everything else unchanged. -/
def pfp_Em (c : Cmd) (s : pfp_R) (out : List SatSym) (T : ℕ) : Prop :=
  ∀ W O Q E, ExecLe c (pfp_S W O Q E s) (.norm (pfp_S W O Q (E ++ out) s)) T

theorem pfp_Em.seq {c d : Cmd} {s : pfp_R} {o₁ o₂ : List SatSym} {T₁ T₂ : ℕ}
    (h1 : pfp_Em c s o₁ T₁) (h2 : pfp_Em d s o₂ T₂) :
    pfp_Em (.seq c d) s (o₁ ++ o₂) (T₁ + T₂) := fun W O Q E =>
  ((h1 W O Q E).seq_norm (h2 W O Q (E ++ o₁))).cast (by rw [List.append_assoc]) le_rfl

theorem pfp_Em.cast {c : Cmd} {s : pfp_R} {o o' : List SatSym} {T T' : ℕ} (h : pfp_Em c s o T)
    (ho : o = o') (hT : T ≤ T') : pfp_Em c s o' T' := fun W O Q E =>
  (h W O Q E).cast (by rw [ho]) hT

theorem pfp_em_emL (L : List SatSym) (s : pfp_R) : pfp_Em (emL L) s L (2 * L.length + 1) :=
  fun _ _ _ E => ex_emL L E _

/-- Print `v r` zeros. -/
def pfp_zs (r : ℕ) : Cmd := .seq (copyVia r 7 11) Color.zLoop

theorem pfp_em_zs {r : ℕ} (h : pfp_ok r) (s : pfp_R) :
    pfp_Em (pfp_zs r) s (List.replicate (pfp_rg s r) zero) (9 * pfp_rg s r + 6) := by
  intro W O Q E
  have h1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := r) (b := 7) h.ge (by norm_num) h.ne7
    h.ne11 (by norm_num) (rv E) (pfp_rg s) (pfp_rg11 s)
  have h2 := Color.ex_zLoop W O Q (pfp_rg s r) E
    (update (pfp_rg s) 7 (pfp_rg s 7 + pfp_rg s r)) (by simp)
  refine (h1.seq_norm h2).cast ?_ (by omega)
  rw [update_idem, update_eq_self_iff.2 (pfp_rg7 s)]; rfl

/-! ## Counter loops -/

/-- Repeat `c` (which prints `o`) `v r` times. -/
theorem pfp_rep {r : ℕ} (h : pfp_ok r) {c : Cmd} {o : List SatSym} {B : ℕ} (W O Q : Str) :
    ∀ (n : ℕ) (E : List SatSym) (s : pfp_R), pfp_rg s r = n →
    (∀ k, pfp_Em c (pfp_set s r k) o B) →
    ExecLe (.loop (.pop r .brk c c)) (pfp_S W O Q E s)
      (.norm (pfp_S W O Q (E ++ (List.replicate n o).flatten) (pfp_set s r 0))) (n * (B + 1) + 2)
  | 0, E, s, hs, _ => (hg_cend (by rw [pfp_Sreg _ _ _ _ _ h.ge, hs]; rfl)).cast
      (by simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
          rw [← hs, pfp_set_self h]) (by simp)
  | n + 1, E, s, hs, hc => by
    have hb := hc n W O Q E
    have ih := pfp_rep h W O Q n (E ++ o) (pfp_set s r n) (pfp_rg_set h s n)
      (fun k => by rw [pfp_set_set h]; exact hc k)
    refine (hg_cstep (n := n) (by rw [pfp_Sreg _ _ _ _ _ h.ge, hs])
      (by rw [pfp_updS _ _ _ _ _ h]; exact hb) ih).cast ?_ ?_
    · rw [pfp_set_set h]; simp [List.replicate_succ, List.append_assoc]
    · nlinarith

/-! ## Scans -/

/-- Output of a scan. -/
def pfp_out (o : SatSym → pfp_R → List SatSym) (nx : SatSym → pfp_R → pfp_R) :
    pfp_R → List SatSym → List SatSym
  | _, [] => []
  | st, a :: c => o a st ++ pfp_out o nx (nx a st) c

/-- Final state of a scan. -/
def pfp_nx (nx : SatSym → pfp_R → pfp_R) : pfp_R → List SatSym → pfp_R
  | st, [] => st
  | st, a :: c => pfp_nx nx (nx a st) c

theorem pfp_scan3 (f : SatSym → Cmd) (hf : f sep = .brk) (o : SatSym → pfp_R → List SatSym)
    (nx : SatSym → pfp_R → pfp_R) (P : ℕ → pfp_R → Prop) (B : ℕ) (W Q : Str)
    (hb : ∀ a, a ≠ sep → ∀ n st, P (n + 1) st → P n (nx a st) ∧ ∀ O E,
      ExecLe (f a) (pfp_S W O Q E st) (.norm (pfp_S W O Q (E ++ o a st) (nx a st))) B) :
    ∀ (c : List SatSym), sep ∉ c → ∀ (rest E : List SatSym) (st : pfp_R), P c.length st →
    ExecLe (.loop (disp 3 f)) (pfp_S W ((c ++ sep :: rest).flatMap ic) Q E st)
      (.norm (pfp_S W (rest.flatMap ic) Q (E ++ pfp_out o nx st c) (pfp_nx nx st c)))
      (c.length * (B + 2) + 3)
  | [], _, rest, E, st, _ => by
    have h := ex_disp (k := 3) (f := f) (s := sep) (Q' := rest.flatMap ic)
      (σ := pfp_S W (([] ++ sep :: rest).flatMap ic) Q E st) (by simp)
      (by rw [hf]; exact ExecLe.brk _)
    refine (ExecLe.loop_brk h).cast ?_ (by simp)
    rw [pfp_updS3]; simp [pfp_out, pfp_nx]
  | a :: c, hc, rest, E, st, hP => by
    have ha : a ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hc' : sep ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
    obtain ⟨hP', h1⟩ := hb a ha c.length st hP
    have hd := ex_disp (k := 3) (f := f) (s := a) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := pfp_S W ((a :: c ++ sep :: rest).flatMap ic) Q E st) (by simp)
      (by rw [pfp_updS3]; exact h1 _ E)
    have ih := pfp_scan3 f hf o nx P B W Q hb c hc' rest (E ++ o a st) (nx a st) hP'
    refine (ExecLe.loop_norm hd ih).cast ?_ ?_
    · simp [pfp_out, pfp_nx, List.append_assoc]
    · simp only [List.length_cons]; nlinarith

theorem pfp_scan4 (f : SatSym → Cmd) (hf : f sep = .brk) (o : SatSym → pfp_R → List SatSym)
    (nx : SatSym → pfp_R → pfp_R) (P : ℕ → pfp_R → Prop) (B : ℕ) (W O : Str)
    (hb : ∀ a, a ≠ sep → ∀ n st, P (n + 1) st → P n (nx a st) ∧ ∀ Q E,
      ExecLe (f a) (pfp_S W O Q E st) (.norm (pfp_S W O Q (E ++ o a st) (nx a st))) B) :
    ∀ (c : List SatSym), sep ∉ c → ∀ (rest E : List SatSym) (st : pfp_R), P c.length st →
    ExecLe (.loop (disp 4 f)) (pfp_S W O ((c ++ sep :: rest).flatMap ic) E st)
      (.norm (pfp_S W O (rest.flatMap ic) (E ++ pfp_out o nx st c) (pfp_nx nx st c)))
      (c.length * (B + 2) + 3)
  | [], _, rest, E, st, _ => by
    have h := ex_disp (k := 4) (f := f) (s := sep) (Q' := rest.flatMap ic)
      (σ := pfp_S W O (([] ++ sep :: rest).flatMap ic) E st) (by simp)
      (by rw [hf]; exact ExecLe.brk _)
    refine (ExecLe.loop_brk h).cast ?_ (by simp)
    rw [pfp_updS4]; simp [pfp_out, pfp_nx]
  | a :: c, hc, rest, E, st, hP => by
    have ha : a ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hc' : sep ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
    obtain ⟨hP', h1⟩ := hb a ha c.length st hP
    have hd := ex_disp (k := 4) (f := f) (s := a) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := pfp_S W O ((a :: c ++ sep :: rest).flatMap ic) E st) (by simp)
      (by rw [pfp_updS4]; exact h1 _ E)
    have ih := pfp_scan4 f hf o nx P B W O hb c hc' rest (E ++ o a st) (nx a st) hP'
    refine (ExecLe.loop_norm hd ih).cast ?_ ?_
    · simp [pfp_out, pfp_nx, List.append_assoc]
    · simp only [List.length_cons]; nlinarith

end Pnp.Karp.PathForb
