import Pnp.Karp.TwoFlow
import Pnp.Karp.HamGen

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 1: registers and loops

Layout `st2` of `Pnp/Karp/CliqueGen.lean`: stack `1` the output, `2` the code `W` of `trunc w`,
`4` a copy of `W` read clause by clause.  Unary registers (`tcp_rg`):
`5 ↦ L`, `6 ↦ M`, `7 ↦ N`, `8 ↦ X1`, `9 ↦ X2`, `10 ↦ F`, `12 ↦ RC`, `13 ↦ U`, `14 ↦ JC`, `15 ↦ KC`, `16 ↦ J1`, `17 ↦ CC`, `18 ↦ ZZ`, `19 ↦ T`, `20 ↦ G`;
`11` is the copy temporary.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Registers and states -/

/-- The register values. -/
structure tcp_R where
  L : ℕ
  M : ℕ
  N : ℕ
  X1 : ℕ
  X2 : ℕ
  F : ℕ
  RC : ℕ
  U : ℕ
  JC : ℕ
  KC : ℕ
  J1 : ℕ
  CC : ℕ
  ZZ : ℕ
  T : ℕ
  G : ℕ

/-- The register function. -/
def tcp_rg (s : tcp_R) : ℕ → ℕ := fun r =>
  if r = 5 then s.L else
  if r = 6 then s.M else
  if r = 7 then s.N else
  if r = 8 then s.X1 else
  if r = 9 then s.X2 else
  if r = 10 then s.F else
  if r = 12 then s.RC else
  if r = 13 then s.U else
  if r = 14 then s.JC else
  if r = 15 then s.KC else
  if r = 16 then s.J1 else
  if r = 17 then s.CC else
  if r = 18 then s.ZZ else
  if r = 19 then s.T else
  if r = 20 then s.G else 0

/-- Setting one register. -/
def tcp_set (s : tcp_R) (r n : ℕ) : tcp_R :=
  if r = 5 then {s with L := n} else
  if r = 6 then {s with M := n} else
  if r = 7 then {s with N := n} else
  if r = 8 then {s with X1 := n} else
  if r = 9 then {s with X2 := n} else
  if r = 10 then {s with F := n} else
  if r = 12 then {s with RC := n} else
  if r = 13 then {s with U := n} else
  if r = 14 then {s with JC := n} else
  if r = 15 then {s with KC := n} else
  if r = 16 then {s with J1 := n} else
  if r = 17 then {s with CC := n} else
  if r = 18 then {s with ZZ := n} else
  if r = 19 then {s with T := n} else
  if r = 20 then {s with G := n} else s

/-- The used registers. -/
def tcp_ok (r : ℕ) : Prop :=
  r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20

section RG
variable (s : tcp_R) (n : ℕ)
@[simp] theorem tcp_rg5 : tcp_rg s 5 = s.L := by simp [tcp_rg]
@[simp] theorem tcp_rg6 : tcp_rg s 6 = s.M := by simp [tcp_rg]
@[simp] theorem tcp_rg7 : tcp_rg s 7 = s.N := by simp [tcp_rg]
@[simp] theorem tcp_rg8 : tcp_rg s 8 = s.X1 := by simp [tcp_rg]
@[simp] theorem tcp_rg9 : tcp_rg s 9 = s.X2 := by simp [tcp_rg]
@[simp] theorem tcp_rg10 : tcp_rg s 10 = s.F := by simp [tcp_rg]
@[simp] theorem tcp_rg12 : tcp_rg s 12 = s.RC := by simp [tcp_rg]
@[simp] theorem tcp_rg13 : tcp_rg s 13 = s.U := by simp [tcp_rg]
@[simp] theorem tcp_rg14 : tcp_rg s 14 = s.JC := by simp [tcp_rg]
@[simp] theorem tcp_rg15 : tcp_rg s 15 = s.KC := by simp [tcp_rg]
@[simp] theorem tcp_rg16 : tcp_rg s 16 = s.J1 := by simp [tcp_rg]
@[simp] theorem tcp_rg17 : tcp_rg s 17 = s.CC := by simp [tcp_rg]
@[simp] theorem tcp_rg18 : tcp_rg s 18 = s.ZZ := by simp [tcp_rg]
@[simp] theorem tcp_rg19 : tcp_rg s 19 = s.T := by simp [tcp_rg]
@[simp] theorem tcp_rg20 : tcp_rg s 20 = s.G := by simp [tcp_rg]
@[simp] theorem tcp_rg11 : tcp_rg s 11 = 0 := by simp [tcp_rg]

@[simp] theorem tcp_set5 : tcp_set s 5 n = {s with L := n} := by simp [tcp_set]
@[simp] theorem tcp_set6 : tcp_set s 6 n = {s with M := n} := by simp [tcp_set]
@[simp] theorem tcp_set7 : tcp_set s 7 n = {s with N := n} := by simp [tcp_set]
@[simp] theorem tcp_set8 : tcp_set s 8 n = {s with X1 := n} := by simp [tcp_set]
@[simp] theorem tcp_set9 : tcp_set s 9 n = {s with X2 := n} := by simp [tcp_set]
@[simp] theorem tcp_set10 : tcp_set s 10 n = {s with F := n} := by simp [tcp_set]
@[simp] theorem tcp_set12 : tcp_set s 12 n = {s with RC := n} := by simp [tcp_set]
@[simp] theorem tcp_set13 : tcp_set s 13 n = {s with U := n} := by simp [tcp_set]
@[simp] theorem tcp_set14 : tcp_set s 14 n = {s with JC := n} := by simp [tcp_set]
@[simp] theorem tcp_set15 : tcp_set s 15 n = {s with KC := n} := by simp [tcp_set]
@[simp] theorem tcp_set16 : tcp_set s 16 n = {s with J1 := n} := by simp [tcp_set]
@[simp] theorem tcp_set17 : tcp_set s 17 n = {s with CC := n} := by simp [tcp_set]
@[simp] theorem tcp_set18 : tcp_set s 18 n = {s with ZZ := n} := by simp [tcp_set]
@[simp] theorem tcp_set19 : tcp_set s 19 n = {s with T := n} := by simp [tcp_set]
@[simp] theorem tcp_set20 : tcp_set s 20 n = {s with G := n} := by simp [tcp_set]
end RG

theorem tcp_ok.ge {r : ℕ} (h : tcp_ok r) : 5 ≤ r := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
theorem tcp_ok.ne11 {r : ℕ} (h : tcp_ok r) : r ≠ 11 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

theorem tcp_upd {r : ℕ} (h : tcp_ok r) (s : tcp_R) (n : ℕ) :
    update (tcp_rg s) r n = tcp_rg (tcp_set s r n) := by
  funext i
  by_cases hi : i = r
  · subst hi; rw [update_self]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [update_of_ne hi]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tcp_set5, tcp_set6, tcp_set7, tcp_set8, tcp_set9, tcp_set10, tcp_set12, tcp_set13, tcp_set14, tcp_set15, tcp_set16, tcp_set17, tcp_set18, tcp_set19, tcp_set20] <;> simp [tcp_rg, hi]

theorem tcp_set_set {r : ℕ} (h : tcp_ok r) (s : tcp_R) (n k : ℕ) :
    tcp_set (tcp_set s r n) r k = tcp_set s r k := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem tcp_set_self {r : ℕ} (h : tcp_ok r) (s : tcp_R) : tcp_set s r (tcp_rg s r) = s := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem tcp_rg_set {r : ℕ} (h : tcp_ok r) (s : tcp_R) (n : ℕ) : tcp_rg (tcp_set s r n) r = n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem tcp_ok5 : tcp_ok 5 := by unfold tcp_ok; omega
theorem tcp_ok6 : tcp_ok 6 := by unfold tcp_ok; omega
theorem tcp_ok7 : tcp_ok 7 := by unfold tcp_ok; omega
theorem tcp_ok8 : tcp_ok 8 := by unfold tcp_ok; omega
theorem tcp_ok9 : tcp_ok 9 := by unfold tcp_ok; omega
theorem tcp_ok10 : tcp_ok 10 := by unfold tcp_ok; omega
theorem tcp_ok12 : tcp_ok 12 := by unfold tcp_ok; omega
theorem tcp_ok13 : tcp_ok 13 := by unfold tcp_ok; omega
theorem tcp_ok14 : tcp_ok 14 := by unfold tcp_ok; omega
theorem tcp_ok15 : tcp_ok 15 := by unfold tcp_ok; omega
theorem tcp_ok16 : tcp_ok 16 := by unfold tcp_ok; omega
theorem tcp_ok17 : tcp_ok 17 := by unfold tcp_ok; omega
theorem tcp_ok18 : tcp_ok 18 := by unfold tcp_ok; omega
theorem tcp_ok19 : tcp_ok 19 := by unfold tcp_ok; omega
theorem tcp_ok20 : tcp_ok 20 := by unfold tcp_ok; omega

/-- The states. -/
def tcp_S (W O Q : Str) (E : List SatSym) (s : tcp_R) : ℕ → Str := st2 W O Q (rv E) (tcp_rg s)

section S
variable (W O Q : Str) (E : List SatSym) (s : tcp_R)
@[simp] theorem tcp_S1 : tcp_S W O Q E s 1 = rv E := rfl
@[simp] theorem tcp_S2 : tcp_S W O Q E s 2 = W := rfl
@[simp] theorem tcp_S3 : tcp_S W O Q E s 3 = O := rfl
@[simp] theorem tcp_S4 : tcp_S W O Q E s 4 = Q := rfl

theorem tcp_Sreg {r : ℕ} (hr : 5 ≤ r) : tcp_S W O Q E s r = List.replicate (tcp_rg s r) true :=
  st2_reg hr

theorem tcp_updS3 (O' : Str) : update (tcp_S W O Q E s) 3 O' = tcp_S W O' Q E s := upd2_3 O'
theorem tcp_updS4 (Q' : Str) : update (tcp_S W O Q E s) 4 Q' = tcp_S W O Q' E s := upd2_4 Q'

theorem tcp_updS {r : ℕ} (h : tcp_ok r) (n : ℕ) :
    update (tcp_S W O Q E s) r (List.replicate n true) = tcp_S W O Q E (tcp_set s r n) := by
  unfold tcp_S; rw [upd2_reg h.ge, tcp_upd h]
end S

/-! ## Register steps -/

section Reg
variable (W O Q : Str) (E : List SatSym) (s : tcp_R)

theorem tcp_push {r : ℕ} (h : tcp_ok r) :
    ExecLe (.push r true) (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E (tcp_set s r (tcp_rg s r + 1)))) 1 :=
  (ex_push_reg h.ge _ _).cast (by unfold tcp_S; rw [tcp_upd h]) le_rfl

theorem tcp_copy {a b : ℕ} (ha : tcp_ok a) (hb : tcp_ok b) (hab : a ≠ b) :
    ExecLe (copyVia a b 11) (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E (tcp_set s b (tcp_rg s b + tcp_rg s a)))) (5 * tcp_rg s a + 4) :=
  (ex_copy_reg ha.ge hb.ge hab ha.ne11 hb.ne11 _ _ (tcp_rg11 s)).cast
    (by unfold tcp_S; rw [tcp_upd hb]) le_rfl

theorem tcp_drain {r : ℕ} (h : tcp_ok r) :
    ExecLe (drain r) (tcp_S W O Q E s) (.norm (tcp_S W O Q E (tcp_set s r 0)))
      (2 * tcp_rg s r + 2) :=
  (ex_drain_reg h.ge _ _).cast (by unfold tcp_S; rw [tcp_upd h]) le_rfl

theorem tcp_emL (L : List SatSym) :
    ExecLe (emL L) (tcp_S W O Q E s) (.norm (tcp_S W O Q (E ++ L) s)) (2 * L.length + 1) :=
  ex_emL L E _

theorem tcp_copyW (hQ : Q = []) :
    ExecLe (copyVia 2 4 11) (tcp_S W O Q E s) (.norm (tcp_S W O W E s)) (5 * W.length + 4) := by
  subst hQ; exact ex_copyW _ _ (tcp_rg11 s)

end Reg

/-- Pushing `k` marks on register `r`. -/
def tcp_pushN (r : ℕ) : ℕ → Cmd
  | 0 => .skip
  | k + 1 => .seq (.push r true) (tcp_pushN r k)

theorem tcp_ex_pushN {r : ℕ} (h : tcp_ok r) (W O Q : Str) (E : List SatSym) :
    ∀ (k : ℕ) (s : tcp_R), ExecLe (tcp_pushN r k) (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E (tcp_set s r (tcp_rg s r + k)))) (k + 1)
  | 0, s => (ExecLe.skip _).cast (by rw [Nat.add_zero, tcp_set_self h]) le_rfl
  | k + 1, s => by
    have p := (tcp_push W O Q E s h).seq_norm (tcp_ex_pushN h W O Q E k _)
    refine p.cast ?_ (by omega)
    rw [tcp_set_set h, tcp_rg_set h, Nat.add_assoc, Nat.add_comm 1 k]

/-! ## Counter loops -/

/-- A counter loop over register `r`, iteration `i` (counter `n - 1 - i` during the body)
going from state `S i` (stack `4`: `Q i`) to `S (i + 1)` and printing `f i`. -/
theorem tcp_loop {r : ℕ} (h : tcp_ok r) {c : Cmd} (S : ℕ → tcp_R) (Q : ℕ → Str)
    (f : ℕ → List SatSym) (B : ℕ) (W O : Str) (n : ℕ)
    (hb : ∀ i < n, ∀ E, ExecLe c (tcp_S W O (Q i) E (tcp_set (S i) r (n - 1 - i)))
      (.norm (tcp_S W O (Q (i + 1)) (E ++ f i) (tcp_set (S (i + 1)) r (n - 1 - i)))) B) :
    ∀ m ≤ n, ∀ E, ExecLe (.loop (.pop r .brk c c))
      (tcp_S W O (Q (n - m)) E (tcp_set (S (n - m)) r m))
      (.norm (tcp_S W O (Q n) (E ++ (List.range' (n - m) m).flatMap f) (tcp_set (S n) r 0)))
      (m * (B + 1) + 2)
  | 0, _, E => (hg_cend (by rw [tcp_Sreg _ _ _ _ _ h.ge, tcp_rg_set h]; rfl)).cast
      (by simp) (by simp)
  | m + 1, hm, E => by
    have hi : n - (m + 1) < n := by omega
    have e1 : n - 1 - (n - (m + 1)) = m := by omega
    have p := hb (n - (m + 1)) hi E
    rw [e1] at p
    have e2 : n - (m + 1) + 1 = n - m := by omega
    rw [e2] at p
    have ih := tcp_loop h S Q f B W O n hb m (by omega) (E ++ f (n - (m + 1)))
    refine (hg_cstep (n := m) (by rw [tcp_Sreg _ _ _ _ _ h.ge, tcp_rg_set h])
      (by rw [tcp_updS _ _ _ _ _ h, tcp_set_set h]; exact p) ih).cast ?_ ?_
    · rw [List.range'_succ, List.flatMap_cons, List.append_assoc, e2]
    · nlinarith

/-- The counter loop from `0` to `n`. -/
theorem tcp_loop0 {r : ℕ} (h : tcp_ok r) {c : Cmd} (S : ℕ → tcp_R) (Q : ℕ → Str)
    (f : ℕ → List SatSym) (B : ℕ) (W O : Str) (n : ℕ)
    (hb : ∀ i < n, ∀ E, ExecLe c (tcp_S W O (Q i) E (tcp_set (S i) r (n - 1 - i)))
      (.norm (tcp_S W O (Q (i + 1)) (E ++ f i) (tcp_set (S (i + 1)) r (n - 1 - i)))) B)
    (E : List SatSym) : ExecLe (.loop (.pop r .brk c c)) (tcp_S W O (Q 0) E (tcp_set (S 0) r n))
      (.norm (tcp_S W O (Q n) (E ++ (List.range n).flatMap f) (tcp_set (S n) r 0)))
      (n * (B + 1) + 2) := by
  have := tcp_loop h S Q f B W O n hb n le_rfl E
  rwa [Nat.sub_self, ← List.range_eq_range'] at this

/-- Code of rows (with separators). -/
def tcp_code (cs : List (List SatSym)) : Str := (cs.flatMap (· ++ [sep])).flatMap ic

theorem tcp_code_cons (c : List SatSym) (cs : List (List SatSym)) :
    tcp_code (c :: cs) = (c ++ sep :: cs.flatMap (· ++ [sep])).flatMap ic := by
  simp [tcp_code]

end Pnp.Karp.TwoFlow
