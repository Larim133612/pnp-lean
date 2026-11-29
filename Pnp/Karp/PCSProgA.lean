import Pnp.Karp.PCS
import Pnp.Karp.POKnapProgC

/-!
# PRECEDENCE CONSTRAINED SCHEDULING, the reduction program (part A): unary arithmetic

Generic loops on unary counters (lists of `true`):
* `pp_subL a b`: `b := b - |a|` (truncated), `a := []`;
* `pp_mulL a b c`: `c := c + |a| |b|`, `a := []`;
* `pp_triL a b c`: `c := c + Σ_{t < |a|} (|b| + t)`, `b := b + |a|`, `a := []`;
* `pp_emZ L`: print `L` once per entry of `Z`; `pp_cpE a L`: print `L` once per entry of `a`.
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

/-! ## Subtraction -/

def pp_subL (a b : ℕ) : Cmd :=
  .loop (.pop a .brk (.pop b .skip .skip .skip) (.pop b .skip .skip .skip))

theorem pp_ex_subL {a b : ℕ} (hab : a ≠ b) : ∀ (k m : ℕ) (σ : ℕ → Str),
    σ a = List.replicate k true → σ b = List.replicate m true →
    ExecLe (pp_subL a b) σ
      (.norm (update (update σ a []) b (List.replicate (m - k) true))) (3 * k + 2)
  | 0, m, σ, ha, hb => (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by omega)
  | k + 1, m, σ, ha, hb => by
    set σ1 := update σ a (List.replicate k true)
    have h1 : ExecLe (.pop b .skip .skip .skip) σ1
        (.norm (update σ1 b (List.replicate (m - 1) true))) 2 := by
      refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
      have : σ1 b = List.replicate m true := by simp [σ1, Ne.symm hab, hb]
      rw [this, List.tail_replicate]
    have ih := pp_ex_subL hab k (m - 1) (update σ1 b (List.replicate (m - 1) true))
      (by simp [σ1, hab]) (by simp)
    refine (ExecLe.loop_norm (ExecLe.pop_same (by rw [ha, List.replicate_succ]) h1) ih).cast ?_
      (by omega)
    congr 1; funext j; simp only [σ1, update_apply]
    split_ifs <;> simp_all [Nat.sub_sub, Nat.add_comm]

/-! ## Multiplication -/

def pp_mulL (a b c : ℕ) : Cmd := .loop (.pop a .brk (copyVia b c 10) (copyVia b c 10))

theorem pp_ex_mulL {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha0 : a ≠ 10)
    (hb0 : b ≠ 10) (hc0 : c ≠ 10) (m : ℕ) : ∀ (k q : ℕ) (σ : ℕ → Str),
    σ a = List.replicate k true → σ b = List.replicate m true → σ c = List.replicate q true →
    σ 10 = [] →
    ExecLe (pp_mulL a b c) σ
      (.norm (update (update σ a []) c (List.replicate (q + k * m) true))) (k * (5 * m + 5) + 2)
  | 0, q, σ, ha, hb, hc, ht => (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by omega)
  | k + 1, q, σ, ha, hb, hc, ht => by
    set σ1 := update σ a (List.replicate k true)
    have h1 := hv_ex_copy hbc hb0 hc0 σ1 (by simp [σ1, Ne.symm ha0, ht])
    have e1 : σ1 b = List.replicate m true := by simp [σ1, Ne.symm hab, hb]
    have e2 : σ1 c = List.replicate q true := by simp [σ1, Ne.symm hac, hc]
    rw [e1, e2, ← List.replicate_add] at h1
    have ih := pp_ex_mulL hab hac hbc ha0 hb0 hc0 m k (m + q) (update σ1 c
      (List.replicate (m + q) true)) (by simp [σ1, hac]) (by simp [σ1, update_apply, hbc, Ne.symm hab, hb]) (by simp)
      (by simp [σ1, Ne.symm hc0, Ne.symm ha0, ht])
    refine (ExecLe.loop_norm (ExecLe.pop_same (by rw [ha, List.replicate_succ]) h1) ih).cast ?_
      (by simp only [List.length_replicate, Nat.add_mul, Nat.one_mul]; omega)
    have e3 : m + q + k * m = q + (k + 1) * m := by ring
    congr 1; funext j; simp only [σ1, update_apply]
    split_ifs <;> simp_all

/-! ## Triangular sums -/

/-- `Σ_{t < k} (m + t)`. -/
def pp_ts : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, k + 1 => m + pp_ts (m + 1) k

theorem pp_ts_two : ∀ (k m : ℕ), 2 * pp_ts m k = 2 * m * k + k * (k - 1)
  | 0, m => by simp [pp_ts]
  | k + 1, m => by
    rw [pp_ts, Nat.mul_add, pp_ts_two k (m + 1)]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring

theorem pp_ts_zero (k : ℕ) : pp_ts 0 k = k * (k - 1) / 2 := by
  have := pp_ts_two k 0
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at this
  rw [← this, Nat.mul_div_cancel_left _ (by norm_num)]

def pp_triB (b c : ℕ) : Cmd := .seq (copyVia b c 10) (.push b true)

def pp_triL (a b c : ℕ) : Cmd := .loop (.pop a .brk (pp_triB b c) (pp_triB b c))

theorem pp_ex_triL {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha0 : a ≠ 10)
    (hb0 : b ≠ 10) (hc0 : c ≠ 10) : ∀ (k m q : ℕ) (σ : ℕ → Str),
    σ a = List.replicate k true → σ b = List.replicate m true → σ c = List.replicate q true →
    σ 10 = [] →
    ExecLe (pp_triL a b c) σ
      (.norm (update (update (update σ a []) b (List.replicate (m + k) true)) c
        (List.replicate (q + pp_ts m k) true))) (k * (5 * (m + k) + 7) + 2)
  | 0, m, q, σ, ha, hb, hc, ht => (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [pp_ts]) (by omega)
  | k + 1, m, q, σ, ha, hb, hc, ht => by
    set σ1 := update σ a (List.replicate k true)
    have h1 := hv_ex_copy hbc hb0 hc0 σ1 (by simp [σ1, Ne.symm ha0, ht])
    have e1 : σ1 b = List.replicate m true := by simp [σ1, Ne.symm hab, hb]
    have e2 : σ1 c = List.replicate q true := by simp [σ1, Ne.symm hac, hc]
    rw [e1, e2, ← List.replicate_add] at h1
    have h2 := ExecLe.push b true (update σ1 c (List.replicate (m + q) true))
    have e3 : update σ1 c (List.replicate (m + q) true) b = List.replicate m true := by
      simp [σ1, Ne.symm hab, hb, hbc]
    rw [e3] at h2
    have hb1 : ExecLe (pp_triB b c) σ1 (.norm (update (update σ1 c (List.replicate (m + q) true))
        b (List.replicate (m + 1) true))) (5 * m + 5) :=
      (h1.seq_norm h2).cast (by rw [List.replicate_succ]) (by simp)
    have ih := pp_ex_triL hab hac hbc ha0 hb0 hc0 k (m + 1) (m + q)
      (update (update σ1 c (List.replicate (m + q) true)) b (List.replicate (m + 1) true))
      (by simp [σ1, hac, hab]) (by simp) (by simp [Ne.symm hbc])
      (by simp [σ1, Ne.symm hc0, Ne.symm ha0, Ne.symm hb0, ht])
    refine (ExecLe.loop_norm (ExecLe.pop_same (by rw [ha, List.replicate_succ]) hb1) ih).cast ?_ ?_
    · have e4 : m + q + pp_ts (m + 1) k = q + pp_ts m (k + 1) := by simp [pp_ts]; omega
      have e5 : m + 1 + k = m + (k + 1) := by omega
      congr 1; funext j; simp only [σ1, update_apply]
      split_ifs <;> simp_all
    · have : k * (5 * (m + 1 + k) + 7) ≤ k * (5 * (m + (k + 1)) + 7) := le_of_eq (by ring_nf)
      rw [Nat.succ_mul]; nlinarith

/-! ## Printing loops -/

def pp_emZ (L : List SatSym) : Cmd := .loop (.pop 8 .brk (dp_em L) (dp_em L))

theorem pp_ex_emZ (L : List SatSym) : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym),
    s.Z = List.replicate k true → s.R = rv E →
    ExecLe (pp_emZ L) s.st
      (.norm {s with Z := [], R := rv (E ++ (List.replicate k L).flatten)}.st)
      (k * (2 * L.length + 2) + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hZ, hR => by
    have h1 := dp_ex_em L E {s with Z := List.replicate k true} hR
    have hb : ExecLe (.pop 8 .brk (dp_em L) (dp_em L)) s.st
        (.norm {s with Z := List.replicate k true, R := rv (E ++ L)}.st)
        (2 * L.length + 2) :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp)
    have ih := pp_ex_emZ L k {s with Z := List.replicate k true, R := rv (E ++ L)}
      (E ++ L) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [Nat.add_mul, Nat.one_mul]; omega)
    simp [List.replicate_succ, List.append_assoc]

/-- Print `L` once per entry of stack `a`. -/
def pp_cpE (a : ℕ) (L : List SatSym) : Cmd := .seq (copyVia a 8 10) (pp_emZ L)

theorem pp_ex_cpE {a : ℕ} (h8 : a ≠ 8) (h10 : a ≠ 10) (L : List SatSym) (k : ℕ) (s : hv_HS)
    (E : List SatSym) (ha : s.st a = List.replicate k true) (hZ : s.Z = []) (hT : s.T = [])
    (hR : s.R = rv E) :
    ExecLe (pp_cpE a L) s.st (.norm {s with R := rv (E ++ (List.replicate k L).flatten)}.st)
      (k * (2 * L.length + 7) + 6) := by
  have h1 := hv_ex_copy h8 h10 (by decide) s.st (by simpa using hT)
  rw [hv_u8, hv_st8, ha, hZ, List.append_nil] at h1
  have h2 := pp_ex_emZ L k {s with Z := List.replicate k true} E rfl hR
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [List.length_replicate]; ring_nf; omega

theorem pp_flat1 (k : ℕ) (x : SatSym) : (List.replicate k [x]).flatten = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

end Pnp.Karp.PCS
