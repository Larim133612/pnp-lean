import Pnp.Karp.TwoFlow
import Pnp.Karp.GraphPartNP

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP: the stack record and the entry loop

The verifier (`Pnp/Karp/TwoFlowVerC.lean`) reads the certificate `y` as two interleaved
`n × n` bit matrices: bit `2 (u n + x)` is the flow of commodity 1 on `u → x`, bit
`2 (u n + x) + 1` that of commodity 2 (missing bits `false`).  Stacks (`TS`):

* `0` `Y`: the certificate;  `2` `G`: junk;  `3` `Q`: the code of the rows;
* `4`–`7` `S1 T1 S2 T2`: the markers `true^s ++ [false]` (popped once per vertex);
* `8`, `9` `R1 R2`: the requirements (unary);  `10` `N`: `true^n`;
* `11` `A`: the arc bits (`n²` bits, row-major);  `12`–`14` `Nd Nr Nv`: loop drivers;
* `15` `E`: the vertex mask `false^v ++ [true]`;  `16`, `17` `Eb Ec`: copies of `E`;
* `18`, `19` `Yc Ac`: copies of `Y` and `A`;  `20`–`23` `I1 O1 I2 O2`: in/out counters.

This file: the record, small commands, and the entry loop `tcv_entL` (one row of the matrices:
capacity checks and counting).
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.GraphPart Classical

/-- The stacks of the verifier (stack `1` is the temporary, always empty). -/
structure TS where
  (Y G Q S1 T1 S2 T2 R1 R2 N A Nd Nr Nv E Eb Ec Yc Ac I1 O1 I2 O2 : Str)

/-- The stack assignment of a record. -/
def TS.st (s : TS) : ℕ → Str := fun j =>
  if j = 0 then s.Y else if j = 2 then s.G else if j = 3 then s.Q else if j = 4 then s.S1 else
  if j = 5 then s.T1 else if j = 6 then s.S2 else if j = 7 then s.T2 else if j = 8 then s.R1 else
  if j = 9 then s.R2 else if j = 10 then s.N else if j = 11 then s.A else if j = 12 then s.Nd else
  if j = 13 then s.Nr else if j = 14 then s.Nv else if j = 15 then s.E else if j = 16 then s.Eb else
  if j = 17 then s.Ec else if j = 18 then s.Yc else if j = 19 then s.Ac else if j = 20 then s.I1 else
  if j = 21 then s.O1 else if j = 22 then s.I2 else if j = 23 then s.O2 else
  []

local macro "tcv_ext" : tactic =>
  `(tactic| (funext j; rw [update_apply]; split_ifs with h <;>
    first | (subst h; rfl) | simp only [TS.st, h, if_false]))

section St
variable (s : TS) (v : Str)
@[simp] theorem tcv_s0 : s.st 0 = s.Y := rfl
@[simp] theorem tcv_s2 : s.st 2 = s.G := rfl
@[simp] theorem tcv_s3 : s.st 3 = s.Q := rfl
@[simp] theorem tcv_s4 : s.st 4 = s.S1 := rfl
@[simp] theorem tcv_s5 : s.st 5 = s.T1 := rfl
@[simp] theorem tcv_s6 : s.st 6 = s.S2 := rfl
@[simp] theorem tcv_s7 : s.st 7 = s.T2 := rfl
@[simp] theorem tcv_s8 : s.st 8 = s.R1 := rfl
@[simp] theorem tcv_s9 : s.st 9 = s.R2 := rfl
@[simp] theorem tcv_s10 : s.st 10 = s.N := rfl
@[simp] theorem tcv_s11 : s.st 11 = s.A := rfl
@[simp] theorem tcv_s12 : s.st 12 = s.Nd := rfl
@[simp] theorem tcv_s13 : s.st 13 = s.Nr := rfl
@[simp] theorem tcv_s14 : s.st 14 = s.Nv := rfl
@[simp] theorem tcv_s15 : s.st 15 = s.E := rfl
@[simp] theorem tcv_s16 : s.st 16 = s.Eb := rfl
@[simp] theorem tcv_s17 : s.st 17 = s.Ec := rfl
@[simp] theorem tcv_s18 : s.st 18 = s.Yc := rfl
@[simp] theorem tcv_s19 : s.st 19 = s.Ac := rfl
@[simp] theorem tcv_s20 : s.st 20 = s.I1 := rfl
@[simp] theorem tcv_s21 : s.st 21 = s.O1 := rfl
@[simp] theorem tcv_s22 : s.st 22 = s.I2 := rfl
@[simp] theorem tcv_s23 : s.st 23 = s.O2 := rfl
@[simp] theorem tcv_s1 : s.st 1 = [] := rfl
@[simp] theorem tcv_u0 : update s.st 0 v = {s with Y := v}.st := by tcv_ext
@[simp] theorem tcv_u2 : update s.st 2 v = {s with G := v}.st := by tcv_ext
@[simp] theorem tcv_u3 : update s.st 3 v = {s with Q := v}.st := by tcv_ext
@[simp] theorem tcv_u4 : update s.st 4 v = {s with S1 := v}.st := by tcv_ext
@[simp] theorem tcv_u5 : update s.st 5 v = {s with T1 := v}.st := by tcv_ext
@[simp] theorem tcv_u6 : update s.st 6 v = {s with S2 := v}.st := by tcv_ext
@[simp] theorem tcv_u7 : update s.st 7 v = {s with T2 := v}.st := by tcv_ext
@[simp] theorem tcv_u8 : update s.st 8 v = {s with R1 := v}.st := by tcv_ext
@[simp] theorem tcv_u9 : update s.st 9 v = {s with R2 := v}.st := by tcv_ext
@[simp] theorem tcv_u10 : update s.st 10 v = {s with N := v}.st := by tcv_ext
@[simp] theorem tcv_u11 : update s.st 11 v = {s with A := v}.st := by tcv_ext
@[simp] theorem tcv_u12 : update s.st 12 v = {s with Nd := v}.st := by tcv_ext
@[simp] theorem tcv_u13 : update s.st 13 v = {s with Nr := v}.st := by tcv_ext
@[simp] theorem tcv_u14 : update s.st 14 v = {s with Nv := v}.st := by tcv_ext
@[simp] theorem tcv_u15 : update s.st 15 v = {s with E := v}.st := by tcv_ext
@[simp] theorem tcv_u16 : update s.st 16 v = {s with Eb := v}.st := by tcv_ext
@[simp] theorem tcv_u17 : update s.st 17 v = {s with Ec := v}.st := by tcv_ext
@[simp] theorem tcv_u18 : update s.st 18 v = {s with Yc := v}.st := by tcv_ext
@[simp] theorem tcv_u19 : update s.st 19 v = {s with Ac := v}.st := by tcv_ext
@[simp] theorem tcv_u20 : update s.st 20 v = {s with I1 := v}.st := by tcv_ext
@[simp] theorem tcv_u21 : update s.st 21 v = {s with O1 := v}.st := by tcv_ext
@[simp] theorem tcv_u22 : update s.st 22 v = {s with I2 := v}.st := by tcv_ext
@[simp] theorem tcv_u23 : update s.st 23 v = {s with O2 := v}.st := by tcv_ext
@[simp] theorem tcv_u1 : update s.st 1 [] = s.st := by
  funext j; rw [update_apply]; split_ifs with h
  · subst h; rfl
  · rfl
end St

/-! ## Small commands -/

/-- Pop stack `k` (default `false`) and branch on the bit. -/
def tcv_popB (k : ℕ) (c : Bool → Cmd) : Cmd := .pop k (c false) (c false) (c true)

theorem tcv_ex_popB {k : ℕ} {c : Bool → Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h : ExecLe (c ((σ k).headD false)) (update σ k (σ k).tail) r T) :
    ExecLe (tcv_popB k c) σ r (T + 1) :=
  gpv_popD (by cases hb : (σ k).headD false <;> rw [hb] at h <;> simpa using h)

/-- Pop a marker stack `k`: the flag is `true` iff the popped bit is `false`. -/
def tcv_popT (k : ℕ) (c : Bool → Cmd) : Cmd := .pop k (c false) (c true) (c false)

theorem tcv_ex_popT {k : ℕ} {c : Bool → Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h : ExecLe (c (!(σ k).headD true)) (update σ k (σ k).tail) r T) :
    ExecLe (tcv_popT k c) σ r (T + 1) := by
  cases hk : σ k with
  | nil =>
    rw [hk] at h
    simp only [List.headD_nil, Bool.not_true, List.tail_nil] at h
    rw [← hk, update_eq_self] at h
    exact ExecLe.pop_nil hk h
  | cons b l =>
    rw [hk] at h
    exact ExecLe.pop_cons hk (by cases b <;> simpa using h)

/-- Push a mark onto `k` iff `b`. -/
def tcv_cp (k : ℕ) (b : Bool) : Cmd := if b then .push k true else .skip

theorem tcv_ex_cp (k : ℕ) (b : Bool) (σ : ℕ → Str) :
    ExecLe (tcv_cp k b) σ (.norm (update σ k (if b then true :: σ k else σ k))) 1 := by
  unfold tcv_cp
  cases b
  · exact (ExecLe.skip σ).cast (by simp) le_rfl
  · exact (ExecLe.push k true σ).cast (by simp) le_rfl

/-! ## One entry -/

/-- A bad entry: both flows, or a flow on a non-arc. -/
def tcv_bad (f g a : Bool) : Bool := (f && g) || ((f || g) && !a)

def tcv_leaf (b e f g a : Bool) : Cmd :=
  if tcv_bad f g a then .halt false else
    .seq (tcv_cp 20 (e && f)) (.seq (tcv_cp 21 (b && f)) (.seq (tcv_cp 22 (e && g))
      (tcv_cp 23 (b && g))))

/-- The counters after an entry with bits `e, f, g` (row flag `b`). -/
def tcv_cnt (s : TS) (b e f g : Bool) : TS :=
  { s with I1 := if e && f then true :: s.I1 else s.I1,
           O1 := if b && f then true :: s.O1 else s.O1,
           I2 := if e && g then true :: s.I2 else s.I2,
           O2 := if b && g then true :: s.O2 else s.O2 }

theorem tcv_ex_leaf (b e f g a : Bool) (s : TS) :
    ExecLe (tcv_leaf b e f g a) s.st
      (if tcv_bad f g a then .halt false else .norm (tcv_cnt s b e f g).st) 4 := by
  unfold tcv_leaf
  cases tcv_bad f g a
  · simp only [Bool.false_eq_true, if_false]
    refine ((tcv_ex_cp 20 _ _).seq_norm ((tcv_ex_cp 21 _ _).seq_norm ((tcv_ex_cp 22 _ _).seq_norm
      (tcv_ex_cp 23 _ _)))).cast ?_ (by norm_num)
    simp only [tcv_s20, tcv_u20, tcv_s21, tcv_u21, tcv_s22, tcv_u22, tcv_s23, tcv_u23]
    rfl
  · exact (ExecLe.halt false _).cast rfl (by norm_num)

def tcv_step (b : Bool) : Cmd :=
  tcv_popB 17 fun e => tcv_popB 18 fun f => tcv_popB 18 fun g => tcv_popB 19 fun a =>
    tcv_leaf b e f g a

/-- The bad test of the next entry. -/
def tcv_badS (s : TS) : Bool :=
  tcv_bad (s.Yc.headD false) (s.Yc.tail.headD false) (s.Ac.headD false)

/-- The state after the next entry. -/
def tcv_entS (b : Bool) (s : TS) : TS :=
  tcv_cnt { s with Ec := s.Ec.tail, Yc := s.Yc.tail.tail, Ac := s.Ac.tail } b
    (s.Ec.headD false) (s.Yc.headD false) (s.Yc.tail.headD false)

theorem tcv_ex_step (b : Bool) (s : TS) :
    ExecLe (tcv_step b) s.st
      (if tcv_badS s then .halt false else .norm (tcv_entS b s).st) 8 := by
  unfold tcv_step
  refine tcv_ex_popB ?_
  simp only [tcv_s17, tcv_u17]
  refine tcv_ex_popB ?_
  simp only [tcv_s18, tcv_u18]
  refine tcv_ex_popB ?_
  simp only [tcv_s18, tcv_u18]
  refine tcv_ex_popB ?_
  simp only [tcv_s19, tcv_u19]
  exact tcv_ex_leaf _ _ _ _ _ _


/-! ## The entry loop -/

def tcv_entL (b : Bool) : Cmd := .loop (.pop 12 .brk (tcv_step b) (tcv_step b))

/-- Entry `x` of the rows `Yc`, `Ac` is bad. -/
def tcv_bx (Yc Ac : Str) (x : ℕ) : Bool :=
  tcv_bad (Yc.getD (2 * x) false) (Yc.getD (2 * x + 1) false) (Ac.getD x false)

/-- The number of `x < k` with `p x`. -/
def tcv_cn (p : ℕ → Bool) (k : ℕ) : ℕ := ∑ x ∈ Finset.range k, if p x then 1 else 0

@[simp] theorem tcv_cn_zero (p : ℕ → Bool) : tcv_cn p 0 = 0 := by simp [tcv_cn]

theorem tcv_cn_succ (p : ℕ → Bool) (k : ℕ) :
    tcv_cn p (k + 1) = tcv_cn (fun x => p (x + 1)) k + (if p 0 then 1 else 0) := by
  unfold tcv_cn; rw [Finset.sum_range_succ']

theorem tcv_cn_le (p : ℕ → Bool) (k : ℕ) : tcv_cn p k ≤ k := by
  unfold tcv_cn
  calc ∑ x ∈ Finset.range k, (if p x then 1 else 0) ≤ ∑ x ∈ Finset.range k, 1 :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> omega
    _ = k := by simp

theorem tcv_rep_ite (a : ℕ) (c : Bool) (l : Str) :
    List.replicate a true ++ (if c then true :: l else l) =
      List.replicate (a + if c then 1 else 0) true ++ l := by
  cases c <;> simp [List.replicate_succ']

theorem tcv_getD_tt (l : Str) (x : ℕ) : l.tail.tail.getD (2 * x) false = l.getD (2 * (x + 1)) false := by
  rw [gpv_getD_tail, gpv_getD_tail]; congr 1

theorem tcv_getD_tt1 (l : Str) (x : ℕ) :
    l.tail.tail.getD (2 * x + 1) false = l.getD (2 * (x + 1) + 1) false := by
  rw [gpv_getD_tail, gpv_getD_tail]; congr 1

theorem tcv_bx_tail (l m : Str) (x : ℕ) : tcv_bx l.tail.tail m.tail x = tcv_bx l m (x + 1) := by
  unfold tcv_bx; rw [tcv_getD_tt, tcv_getD_tt1, gpv_getD_tail]

theorem tcv_bx_zero (s : TS) : tcv_bx s.Yc s.Ac 0 = tcv_badS s := by
  unfold tcv_bx tcv_badS
  rw [gpv_headD, gpv_headD, gpv_headD, ← gpv_getD_tail]

/-- The state after `k` entries (no bad entry). -/
def tcv_entR (b : Bool) (k : ℕ) (s : TS) : TS :=
  { s with
    Nd := s.Nd.drop k, Ec := s.Ec.drop k, Yc := s.Yc.drop (2 * k), Ac := s.Ac.drop k,
    I1 := (List.replicate (tcv_cn (fun x => s.Ec.getD x false && s.Yc.getD (2 * x) false) k)
      true ++ s.I1),
    O1 := List.replicate (tcv_cn (fun x => b && s.Yc.getD (2 * x) false) k) true ++ s.O1,
    I2 := (List.replicate (tcv_cn (fun x => s.Ec.getD x false && s.Yc.getD (2 * x + 1) false) k)
      true ++ s.I2),
    O2 := List.replicate (tcv_cn (fun x => b && s.Yc.getD (2 * x + 1) false) k) true ++ s.O2 }

theorem tcv_entR_zero (b : Bool) (s : TS) : tcv_entR b 0 s = s := by
  cases s; simp [tcv_entR]

theorem tcv_entR_succ (b : Bool) (k : ℕ) (s : TS) (x0 : Bool) (l : Str) (hx : s.Nd = x0 :: l) :
    tcv_entR b k (tcv_entS b { s with Nd := l }) = tcv_entR b (k + 1) s := by
  simp only [tcv_entR, tcv_entS, tcv_cnt, hx, tcv_cn_succ, tcv_rep_ite, gpv_getD_tail,
    gpv_headD, gpv_drop_succ, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
    Nat.mul_zero, Nat.reduceAdd, List.tail_cons]

theorem tcv_ex_entL (b : Bool) : ∀ (k : ℕ) (s : TS), s.Nd.length = k →
    ExecLe (tcv_entL b) s.st
      (if ∃ x < k, tcv_bx s.Yc s.Ac x = true then .halt false else .norm (tcv_entR b k s).st)
      (9 * k + 2)
  | 0, s, h => by
    have h0 : s.Nd = [] := List.eq_nil_of_length_eq_zero h
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h0) (ExecLe.brk _))).cast ?_
      (by omega)
    rw [if_neg (by simp), tcv_entR_zero]
  | k + 1, s, h => by
    obtain ⟨x0, l, hx⟩ := List.exists_cons_of_length_eq_add_one h
    have hs := tcv_ex_step b { s with Nd := l }
    have hb : ExecLe (.pop 12 .brk (tcv_step b) (tcv_step b)) s.st
        (if tcv_badS s then .halt false else .norm (tcv_entS b { s with Nd := l }).st) 9 :=
      ExecLe.pop_same (b := x0) (s := l) (by simpa using hx) (by rw [tcv_u12]; exact hs)
    by_cases hbad : tcv_badS s = true
    · rw [if_pos hbad] at hb
      refine (ExecLe.loop_halt hb).cast ?_ (by omega)
      rw [if_pos ⟨0, by omega, by rw [tcv_bx_zero]; exact hbad⟩]
    · rw [if_neg hbad] at hb
      have ih := tcv_ex_entL b k (tcv_entS b { s with Nd := l }) (by
        simp only [tcv_entS, tcv_cnt]; simpa [hx] using h)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
      have e1 : (∃ x < k, tcv_bx (tcv_entS b { s with Nd := l }).Yc
          (tcv_entS b { s with Nd := l }).Ac x = true) ↔
          ∃ x < k + 1, tcv_bx s.Yc s.Ac x = true := by
        simp only [tcv_entS, tcv_cnt, tcv_bx_tail]
        constructor
        · rintro ⟨x, hx, h⟩; exact ⟨x + 1, by omega, h⟩
        · rintro ⟨x, hxk, h⟩
          rcases x with _ | x
          · rw [tcv_bx_zero] at h; exact absurd h hbad
          · exact ⟨x, by omega, h⟩
      rw [tcv_entR_succ b k s x0 l hx]
      by_cases hc : ∃ x < k + 1, tcv_bx s.Yc s.Ac x = true
      · rw [if_pos (e1.2 hc), if_pos hc]
      · rw [if_neg (fun h => hc (e1.1 h)), if_neg hc]


/-! ## The row loop -/

theorem tcv_ex_cv {a b : ℕ} (hab : a ≠ b) (ha : a ≠ 1) (hb : b ≠ 1) (s : TS) :
    ExecLe (copyVia a b 1) s.st (.norm (update s.st b (s.st a ++ s.st b)))
      (5 * (s.st a).length + 4) :=
  ExecLe.of (exec_copyVia hab ha hb s.st rfl)

theorem tcv_ex_dr (k : ℕ) (s : TS) :
    ExecLe (drain k) s.st (.norm (update s.st k [])) (2 * (s.st k).length + 2) :=
  ExecLe.of (exec_drain k _ s.st rfl)

def tcv_rowB : Cmd :=
  tcv_popB 16 fun b => .seq (copyVia 10 12 1) (.seq (copyVia 15 17 1) (.seq (tcv_entL b)
    (drain 17)))

def tcv_rowL : Cmd := .loop (.pop 13 .brk tcv_rowB tcv_rowB)

/-- Some entry of the first `k` rows (`n` entries each) is bad. -/
def tcv_rbad (Y A : Str) (n k : ℕ) : Prop :=
  ∃ u < k, ∃ x < n, tcv_bx (Y.drop (2 * n * u)) (A.drop (n * u)) x = true

theorem tcv_dd (Y : Str) (n u : ℕ) : (Y.drop (2 * n)).drop (2 * n * u) = Y.drop (2 * n * (u + 1)) := by
  rw [List.drop_drop]; congr 1; ring

theorem tcv_dd1 (A : Str) (n u : ℕ) : (A.drop n).drop (n * u) = A.drop (n * (u + 1)) := by
  rw [List.drop_drop]; congr 1; ring

theorem tcv_rbad_succ (Y A : Str) (n k : ℕ) :
    tcv_rbad Y A n (k + 1) ↔ (∃ x < n, tcv_bx Y A x = true) ∨ tcv_rbad (Y.drop (2 * n)) (A.drop n) n k := by
  unfold tcv_rbad
  simp only [tcv_dd1]
  constructor
  · rintro ⟨u, hu, h⟩
    rcases u with _ | u
    · left; simpa using h
    · right; exact ⟨u, by omega, h⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact ⟨0, by omega, by simpa using h⟩
    · exact ⟨u + 1, by omega, h⟩

/-- The state after `k` rows (no bad entry). -/
def tcv_rowR (n k : ℕ) (s : TS) : TS :=
  { s with
    Nr := s.Nr.drop k, Eb := s.Eb.drop k, Yc := s.Yc.drop (2 * n * k), Ac := s.Ac.drop (n * k),
    I1 := (List.replicate (∑ u ∈ Finset.range k, tcv_cn (fun x =>
      s.E.getD x false && (s.Yc.drop (2 * n * u)).getD (2 * x) false) n) true ++ s.I1),
    O1 := (List.replicate (∑ u ∈ Finset.range k, tcv_cn (fun x =>
      s.Eb.getD u false && (s.Yc.drop (2 * n * u)).getD (2 * x) false) n) true ++ s.O1),
    I2 := (List.replicate (∑ u ∈ Finset.range k, tcv_cn (fun x =>
      s.E.getD x false && (s.Yc.drop (2 * n * u)).getD (2 * x + 1) false) n) true ++ s.I2),
    O2 := (List.replicate (∑ u ∈ Finset.range k, tcv_cn (fun x =>
      s.Eb.getD u false && (s.Yc.drop (2 * n * u)).getD (2 * x + 1) false) n) true ++ s.O2) }

theorem tcv_rowR_zero (n : ℕ) (s : TS) : tcv_rowR n 0 s = s := by
  cases s; simp [tcv_rowR]

theorem tcv_ex_rowL (n : ℕ) : ∀ (k : ℕ) (s : TS), s.N = List.replicate n true → s.Nd = [] →
    s.Ec = [] → s.Nr.length = k →
    ExecLe tcv_rowL s.st
      (if tcv_rbad s.Yc s.Ac n k then .halt false else .norm (tcv_rowR n k s).st)
      (k * (16 * n + 7 * s.E.length + 14) + 2)
  | 0, s, _, _, _, h => by
    have h0 : s.Nr = [] := List.eq_nil_of_length_eq_zero h
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h0) (ExecLe.brk _))).cast ?_
      (by omega)
    rw [if_neg (by simp [tcv_rbad]), tcv_rowR_zero]
  | k + 1, s, hN, hNd, hEc, h => by
    obtain ⟨x0, l, hx⟩ := List.exists_cons_of_length_eq_add_one h
    set b := s.Eb.headD false
    set s4 : TS := { s with Nr := l, Eb := s.Eb.tail, Nd := s.N, Ec := s.E }
    have hc1 := tcv_ex_cv (a := 10) (b := 12) (by decide) (by decide) (by decide)
      { s with Nr := l, Eb := s.Eb.tail }
    simp only [tcv_s10, tcv_s12, tcv_u12, hNd, hEc, List.append_nil] at hc1
    have hc2 := tcv_ex_cv (a := 15) (b := 17) (by decide) (by decide) (by decide)
      { s with Nr := l, Eb := s.Eb.tail, Nd := s.N }
    simp only [tcv_s15, tcv_s17, tcv_u17, hEc, List.append_nil] at hc2
    have he := tcv_ex_entL b n s4 (by simp [s4, hN])
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe (.seq (tcv_entL b) (drain 17)) s4.st r T →
        ExecLe (.pop 13 .brk tcv_rowB tcv_rowB) s.st r
          (T + (5 * s.N.length + 4 + (5 * s.E.length + 4)) + 1 + 1) := by
      intro r T hT
      have h1 : ExecLe tcv_rowB { s with Nr := l }.st r
          (5 * s.N.length + 4 + (5 * s.E.length + 4 + T) + 1) := by
        refine tcv_ex_popB ?_
        simp only [tcv_s16, tcv_u16, hNd, hEc]
        exact hc1.seq_norm (hc2.seq_norm hT)
      exact (ExecLe.pop_same (by simpa using hx) (by rw [tcv_u13]; exact h1)).cast rfl
        (by omega)
    have hNl : s.N.length = n := by simp [hN]
    by_cases hb0 : ∃ x < n, tcv_bx s.Yc s.Ac x = true
    · rw [if_pos hb0] at he
      refine (ExecLe.loop_halt (hpre _ _ (ExecLe.seq_halt he))).cast ?_ ?_
      · rw [if_pos ((tcv_rbad_succ _ _ _ _).2 (Or.inl hb0))]
      · rw [hNl]; nlinarith
    · rw [if_neg hb0] at he
      have hd := tcv_ex_dr 17 (tcv_entR b n s4)
      simp only [tcv_s17, tcv_u17] at hd
      set s5 : TS := { tcv_entR b n s4 with Ec := [] }
      have ih := tcv_ex_rowL n k s5 hN (by simp [s5, tcv_entR, s4, hN]) rfl
        (by simpa [s5, tcv_entR, s4, hx] using h)
      refine (ExecLe.loop_norm (hpre _ _ (he.seq_norm hd)) ih).cast ?_ ?_
      · have e1 : tcv_rbad s5.Yc s5.Ac n k ↔ tcv_rbad s.Yc s.Ac n (k + 1) := by
          rw [tcv_rbad_succ]; simp [s5, tcv_entR, s4, hb0]
        have e2 : tcv_rowR n k s5 = tcv_rowR n (k + 1) s := by
          simp only [s5, s4, tcv_rowR, tcv_entR, hx, Finset.sum_range_succ', List.replicate_add,
            List.append_assoc, tcv_dd, tcv_dd1, gpv_getD_tail, gpv_headD, Nat.mul_zero,
            List.drop_zero, gpv_drop_succ, b, hN, hNd, hEc, List.drop_replicate, Nat.sub_self,
            List.replicate_zero, List.tail_cons]
        by_cases hc : tcv_rbad s.Yc s.Ac n (k + 1)
        · rw [if_pos (e1.2 hc), if_pos hc]
        · rw [if_neg (fun h => hc (e1.1 h)), if_neg hc, e2]
      · have : (s.E.drop n).length ≤ s.E.length := by simp
        simp only [s5, tcv_entR, s4, List.length_drop] at *
        rw [hNl]; nlinarith

end Pnp.Karp.TwoFlow
