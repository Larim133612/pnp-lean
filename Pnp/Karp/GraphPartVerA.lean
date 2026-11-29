import Pnp.Karp.GraphPart
import Pnp.Karp.CliqueVer

/-!
# GRAPH PARTITIONING ∈ NP: the stack record and the row loops

Helpers for the verifier of `GPLang` (`Pnp/Karp/GraphPartVer.lean`).

* `GS`, `GS.st`: the stacks of the verifier as a record (`gpv_u*`: updates are field updates);
* `gpv_rowL a a' act`: read one row (the code of `r ++ [sep]`) from stack `a`, saving its bits
  onto `a'` and running `act` once per symbol of `r`; on an empty stack it stops at once;
* the three instances used: `pushList k l` (`gpv_ex_rowP`, counting the symbols), the budget
  step `gpv_bud k` (`gpv_ex_rowB`, halt `false` when the unary budget runs out), and the move
  of one bit `gpv_mv1 p q` (`gpv_ex_rowM`, walking along a bit vector).
-/

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## The stack record -/

/-- The stacks of the verifier. -/
structure GS where
  R : Str
  G : Str
  E : Str
  Es : Str
  W : Str
  Ws : Str
  K : Str
  B : Str
  J : Str
  N : Str
  C : Str
  V : Str
  U : Str
  Us : Str
  S : Str
  P : Str
  Q : Str
  A : Str
  F : Str
  H : Str

/-- The stack assignment of a record (`1` and `20` are always empty). -/
def GS.st (s : GS) : ℕ → Str := fun j =>
  if j = 0 then s.R else if j = 2 then s.G else if j = 3 then s.E else if j = 4 then s.Es else
  if j = 5 then s.W else if j = 6 then s.Ws else if j = 7 then s.K else if j = 8 then s.B else
  if j = 9 then s.J else if j = 10 then s.N else if j = 11 then s.C else if j = 12 then s.V else
  if j = 13 then s.U else if j = 14 then s.Us else if j = 15 then s.S else
  if j = 16 then s.P else if j = 17 then s.Q else if j = 18 then s.A else
  if j = 19 then s.F else if j = 21 then s.H else []

local macro "gpv_ext" : tactic =>
  `(tactic| (funext j; rw [update_apply]; split_ifs with h <;>
    first | (subst h; rfl) | simp only [GS.st, h, if_false]))

section St
variable (s : GS) (v : Str)
@[simp] theorem gpv_s0 : s.st 0 = s.R := rfl
@[simp] theorem gpv_s1 : s.st 1 = [] := rfl
@[simp] theorem gpv_s2 : s.st 2 = s.G := rfl
@[simp] theorem gpv_s3 : s.st 3 = s.E := rfl
@[simp] theorem gpv_s4 : s.st 4 = s.Es := rfl
@[simp] theorem gpv_s5 : s.st 5 = s.W := rfl
@[simp] theorem gpv_s6 : s.st 6 = s.Ws := rfl
@[simp] theorem gpv_s7 : s.st 7 = s.K := rfl
@[simp] theorem gpv_s8 : s.st 8 = s.B := rfl
@[simp] theorem gpv_s9 : s.st 9 = s.J := rfl
@[simp] theorem gpv_s10 : s.st 10 = s.N := rfl
@[simp] theorem gpv_s11 : s.st 11 = s.C := rfl
@[simp] theorem gpv_s12 : s.st 12 = s.V := rfl
@[simp] theorem gpv_s13 : s.st 13 = s.U := rfl
@[simp] theorem gpv_s14 : s.st 14 = s.Us := rfl
@[simp] theorem gpv_s15 : s.st 15 = s.S := rfl
@[simp] theorem gpv_s16 : s.st 16 = s.P := rfl
@[simp] theorem gpv_s17 : s.st 17 = s.Q := rfl
@[simp] theorem gpv_s18 : s.st 18 = s.A := rfl
@[simp] theorem gpv_s19 : s.st 19 = s.F := rfl
@[simp] theorem gpv_s20 : s.st 20 = [] := rfl
@[simp] theorem gpv_s21 : s.st 21 = s.H := rfl
@[simp] theorem gpv_u0 : update s.st 0 v = {s with R := v}.st := by gpv_ext
@[simp] theorem gpv_u2 : update s.st 2 v = {s with G := v}.st := by gpv_ext
@[simp] theorem gpv_u3 : update s.st 3 v = {s with E := v}.st := by gpv_ext
@[simp] theorem gpv_u4 : update s.st 4 v = {s with Es := v}.st := by gpv_ext
@[simp] theorem gpv_u5 : update s.st 5 v = {s with W := v}.st := by gpv_ext
@[simp] theorem gpv_u6 : update s.st 6 v = {s with Ws := v}.st := by gpv_ext
@[simp] theorem gpv_u7 : update s.st 7 v = {s with K := v}.st := by gpv_ext
@[simp] theorem gpv_u8 : update s.st 8 v = {s with B := v}.st := by gpv_ext
@[simp] theorem gpv_u9 : update s.st 9 v = {s with J := v}.st := by gpv_ext
@[simp] theorem gpv_u10 : update s.st 10 v = {s with N := v}.st := by gpv_ext
@[simp] theorem gpv_u11 : update s.st 11 v = {s with C := v}.st := by gpv_ext
@[simp] theorem gpv_u12 : update s.st 12 v = {s with V := v}.st := by gpv_ext
@[simp] theorem gpv_u13 : update s.st 13 v = {s with U := v}.st := by gpv_ext
@[simp] theorem gpv_u14 : update s.st 14 v = {s with Us := v}.st := by gpv_ext
@[simp] theorem gpv_u15 : update s.st 15 v = {s with S := v}.st := by gpv_ext
@[simp] theorem gpv_u16 : update s.st 16 v = {s with P := v}.st := by gpv_ext
@[simp] theorem gpv_u17 : update s.st 17 v = {s with Q := v}.st := by gpv_ext
@[simp] theorem gpv_u18 : update s.st 18 v = {s with A := v}.st := by gpv_ext
@[simp] theorem gpv_u19 : update s.st 19 v = {s with F := v}.st := by gpv_ext
@[simp] theorem gpv_u20 : update s.st 20 [] = s.st := by
  funext j; rw [update_apply]; split_ifs with h
  · subst h; rfl
  · rfl
@[simp] theorem gpv_u21 : update s.st 21 v = {s with H := v}.st := by gpv_ext
end St

/-! ## Small commands -/

/-- Halt `false` on an empty stack `a`, otherwise leave it unchanged. -/
def gpv_peek (a : ℕ) : Cmd := .pop a (.halt false) (.push a false) (.push a true)

theorem gpv_ex_peek_nil (a : ℕ) (σ : ℕ → Str) (h : σ a = []) :
    ExecLe (gpv_peek a) σ (.halt false) 2 :=
  ExecLe.pop_nil h (ExecLe.halt false _)

theorem gpv_ex_peek_cons (a : ℕ) (σ : ℕ → Str) (b : Bool) (l : Str) (h : σ a = b :: l) :
    ExecLe (gpv_peek a) σ (.norm σ) 2 := by
  refine ExecLe.pop_cons h ?_
  have e : update (update σ a l) a (b :: (update σ a l) a) = σ := by
    rw [update_idem, update_self, ← h, update_eq_self]
  cases b
  · exact (ExecLe.push a false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push a true _).cast (by rw [e]) le_rfl

/-- Move one bit from `p` to `q` (nothing on an empty `p`). -/
def gpv_mv1 (p q : ℕ) : Cmd := .pop p .skip (.push q false) (.push q true)

/-- Spend one unit of the unary budget `k`; halt `false` if it is exhausted. -/
def gpv_bud (k : ℕ) : Cmd := .pop k (.halt false) .skip .skip

/-! ## Reading one row -/

/-- Read one row from `a` (saving its bits onto `a'`), running `act` per symbol. -/
def gpv_rowL (a a' : ℕ) (act : Cmd) : Cmd :=
  .loop (.pop a .brk
    (.pop a .brk (.seq (.push a' false) (.seq (.push a' false) .brk))
      (.seq (.push a' false) (.seq (.push a' true) act)))
    (.pop a .brk (.seq (.push a' true) (.seq (.push a' false) act))
      (.seq (.push a' true) (.seq (.push a' true) act))))

/-- The loop body of `gpv_rowL`. -/
def gpv_rowB (a a' : ℕ) (act : Cmd) : Cmd :=
  .pop a .brk
    (.pop a .brk (.seq (.push a' false) (.seq (.push a' false) .brk))
      (.seq (.push a' false) (.seq (.push a' true) act)))
    (.pop a .brk (.seq (.push a' true) (.seq (.push a' false) act))
      (.seq (.push a' true) (.seq (.push a' true) act)))

theorem gpv_rowL_eq (a a' : ℕ) (act : Cmd) : gpv_rowL a a' act = .loop (gpv_rowB a a' act) :=
  rfl

theorem gpv_ex_rowB_nil (a a' : ℕ) (act : Cmd) (σ : ℕ → Str) (h : σ a = []) :
    ExecLe (gpv_rowB a a' act) σ (.brk σ) 2 :=
  ExecLe.pop_nil h (ExecLe.brk _)

theorem gpv_ex_rowB_sep (a a' : ℕ) (act : Cmd) (haa : a ≠ a') (σ : ℕ → Str) (rest : Str)
    (h : σ a = false :: false :: rest) :
    ExecLe (gpv_rowB a a' act) σ
      (.brk (update (update σ a rest) a' (false :: false :: σ a'))) 5 := by
  refine ExecLe.pop_cons (b := false) h (ExecLe.pop_cons (b := false) (s := rest) (by simp) ?_)
  refine ((ExecLe.push a' false _).seq_norm ((ExecLe.push a' false _).seq_norm
    (ExecLe.brk _))).cast ?_ (by omega)
  simp only [update_idem, update_self, update_of_ne (Ne.symm haa)]

theorem gpv_cast_st {c : Cmd} {σ σ' : ℕ → Str} {r : Res} {T : ℕ} (h : ExecLe c σ r T)
    (e : σ' = σ) : ExecLe c σ' r T := e ▸ h

theorem gpv_ex_rowB_sym (a a' : ℕ) (act : Cmd) (haa : a ≠ a') (σ : ℕ → Str) (rest : Str)
    (x : SatSym) (hx : x ≠ sep) (h : σ a = ic x ++ rest) {r : Res} {T : ℕ}
    (ha : ExecLe act (update (update σ a rest) a' ((ic x).reverse ++ σ a')) r T) :
    ExecLe (gpv_rowB a a' act) σ r (T + 4) := by
  cases x with
  | sep => exact absurd rfl hx
  | zero =>
    refine ExecLe.pop_cons (b := false) h (ExecLe.pop_cons (b := true) (s := rest) (by simp) ?_)
    refine ((ExecLe.push a' false _).seq_norm ((ExecLe.push a' true _).seq_norm
      (gpv_cast_st ha ?_))).cast rfl (by omega)
    funext j; simp only [update_apply, ic]; split_ifs <;> simp_all
  | pos =>
    refine ExecLe.pop_cons (b := true) h (ExecLe.pop_cons (b := false) (s := rest) (by simp) ?_)
    refine ((ExecLe.push a' true _).seq_norm ((ExecLe.push a' false _).seq_norm
      (gpv_cast_st ha ?_))).cast rfl (by omega)
    funext j; simp only [update_apply, ic]; split_ifs <;> simp_all
  | neg =>
    refine ExecLe.pop_cons (b := true) h (ExecLe.pop_cons (b := true) (s := rest) (by simp) ?_)
    refine ((ExecLe.push a' true _).seq_norm ((ExecLe.push a' true _).seq_norm
      (gpv_cast_st ha ?_))).cast rfl (by omega)
    funext j; simp only [update_apply, ic]; split_ifs <;> simp_all

/-! ## The three row loops -/

theorem gpv_mem_cons {x : SatSym} {r : List SatSym} (hs : sep ∉ x :: r) : x ≠ sep ∧ sep ∉ r :=
  ⟨fun e => hs (e ▸ List.mem_cons_self ..), fun e => hs (List.mem_cons_of_mem _ e)⟩

theorem gpv_ex_rowP (a a' k : ℕ) (l : Str) (h1 : a ≠ a') (h2 : a ≠ k) (h3 : a' ≠ k) :
    ∀ (r : List SatSym) (rest : Str) (σ : ℕ → Str), sep ∉ r →
    σ a = r.flatMap ic ++ false :: false :: rest →
    ExecLe (gpv_rowL a a' (pushList k l)) σ
      (.norm (update (update (update σ a rest) a'
        ((r.flatMap ic ++ [false, false]).reverse ++ σ a'))
        k ((List.replicate r.length l).flatten ++ σ k)))
      ((l.length + 5) * r.length + 5)
  | [], rest, σ, _, h => by
    refine (ExecLe.loop_brk (gpv_ex_rowB_sep a a' _ h1 σ rest (by simpa using h))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | x :: r, rest, σ, hs, h => by
    obtain ⟨hx, hr⟩ := gpv_mem_cons hs
    set σ1 := update (update (update σ a (r.flatMap ic ++ false :: false :: rest)) a'
      ((ic x).reverse ++ σ a')) k (l ++ σ k)
    have hb : ExecLe (gpv_rowB a a' (pushList k l)) σ (.norm σ1) (l.length + 1 + 4) := by
      refine gpv_ex_rowB_sym a a' _ h1 σ _ x hx (by simpa using h)
        ((ExecLe.of (exec_pushList k l _)).cast ?_ le_rfl)
      rw [update_of_ne (Ne.symm h3), update_of_ne (Ne.symm h2)]
    have ih := gpv_ex_rowP a a' k l h1 h2 h3 r rest σ1 hr
      (by simp [σ1, update_of_ne h2, update_of_ne h1])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [List.length_cons]; ring_nf; omega)
    congr 1; funext j; simp only [σ1, update_apply]
    split_ifs <;> simp_all [List.replicate_succ']

theorem gpv_ex_mv1 (p q : ℕ) (hpq : p ≠ q) (σ : ℕ → Str) :
    ExecLe (gpv_mv1 p q) σ (.norm (update (update σ p ((σ p).drop 1)) q ((σ p).take 1 ++ σ q)))
      2 := by
  rcases hp : σ p with _ | ⟨b, L⟩
  · refine (ExecLe.pop_nil hp (ExecLe.skip _)).cast ?_ le_rfl
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  · refine ExecLe.pop_cons hp ?_
    cases b
    · refine (ExecLe.push q false _).cast ?_ le_rfl
      congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
    · refine (ExecLe.push q true _).cast ?_ le_rfl
      congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all

theorem gpv_take_drop_one (L X : Str) (n : ℕ) :
    ((L.drop 1).take n).reverse ++ (L.take 1 ++ X) = (L.take (n + 1)).reverse ++ X := by
  cases L <;> simp

theorem gpv_ex_rowM (a a' p q : ℕ) (h1 : a ≠ a') (h2 : a ≠ p) (h3 : a ≠ q) (h4 : a' ≠ p)
    (h5 : a' ≠ q) (h6 : p ≠ q) :
    ∀ (r : List SatSym) (rest : Str) (σ : ℕ → Str), sep ∉ r →
    σ a = r.flatMap ic ++ false :: false :: rest →
    ExecLe (gpv_rowL a a' (gpv_mv1 p q)) σ
      (.norm (update (update (update (update σ a rest) a'
        ((r.flatMap ic ++ [false, false]).reverse ++ σ a'))
        p ((σ p).drop r.length)) q (((σ p).take r.length).reverse ++ σ q)))
      (6 * r.length + 5)
  | [], rest, σ, _, h => by
    refine (ExecLe.loop_brk (gpv_ex_rowB_sep a a' _ h1 σ rest (by simpa using h))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | x :: r, rest, σ, hs, h => by
    obtain ⟨hx, hr⟩ := gpv_mem_cons hs
    set σ0 := update (update σ a (r.flatMap ic ++ false :: false :: rest)) a'
      ((ic x).reverse ++ σ a')
    have e0p : σ0 p = σ p := by simp [σ0, update_of_ne (Ne.symm h4), update_of_ne (Ne.symm h2)]
    have e0q : σ0 q = σ q := by simp [σ0, update_of_ne (Ne.symm h5), update_of_ne (Ne.symm h3)]
    set σ1 := update (update σ0 p ((σ p).drop 1)) q ((σ p).take 1 ++ σ q)
    have hb : ExecLe (gpv_rowB a a' (gpv_mv1 p q)) σ (.norm σ1) (2 + 4) := by
      refine gpv_ex_rowB_sym a a' _ h1 σ _ x hx (by simpa using h) ?_
      have := gpv_ex_mv1 p q h6 σ0
      rwa [e0p, e0q] at this
    have ih := gpv_ex_rowM a a' p q h1 h2 h3 h4 h5 h6 r rest σ1 hr
      (by simp [σ1, σ0, update_of_ne h3, update_of_ne h2, update_of_ne h1])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [List.length_cons]; ring_nf; omega)
    congr 1
    have e1p : σ1 p = (σ p).drop 1 := by simp [σ1, update_of_ne h6]
    have e1q : σ1 q = (σ p).take 1 ++ σ q := by simp [σ1]
    rw [e1p, e1q, List.drop_drop, gpv_take_drop_one]
    funext j; simp only [σ1, σ0, update_apply]
    split_ifs <;> simp_all [Nat.add_comm]

theorem gpv_ex_rowBud (a a' k : ℕ) (h1 : a ≠ a') (h2 : a ≠ k) (h3 : a' ≠ k) :
    ∀ (r : List SatSym) (rest : Str) (σ : ℕ → Str) (m : ℕ), sep ∉ r →
    σ a = r.flatMap ic ++ false :: false :: rest → σ k = List.replicate m true →
    ExecLe (gpv_rowL a a' (gpv_bud k)) σ
      (if r.length ≤ m then .norm (update (update (update σ a rest) a'
        ((r.flatMap ic ++ [false, false]).reverse ++ σ a'))
        k (List.replicate (m - r.length) true)) else .halt false)
      (6 * r.length + 5)
  | [], rest, σ, m, _, h, hk => by
    refine (ExecLe.loop_brk (gpv_ex_rowB_sep a a' _ h1 σ rest (by simpa using h))).cast ?_
      (by simp)
    simp only [List.length_nil, Nat.zero_le, if_true, Nat.sub_zero]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | x :: r, rest, σ, m, hs, h, hk => by
    obtain ⟨hx, hr⟩ := gpv_mem_cons hs
    set σ0 := update (update σ a (r.flatMap ic ++ false :: false :: rest)) a'
      ((ic x).reverse ++ σ a')
    have e0k : σ0 k = List.replicate m true := by
      simp [σ0, update_of_ne (Ne.symm h3), update_of_ne (Ne.symm h2), hk]
    rcases m with _ | m
    · have hb : ExecLe (gpv_rowB a a' (gpv_bud k)) σ (.halt false) (2 + 4) :=
        gpv_ex_rowB_sym a a' _ h1 σ _ x hx (by simpa using h)
          (ExecLe.pop_nil (by simpa using e0k) (ExecLe.halt false _))
      refine (ExecLe.loop_halt hb).cast (by rw [if_neg (by simp)]) (by simp only [List.length_cons]; omega)
    · set σ1 := update σ0 k (List.replicate m true)
      have hb : ExecLe (gpv_rowB a a' (gpv_bud k)) σ (.norm σ1) (2 + 4) :=
        gpv_ex_rowB_sym a a' _ h1 σ _ x hx (by simpa using h)
          (ExecLe.pop_cons (b := true) (s := List.replicate m true) e0k (ExecLe.skip _))
      have ih := gpv_ex_rowBud a a' k h1 h2 h3 r rest σ1 m hr
        (by simp [σ1, σ0, update_of_ne h2, update_of_ne h1]) (by simp [σ1])
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [List.length_cons]; ring_nf; omega)
      simp only [List.length_cons, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      split_ifs
      · congr 1; funext j; simp only [σ1, σ0, update_apply]
        split_ifs <;> simp_all
      · rfl

/-! ## Pops with a default, rows of a list -/

/-- Pop with default `false` on an empty stack. -/
theorem gpv_popD {k : ℕ} {cf ct : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h : ExecLe (if (σ k).headD false then ct else cf) (update σ k (σ k).tail) r T) :
    ExecLe (.pop k cf cf ct) σ r (T + 1) := by
  cases hk : σ k with
  | nil =>
    rw [hk] at h
    simp only [List.headD_nil, Bool.false_eq_true, if_false, List.tail_nil] at h
    rw [← hk, update_eq_self] at h
    exact ExecLe.pop_nil hk h
  | cons b l =>
    rw [hk] at h
    exact ExecLe.pop_cons hk (by cases b <;> simpa using h)

@[simp] theorem gpv_enc_nil : enc [] = [] := rfl

theorem gpv_enc_append (L₁ L₂ : List (List SatSym)) : enc (L₁ ++ L₂) = enc L₁ ++ enc L₂ := by
  simp [enc]

theorem gpv_take_succ {α : Type} (l : List α) (m : ℕ) : l.take (m + 1) = l.take 1 ++ l.tail.take m := by
  cases l <;> simp

theorem gpv_drop_succ {α : Type} (l : List α) (m : ℕ) : l.drop (m + 1) = l.tail.drop m := by
  cases l <;> simp

theorem gpv_ex_rowsP (a a' k : ℕ) (l : Str) (h1 : a ≠ a') (h2 : a ≠ k) (h3 : a' ≠ k)
    (rows : List (List SatSym)) (σ : ℕ → Str) (hs : ∀ r ∈ rows, sep ∉ r) (h : σ a = enc rows) :
    ExecLe (gpv_rowL a a' (pushList k l)) σ
      (.norm (update (update (update σ a (enc rows.tail)) a' ((enc (rows.take 1)).reverse ++ σ a'))
        k ((List.replicate (rows.headD []).length l).flatten ++ σ k)))
      ((l.length + 5) * (rows.headD []).length + 5) := by
  rcases rows with _ | ⟨r, rows⟩
  · refine (ExecLe.loop_brk (gpv_ex_rowB_nil a a' _ σ (by simpa [enc] using h))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [enc]
  · refine (gpv_ex_rowP a a' k l h1 h2 h3 r (enc rows) σ (hs r (by simp))
      (by rw [h, enc_cons])).cast ?_ (by simp)
    simp [enc_cons]

theorem gpv_ex_rowsM (a a' p q : ℕ) (h1 : a ≠ a') (h2 : a ≠ p) (h3 : a ≠ q) (h4 : a' ≠ p)
    (h5 : a' ≠ q) (h6 : p ≠ q)
    (rows : List (List SatSym)) (σ : ℕ → Str) (hs : ∀ r ∈ rows, sep ∉ r) (h : σ a = enc rows) :
    ExecLe (gpv_rowL a a' (gpv_mv1 p q)) σ
      (.norm (update (update (update (update σ a (enc rows.tail)) a'
        ((enc (rows.take 1)).reverse ++ σ a'))
        p ((σ p).drop (rows.headD []).length)) q (((σ p).take (rows.headD []).length).reverse ++ σ q)))
      (6 * (rows.headD []).length + 5) := by
  rcases rows with _ | ⟨r, rows⟩
  · refine (ExecLe.loop_brk (gpv_ex_rowB_nil a a' _ σ (by simpa [enc] using h))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [enc]
  · refine (gpv_ex_rowM a a' p q h1 h2 h3 h4 h5 h6 r (enc rows) σ (hs r (by simp))
      (by rw [h, enc_cons])).cast ?_ (by simp)
    simp [enc_cons]

theorem gpv_ex_rowsBud (a a' k : ℕ) (h1 : a ≠ a') (h2 : a ≠ k) (h3 : a' ≠ k)
    (rows : List (List SatSym)) (σ : ℕ → Str) (m : ℕ) (hs : ∀ r ∈ rows, sep ∉ r)
    (h : σ a = enc rows) (hk : σ k = List.replicate m true) :
    ExecLe (gpv_rowL a a' (gpv_bud k)) σ
      (if (rows.headD []).length ≤ m then .norm (update (update (update σ a (enc rows.tail)) a'
        ((enc (rows.take 1)).reverse ++ σ a'))
        k (List.replicate (m - (rows.headD []).length) true)) else .halt false)
      (6 * (rows.headD []).length + 5) := by
  rcases rows with _ | ⟨r, rows⟩
  · refine (ExecLe.loop_brk (gpv_ex_rowB_nil a a' _ σ (by simpa [enc] using h))).cast ?_
      (by simp)
    simp only [List.headD_nil, List.length_nil, Nat.zero_le, if_true, Nat.sub_zero]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [enc]
  · refine (gpv_ex_rowBud a a' k h1 h2 h3 r (enc rows) σ m (hs r (by simp))
      (by rw [h, enc_cons]) hk).cast ?_ (by simp)
    simp [enc_cons]

end Pnp.Karp.GraphPart
