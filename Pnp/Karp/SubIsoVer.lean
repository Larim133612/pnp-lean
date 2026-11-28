import Pnp.Karp.SubIso
import Pnp.Karp.HamNP

/-!
# SUBGRAPH ISOMORPHISM ∈ NP: frame lemma and extended stack layout

Commands using only stacks `< B` (and no calls) run unchanged when the stacks `≥ B` hold
arbitrary data (`siv_frame`).  The verifier uses the record `hv_HS` of the HAMILTONIAN CYCLE
verifier (stacks `0 … 18`) and five more stacks `19 … 23` (`siv_S`).
-/

namespace Pnp.Karp.SubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- All stacks of `c` are `< B` and `c` has no calls. -/
def siv_ok (B : ℕ) : Cmd → Bool
  | .push k _ => decide (k < B)
  | .pop k a b c => decide (k < B) && siv_ok B a && siv_ok B b && siv_ok B c
  | .seq c d => siv_ok B c && siv_ok B d
  | .skip => true
  | .halt _ => true
  | .brk => true
  | .loop c => siv_ok B c
  | .call _ _ _ _ => false

/-- The stacks `σ` below `B`, `e` from `B` on. -/
def siv_gl (B : ℕ) (σ e : ℕ → Str) : ℕ → Str := fun j => if j < B then σ j else e j

def siv_glR (B : ℕ) (e : ℕ → Str) : Res → Res
  | .norm σ => .norm (siv_gl B σ e)
  | .brk σ => .brk (siv_gl B σ e)
  | .halt b => .halt b

theorem siv_gl_lt {B k : ℕ} (hk : k < B) (σ e : ℕ → Str) : siv_gl B σ e k = σ k := if_pos hk

theorem siv_gl_update {B k : ℕ} (hk : k < B) (σ e : ℕ → Str) (v : Str) :
    update (siv_gl B σ e) k v = siv_gl B (update σ k v) e := by
  funext j; unfold siv_gl
  by_cases hj : j = k
  · subst hj; simp [hk]
  · rw [update_of_ne hj]; split_ifs <;> simp [update_of_ne hj]

theorem siv_frame {B : ℕ} (e : ℕ → Str) {c : Cmd} {σ : ℕ → Str} {r : Res} {t : ℕ}
    (h : Exec c σ r t) : siv_ok B c = true → Exec c (siv_gl B σ e) (siv_glR B e r) t := by
  induction h with
  | push k b σ =>
    intro hc
    simp only [siv_ok, decide_eq_true_eq] at hc
    have := Exec.push k b (siv_gl B σ e)
    rwa [siv_gl_lt hc, siv_gl_update hc] at this
  | pop_nil hk _ ih =>
    intro hc
    simp only [siv_ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact Exec.pop_nil (by rw [siv_gl_lt hc.1.1.1]; exact hk) (ih hc.1.1.2)
  | @pop_cons k cn cf ct σ b s r t hk _ ih =>
    intro hc
    simp only [siv_ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine Exec.pop_cons (by rw [siv_gl_lt hc.1.1.1]; exact hk) ?_
    rw [siv_gl_update hc.1.1.1]
    exact ih (by cases b <;> simp [hc])
  | seq_norm _ _ ih1 ih2 =>
    intro hc
    simp only [siv_ok, Bool.and_eq_true] at hc
    exact Exec.seq_norm (ih1 hc.1) (ih2 hc.2)
  | seq_brk _ ih =>
    intro hc
    simp only [siv_ok, Bool.and_eq_true] at hc
    exact Exec.seq_brk (ih hc.1)
  | seq_halt _ ih =>
    intro hc
    simp only [siv_ok, Bool.and_eq_true] at hc
    exact Exec.seq_halt (ih hc.1)
  | skip σ => intro _; exact Exec.skip _
  | halt b σ => intro _; exact Exec.halt b _
  | brk σ => intro _; exact Exec.brk _
  | loop_norm _ _ ih1 ih2 =>
    intro hc
    exact Exec.loop_norm (ih1 hc) (ih2 hc)
  | loop_brk _ ih => intro hc; exact Exec.loop_brk (ih hc)
  | loop_halt _ ih => intro hc; exact Exec.loop_halt (ih hc)
  | call _ _ _ _ => intro hc; simp [siv_ok] at hc

theorem siv_frameLe {B : ℕ} (e : ℕ → Str) {c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (hc : siv_ok B c = true) (h : ExecLe c σ r T) :
    ExecLe c (siv_gl B σ e) (siv_glR B e r) T := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, ht, siv_frame e h hc⟩

/-! ## The extended record -/

structure siv_S where
  b : hv_HS
  NH : Str
  C0 : Str
  RS : Str
  K2 : Str
  DC : Str

def siv_S.ex (s : siv_S) : ℕ → Str := fun j =>
  if j = 19 then s.NH else if j = 20 then s.C0 else if j = 21 then s.RS else
  if j = 22 then s.K2 else if j = 23 then s.DC else []

def siv_S.st (s : siv_S) : ℕ → Str := siv_gl 19 s.b.st s.ex

theorem siv_fold (s : siv_S) (t : hv_HS) : siv_gl 19 t.st s.ex = {s with b := t}.st := rfl

theorem siv_lift {c : Cmd} (hc : siv_ok 19 c = true) {s : siv_S} {r : Res} {T : ℕ}
    (h : ExecLe c s.b.st r T) : ExecLe c s.st (siv_glR 19 s.ex r) T :=
  siv_frameLe s.ex hc h

@[simp] theorem siv_glR_norm (s : siv_S) (t : hv_HS) :
    siv_glR 19 s.ex (.norm t.st) = .norm {s with b := t}.st := rfl
@[simp] theorem siv_glR_halt (e : ℕ → Str) (b : Bool) : siv_glR 19 e (.halt b) = .halt b := rfl

theorem siv_glR_ite (e : ℕ → Str) (p : Prop) [Decidable p] (a b : Res) :
    siv_glR 19 e (if p then a else b) = if p then siv_glR 19 e a else siv_glR 19 e b := by
  split_ifs <;> rfl

section St
variable (s : siv_S) (v : Str)
theorem siv_st_lo {j : ℕ} (hj : j < 19) : s.st j = s.b.st j := siv_gl_lt hj _ _
@[simp] theorem siv_st0 : s.st 0 = s.b.R := rfl
@[simp] theorem siv_st1 : s.st 1 = s.b.M := rfl
@[simp] theorem siv_st2 : s.st 2 = s.b.P := rfl
@[simp] theorem siv_st3 : s.st 3 = s.b.Q := rfl
@[simp] theorem siv_st4 : s.st 4 = s.b.N := rfl
@[simp] theorem siv_st5 : s.st 5 = s.b.I := rfl
@[simp] theorem siv_st6 : s.st 6 = s.b.X := rfl
@[simp] theorem siv_st7 : s.st 7 = s.b.Y := rfl
@[simp] theorem siv_st8 : s.st 8 = s.b.Z := rfl
@[simp] theorem siv_st9 : s.st 9 = s.b.S := rfl
@[simp] theorem siv_st10 : s.st 10 = s.b.T := rfl
@[simp] theorem siv_st11 : s.st 11 = s.b.K := rfl
@[simp] theorem siv_st14 : s.st 14 = s.b.H := rfl
@[simp] theorem siv_st19 : s.st 19 = s.NH := rfl
@[simp] theorem siv_st20 : s.st 20 = s.C0 := rfl
@[simp] theorem siv_st21 : s.st 21 = s.RS := rfl
@[simp] theorem siv_st22 : s.st 22 = s.K2 := rfl
@[simp] theorem siv_st23 : s.st 23 = s.DC := rfl

theorem siv_u_lo {j : ℕ} (hj : j < 19) : update s.st j v = siv_gl 19 (update s.b.st j v) s.ex :=
  siv_gl_update hj _ _ _

local macro "svx" : tactic =>
  `(tactic| (funext j; simp only [siv_S.st, siv_gl, siv_S.ex, update_apply]; split_ifs <;> first | rfl | omega))

@[simp] theorem siv_u0 : update s.st 0 v = {s with b := {s.b with R := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u0]; rfl
@[simp] theorem siv_u1 : update s.st 1 v = {s with b := {s.b with M := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u1]; rfl
@[simp] theorem siv_u2 : update s.st 2 v = {s with b := {s.b with P := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u2]; rfl
@[simp] theorem siv_u3 : update s.st 3 v = {s with b := {s.b with Q := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u3]; rfl
@[simp] theorem siv_u5 : update s.st 5 v = {s with b := {s.b with I := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u5]; rfl
@[simp] theorem siv_u6 : update s.st 6 v = {s with b := {s.b with X := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u6]; rfl
@[simp] theorem siv_u7 : update s.st 7 v = {s with b := {s.b with Y := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u7]; rfl
@[simp] theorem siv_u8 : update s.st 8 v = {s with b := {s.b with Z := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u8]; rfl
@[simp] theorem siv_u10 : update s.st 10 v = {s with b := {s.b with T := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u10]; rfl
@[simp] theorem siv_u14 : update s.st 14 v = {s with b := {s.b with H := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u14]; rfl
@[simp] theorem siv_u19 : update s.st 19 v = {s with NH := v}.st := by svx
@[simp] theorem siv_u20 : update s.st 20 v = {s with C0 := v}.st := by svx
@[simp] theorem siv_u21 : update s.st 21 v = {s with RS := v}.st := by svx
@[simp] theorem siv_u22 : update s.st 22 v = {s with K2 := v}.st := by svx
@[simp] theorem siv_u23 : update s.st 23 v = {s with DC := v}.st := by svx
end St


/-! ## Parsing: the header row, skipping rows -/

def siv_hdB : Cmd :=
  .pop 1 (.halt false) (.pop 1 (.halt false) .brk (.push 19 true))
    (.pop 1 (.halt false) (.push 19 true) (.push 19 true))

/-- Count the symbols of the first row of `M` into `NH`. -/
def siv_hdL : Cmd := .loop siv_hdB

theorem siv_ex_hdL (Q : Str) : ∀ (r : List SatSym) (s : siv_S), sep ∉ r →
    s.b.M = r.flatMap ic ++ false :: false :: Q →
    ExecLe siv_hdL s.st
      (.norm {s with b := {s.b with M := Q}, NH := List.replicate r.length true ++ s.NH}.st)
      (3 * r.length + 3)
  | [], s, _, hM => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hM])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.brk _)))).cast ?_ (by simp)
    simp
  | x :: r, s, hr, hM => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set M1 := r.flatMap ic ++ false :: false :: Q
    have ih := siv_ex_hdL Q r {s with b := {s.b with M := M1}, NH := true :: s.NH} hr' rfl
    have hb : ExecLe siv_hdB s.st (.norm {s with b := {s.b with M := M1}, NH := true :: s.NH}.st) 3 := by
      unfold siv_hdB
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        exact ExecLe.pop_cons (b := false) (s := true :: M1)
          (by simp [hM, ic, M1]) (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            ((ExecLe.push 19 true _).cast (by simp) le_rfl))
      | pos =>
        exact ExecLe.pop_cons (b := true) (s := false :: M1)
          (by simp [hM, ic, M1]) (ExecLe.pop_cons (b := false) (s := M1) (by simp)
            ((ExecLe.push 19 true _).cast (by simp) le_rfl))
      | neg =>
        exact ExecLe.pop_cons (b := true) (s := true :: M1)
          (by simp [hM, ic, M1]) (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            ((ExecLe.push 19 true _).cast (by simp) le_rfl))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [List.replicate_succ']

theorem siv_ex_hdL_nil (s : siv_S) (hM : s.b.M = []) : ExecLe siv_hdL s.st (.halt false) 2 :=
  ExecLe.loop_halt (ExecLe.pop_nil (by simp [hM]) (ExecLe.halt false _))

def siv_skB (k : ℕ) : Cmd := .pop k .brk (.pop k .brk .brk .skip) (.pop k .brk .skip .skip)

/-- Skip one row of the code on stack `k`. -/
def siv_skR (k : ℕ) : Cmd := .loop (siv_skB k)

theorem siv_ex_skR (k : ℕ) (Q : Str) : ∀ (r : List SatSym) (σ : ℕ → Str), sep ∉ r →
    σ k = r.flatMap ic ++ false :: false :: Q →
    ExecLe (siv_skR k) σ (.norm (update σ k Q)) (3 * r.length + 3)
  | [], σ, _, hk => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hk])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.brk _)))).cast ?_ (by simp)
    simp
  | x :: r, σ, hr, hk => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have ih := siv_ex_skR k Q r (update σ k (r.flatMap ic ++ false :: false :: Q)) hr' (by simp)
    have hb : ExecLe (siv_skB k) σ
        (.norm (update σ k (r.flatMap ic ++ false :: false :: Q))) 3 := by
      unfold siv_skB
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        exact ExecLe.pop_cons (b := false) (s := true :: (r.flatMap ic ++ false :: false :: Q))
          (by simp [hk, ic]) (ExecLe.pop_cons (b := true) (s := r.flatMap ic ++ false :: false :: Q) (by simp)
            ((ExecLe.skip _).cast (by simp) le_rfl))
      | pos =>
        exact ExecLe.pop_cons (b := true) (s := false :: (r.flatMap ic ++ false :: false :: Q))
          (by simp [hk, ic]) (ExecLe.pop_cons (b := false) (s := r.flatMap ic ++ false :: false :: Q) (by simp)
            ((ExecLe.skip _).cast (by simp) le_rfl))
      | neg =>
        exact ExecLe.pop_cons (b := true) (s := true :: (r.flatMap ic ++ false :: false :: Q))
          (by simp [hk, ic]) (ExecLe.pop_cons (b := true) (s := r.flatMap ic ++ false :: false :: Q) (by simp)
            ((ExecLe.skip _).cast (by simp) le_rfl))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp

theorem siv_ex_skR_nil (k : ℕ) (σ : ℕ → Str) (hk : σ k = []) :
    ExecLe (siv_skR k) σ (.norm σ) 2 :=
  ExecLe.loop_brk (ExecLe.pop_nil hk (ExecLe.brk _))

theorem siv_length_enc_cons (r : List SatSym) (L : List (List SatSym)) :
    (enc (r :: L)).length = 2 * r.length + 2 + (enc L).length := by
  rw [enc_cons, List.length_append, length_flatMap_ic]; simp; omega

/-- Skipping a row of `enc rs`. -/
theorem siv_ex_skR_enc (k : ℕ) (rs : List (List SatSym)) (hs : ∀ r ∈ rs, sep ∉ r)
    (σ : ℕ → Str) (hk : σ k = enc rs) :
    ExecLe (siv_skR k) σ (.norm (update σ k (enc rs.tail))) (3 * (enc rs).length + 3) := by
  rcases rs with _ | ⟨r, rs⟩
  · exact (siv_ex_skR_nil k σ hk).cast (by simp [← hk]) (by omega)
  · rw [enc_cons] at hk
    refine (siv_ex_skR k _ r σ (hs r (by simp)) hk).cast rfl ?_
    rw [siv_length_enc_cons]; omega

def siv_skMB : Cmd := .pop 22 .brk (siv_skR 1) (siv_skR 1)

/-- Skip `|K2|` rows of `M`. -/
def siv_skM : Cmd := .loop siv_skMB

theorem siv_enc_sep (rs : List (List SatSym)) (hs : ∀ r ∈ rs, sep ∉ r) (m : ℕ) :
    ∀ r ∈ rs.drop m, sep ∉ r := fun r hr => hs r (List.mem_of_mem_drop hr)

theorem siv_length_enc_drop : ∀ (rs : List (List SatSym)) (m : ℕ),
    (enc (rs.drop m)).length ≤ (enc rs).length
  | [], m => by simp
  | r :: rs, 0 => le_rfl
  | r :: rs, m + 1 => by
    simp only [List.drop_succ_cons]; rw [siv_length_enc_cons]
    have := siv_length_enc_drop rs m; omega

theorem siv_ex_skM (L : ℕ) : ∀ (m : ℕ) (rs : List (List SatSym)) (s : siv_S),
    (∀ r ∈ rs, sep ∉ r) → (enc rs).length ≤ L → s.K2 = List.replicate m true →
    s.b.M = enc rs →
    ExecLe siv_skM s.st (.norm {s with K2 := [], b := {s.b with M := enc (rs.drop m)}}.st)
      ((m + 1) * (3 * L + 5))
  | 0, rs, s, _, _, hK, hM => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast ?_ (by omega)
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; simp only at hK hM; subst hK; simp [← hM]
  | m + 1, rs, s, hs, hL, hK, hM => by
    have h1 := siv_ex_skR_enc 1 rs hs {s with K2 := List.replicate m true}.st (by simpa using hM)
    simp only [siv_u1] at h1
    have ih := siv_ex_skM L m rs.tail {s with K2 := List.replicate m true, b := {s.b with M := enc rs.tail}}
      (fun r hr => hs r (List.mem_of_mem_tail hr))
      (le_trans (by simpa using siv_length_enc_drop rs 1) hL) rfl rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate m true)
      (by simp [hK, List.replicate_succ]) (by simpa using h1)) ih).cast ?_ ?_
    · simp [List.drop_tail]
    · simp only [siv_S.st] at *; nlinarith


/-! ## The inner loop -/

/-- The code of the rest `o` of the current pattern row (`none`: no row), then `Q`. -/
def siv_pc : Option (List SatSym) → Str → Str
  | none, _ => []
  | some r, Q => r.flatMap ic ++ false :: false :: Q

/-- The next entry of the current pattern row. -/
def siv_hd : Option (List SatSym) → SatSym
  | none => zero
  | some r => r.headD zero

/-- Check that the entry `X → Y` of the host graph is `pos`. -/
def siv_chk : Cmd := .seq (hv_scanP 6 7) (.pop 14 (.halt false) (.halt false) .skip)

/-- Read the next pattern entry; if it is `pos` (and `chk`), check the host edge. -/
def siv_sym (chk : Bool) : Cmd :=
  .pop 2 .skip (.pop 2 .skip (.seq (.push 2 false) (.push 2 false)) .skip)
    (.pop 2 .skip (if chk then siv_chk else .skip) .skip)

/-- The scan invariant. -/
structure siv_ScI (G : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hM : s.M = enc G
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hT : s.T = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []

/-- Cost of a host-edge check. -/
def siv_Tc (n Lm Ts : ℕ) : ℕ := 5 * Lm + 26 * n + Ts + 30

theorem siv_ex_chk (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (s : siv_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe siv_chk s.st (if hv_goS s.b.Y G s.b.X then .norm s.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  have h1 := siv_lift (c := hv_scanP 6 7) (by decide) (s := s)
    (hv_ex_scan67 G n s.b false hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT (by simp [hi.hH, CookLevin.fl])
      hi.hRF hi.hCT hX hY)
  simp only [siv_glR_norm, Bool.false_or] at h1
  unfold siv_chk siv_Tc
  cases hg : hv_goS s.b.Y G s.b.X
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _))).cast (by simp)
      (by omega)
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (ExecLe.skip _))).cast ?_ (by omega)
    simp only [if_true, siv_u14]
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; have := hi.hH; cases b; simp_all

/-- The verdict of one entry. -/
def siv_okE (chk : Bool) (G : List (List SatSym)) (o : Option (List SatSym)) (X Y : Str) : Bool :=
  !(chk && isPos (siv_hd o)) || hv_goS Y G X

theorem siv_ex_sym (chk : Bool) (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : siv_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n)
    (hP : s.b.P = siv_pc o Q) :
    ExecLe (siv_sym chk) s.st
      (if siv_okE chk G o s.b.X s.b.Y then
        .norm {s with b := {s.b with P := siv_pc (o.map List.tail) Q}}.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G) + 3) := by
  unfold siv_sym siv_okE
  rcases o with _ | ⟨_ | ⟨x, r⟩⟩
  · simp only [siv_hd, isPos, Bool.and_false, Bool.not_false, Bool.true_or, if_true]
    refine (ExecLe.pop_nil (by simpa [siv_pc] using hP) (ExecLe.skip _)).cast ?_
      (by unfold siv_Tc; omega)
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [siv_pc]
  · simp only [siv_hd, List.headD_nil, isPos, Bool.and_false, Bool.not_false, Bool.true_or,
      if_true]
    have hc : ExecLe (if false = true then Cmd.skip else .seq (.push 2 false) (.push 2 false))
        (update (update s.st 2 (false :: Q)) 2 Q)
        (.norm {s with b := {s.b with P := siv_pc (Option.map List.tail (some [])) Q}}.st) 2 := by
      simp only [Bool.false_eq_true, if_false, siv_u2]
      refine ((ExecLe.push 2 false _).seq_norm (ExecLe.push 2 false _)).cast ?_ le_rfl
      simp only [siv_st2, siv_u2]
      rfl
    exact (ExecLe.pop_cons (b := false) (s := false :: Q) (by simpa [siv_pc] using hP)
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) hc)).cast rfl (by unfold siv_Tc; omega)
  · have hx : x ≠ sep := fun e => ho _ rfl (e ▸ List.mem_cons_self ..)
    set P1 := r.flatMap ic ++ false :: false :: Q
    have hP1 : s.b.P = ic x ++ P1 := by simp [hP, siv_pc, P1]
    have e1 : siv_pc (Option.map List.tail (some (x :: r))) Q = P1 := rfl
    rw [e1]
    cases x with
    | sep => exact absurd rfl hx
    | zero =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.and_false, Bool.not_false, Bool.true_or,
        if_true]
      exact (ExecLe.pop_cons (b := false) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (ExecLe.skip _))).cast
        (by simp) (by unfold siv_Tc; omega)
    | neg =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.and_false, Bool.not_false, Bool.true_or,
        if_true]
      exact (ExecLe.pop_cons (b := true) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (ExecLe.skip _))).cast
        (by simp) (by unfold siv_Tc; omega)
    | pos =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.and_true]
      cases chk
      · simp only [Bool.not_false, Bool.true_or, if_true, Bool.false_eq_true, if_false]
        exact (ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP1, ic])
          (ExecLe.pop_cons (b := false) (s := P1) (by simp) (ExecLe.skip _))).cast
          (by simp) (by unfold siv_Tc; omega)
      · simp only [Bool.not_true, Bool.false_or, if_true]
        have hi' : siv_ScI G n {s.b with P := P1} := by
          obtain ⟨⟩ := hi; constructor <;> assumption
        have hc := siv_ex_chk G n hsep {s with b := {s.b with P := P1}} hi' hX hY
        have hc' : ExecLe (if false = true then Cmd.skip else siv_chk)
            (update (update s.st 2 (false :: P1)) 2 P1)
            (if hv_goS s.b.Y G s.b.X = true then .norm {s with b := {s.b with P := P1}}.st
              else .halt false) (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
          simp only [Bool.false_eq_true, if_false, siv_u2]
          exact hc.cast (by split_ifs <;> rfl) le_rfl
        exact (ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP1, ic])
          (ExecLe.pop_cons (b := false) (s := P1) (by simp) hc')).cast rfl (by omega)


/-- One step of the inner loop: read block `Y`, the diagonal bit and the pattern entry. -/
def siv_ib : Cmd :=
  .seq hv_takeN (.seq (.pop 23 (siv_sym true) (siv_sym true) (siv_sym false)) (drain 7))

def siv_Tib (n Lm Ts : ℕ) : ℕ := siv_Tc n Lm Ts + 12 * n + 20

theorem siv_ho_tail {o : Option (List SatSym)} (ho : ∀ r, o = some r → sep ∉ r) :
    ∀ r, o.map List.tail = some r → sep ∉ r := by
  intro r hr
  rcases o with _ | o
  · simp at hr
  · simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    exact fun h => ho o rfl (List.mem_of_mem_tail h)

theorem siv_ex_p23 (t : siv_S) (D : Str) (F : Bool → Str → Res) (T : ℕ)
    (hs : ∀ chk D', ExecLe (siv_sym chk) {t with DC := D'}.st (F chk D') T) :
    ExecLe (.pop 23 (siv_sym true) (siv_sym true) (siv_sym false)) {t with DC := D}.st
      (F (!(D.headD false)) D.tail) (T + 1) := by
  rcases D with _ | ⟨d, D⟩
  · exact ExecLe.pop_nil (by simp) (hs true [])
  · refine ExecLe.pop_cons (b := d) (s := D) (by simp) ?_
    simp only [siv_u23]
    cases d
    · exact hs true D
    · exact hs false D

theorem siv_ex_ib (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : siv_S)
    (hi : siv_ScI G n s.b) (hN : s.b.N = List.replicate n true) (hK : s.b.K = [])
    (hY : s.b.Y = []) (hX : s.b.X.length ≤ n) (hP : s.b.P = siv_pc o Q) :
    ExecLe siv_ib s.st
      (if siv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) then
        .norm {s with b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q},
                      DC := s.DC.tail}.st else .halt false)
      (siv_Tib n s.b.M.length (hv_Tsc n G)) := by
  have h1 := siv_lift (c := hv_takeN) (by decide) (s := s) (hv_ex_takeN n s.b hN hK hi.hT hY)
  simp only [siv_glR_norm] at h1
  set s1 : siv_S := {s with b := {s.b with R := s.b.R.drop n, Y := hv_tk n s.b.R}}
  have hi1 : siv_ScI G n s1.b := by obtain ⟨⟩ := hi; constructor <;> assumption
  have hs := fun chk (D : Str) => siv_ex_sym chk G n hsep o ho Q {s1 with DC := D} hi1 hX
    (by simp [s1, hv_length_tk]) hP
  have h2 : ExecLe (.pop 23 (siv_sym true) (siv_sym true) (siv_sym false)) s1.st
      (if siv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) then
        .norm {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail}.st
        else .halt false) (siv_Tc n s.b.M.length (hv_Tsc n G) + 4) := by
    have := siv_ex_p23 s1 s.DC (fun chk D => if siv_okE chk G o s.b.X (hv_tk n s.b.R) then
        .norm {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := D}.st
        else .halt false) (siv_Tc n s.b.M.length (hv_Tsc n G) + 3)
        (fun chk D => (hs chk D).cast rfl le_rfl)
    exact this
  unfold siv_ib siv_Tib
  by_cases hok : siv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) = true
  · rw [if_pos hok] at h2 ⊢
    have h3 := hv_ex_drain 7
      {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail}.st
    simp only [siv_st7, siv_u7] at h3
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
    · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [s1]
    · simp [s1, hv_length_tk]; omega
  · rw [if_neg hok] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-- What the inner loop computes. -/
def siv_inF (G : List (List SatSym)) (n : ℕ) (X : Str) :
    ℕ → Str → Str → Option (List SatSym) → Bool
  | 0, _, _, _ => true
  | k + 1, R, D, o => siv_okE (!(D.headD false)) G o X (hv_tk n R) &&
      siv_inF G n X k (R.drop n) D.tail (o.map List.tail)

def siv_inL : Cmd := .loop (.pop 22 .brk siv_ib siv_ib)

theorem siv_map_drop (o : Option (List SatSym)) (k : ℕ) :
    (o.map List.tail).map (List.drop k) = o.map (List.drop (k + 1)) := by
  rcases o with _ | o
  · rfl
  · simp [List.drop_tail]

theorem siv_ex_inL (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (Q : Str) :
    ∀ (k : ℕ) (o : Option (List SatSym)) (s : siv_S), (∀ r, o = some r → sep ∉ r) →
    siv_ScI G n s.b → s.b.N = List.replicate n true → s.b.K = [] → s.b.Y = [] →
    s.b.X.length ≤ n → s.b.P = siv_pc o Q → s.K2 = List.replicate k true →
    ExecLe siv_inL s.st
      (if siv_inF G n s.b.X k s.b.R s.DC o then
        .norm {s with b := {s.b with R := s.b.R.drop (k * n), P := siv_pc (o.map (List.drop k)) Q},
                      DC := s.DC.drop k, K2 := []}.st else .halt false)
      ((k + 1) * (siv_Tib n s.b.M.length (hv_Tsc n G) + 1))
  | 0, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK2]) (ExecLe.brk _))).cast ?_
      (by unfold siv_Tib siv_Tc; omega)
    simp only [siv_inF, if_true]
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; rcases o with _ | o <;> simp_all [siv_pc]
  | k + 1, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    have hb := siv_ex_ib G n hsep o ho Q {s with K2 := List.replicate k true} hi hN hK hY hX hP
    simp only at hb
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe siv_ib {s with K2 := List.replicate k true}.st r T →
        ExecLe (.pop 22 .brk siv_ib siv_ib) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hK2, List.replicate_succ]) (by simpa using h)
    simp only [siv_inF]
    by_cases hok : siv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s' : siv_S := {s with K2 := List.replicate k true, b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail}
      have ih := siv_ex_inL G n hsep Q k (o.map List.tail) s' (siv_ho_tail ho)
        (by obtain ⟨⟩ := hi; constructor <;> assumption) hN hK hY hX rfl rfl
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp only [s', List.drop_drop, siv_map_drop, List.drop_tail]
        split_ifs
        · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all
            [show n + k * n = (k + 1) * n by ring, Nat.add_comm]
        · rfl
      · simp only [s']; nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      exact (ExecLe.loop_halt (hpre _ _ hb)).cast (by simp) (by nlinarith)


/-! ## The outer loop -/

/-- Read block `X`, check it against `S`. -/
def siv_obA : Cmd := .seq hv_takeN (.seq (hv_mvo 7 6) hv_permC)

theorem siv_ex_obA (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) (hY : s.Y = []) (hX : s.X = []) (hXC : s.XC = []) (hF : s.F = [])
    (hS : s.S.length = n) :
    ExecLe siv_obA s.st
      (if hv_permOk (hv_tk n s.R) s.S then
        .norm {s with R := s.R.drop n, X := hv_tk n s.R, S := hv_orV (hv_tk n s.R) s.S}.st
        else .halt false) (26 * n + 22) := by
  rcases s with ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩
  simp only at hN hK hT hY hX hXC hF hS ⊢
  subst hK hT hY hX hXC hF
  have h1 := hv_ex_takeN n ⟨R, M, P, Q, N, I, [], [], Z, S, [], [], [], [], H, RF, CT, CC, G⟩
    hN rfl rfl rfl
  simp only at h1
  have h2 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    (hv_HS.st ⟨R.drop n, M, P, Q, N, I, [], hv_tk n R, Z, S, [], [], [], [], H, RF, CT, CC, G⟩) rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil] at h2
  have h3 := hv_ex_permC ⟨R.drop n, M, P, Q, N, I, hv_tk n R, [], Z, S, [], [], [], [], H, RF, CT, CC, G⟩
    rfl rfl rfl (by simp [hS, hv_length_tk])
  simp only at h3
  unfold siv_obA
  split_ifs with hp
  · rw [if_pos hp] at h3
    exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by simp [hv_length_tk]; omega)
  · rw [if_neg hp] at h3
    exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by simp [hv_length_tk]; omega)

/-- One step of the outer loop. -/
def siv_ob : Cmd :=
  .seq siv_obA (.seq (hv_mvo 0 21) (.seq (copyVia 20 0 10) (.seq (copyVia 19 22 10)
    (.seq (copyVia 8 23 10) (.seq siv_inL (.seq (siv_skR 2) (.seq (drain 23) (.seq (drain 0)
      (.seq (hv_mvo 21 0) (.seq (.push 8 false) (drain 6)))))))))))

/-- The invariant of the outer loop (apart from `R`, `P`, `I`, `Z`, `S`). -/
structure siv_OI (G : List (List SatSym)) (n h : ℕ) (C : Str) (s : siv_S) : Prop where
  hsc : siv_ScI G n s.b
  hN : s.b.N = List.replicate n true
  hK : s.b.K = []
  hY : s.b.Y = []
  hX : s.b.X = []
  hXC : s.b.XC = []
  hF : s.b.F = []
  hS : s.b.S.length = n
  hNH : s.NH = List.replicate h true
  hC0 : s.C0 = C
  hRS : s.RS = []
  hK2 : s.K2 = []
  hDC : s.DC = []

theorem siv_pc_head (rs : List (List SatSym)) : siv_pc rs.head? (enc rs.tail) = enc rs := by
  rcases rs with _ | ⟨r, rs⟩
  · rfl
  · simp [siv_pc, enc_cons]

theorem siv_ex_skR_pc (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str)
    (hQ : o = none → Q = []) (σ : ℕ → Str) (hk : σ 2 = siv_pc o Q) :
    ExecLe (siv_skR 2) σ (.norm (update σ 2 Q)) (3 * (σ 2).length + 3) := by
  rcases o with _ | r
  · rw [hQ rfl]
    exact (siv_ex_skR_nil 2 σ (by simpa [siv_pc] using hk)).cast
      (by rw [← (show σ 2 = [] by simpa [siv_pc] using hk), update_eq_self]) (by omega)
  · refine (siv_ex_skR 2 Q r σ (ho r rfl) (by simpa [siv_pc] using hk)).cast rfl ?_
    rw [hk]; simp only [siv_pc, List.length_append, length_flatMap_ic, List.length_cons]; omega

/-- What the outer loop computes. -/
def siv_outF (G : List (List SatSym)) (n h : ℕ) (C : Str) :
    ℕ → Str → Str → Str → List (List SatSym) → Bool
  | 0, _, _, _, _ => true
  | m + 1, R, S, Z, rs =>
      (hv_permOk (hv_tk n R) S && siv_inF G n (hv_tk n R) h C Z rs.head?) &&
        siv_outF G n h C m (R.drop n) (hv_orV (hv_tk n R) S) (false :: Z) rs.tail

def siv_Tob (n h Lr LP Ti : ℕ) : ℕ := 30 * n + 20 * Lr + 20 * h + 3 * LP + 60 + (h + 1) * (Ti + 1)

theorem siv_length_pc_drop (o : Option (List SatSym)) (Q : Str) (k : ℕ) :
    (siv_pc (o.map (List.drop k)) Q).length ≤ (siv_pc o Q).length := by
  rcases o with _ | r
  · simp [siv_pc]
  · simp only [siv_pc, Option.map_some, List.length_append, length_flatMap_ic, List.length_cons,
      List.length_drop]
    omega

theorem siv_ex_ob (G : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ G, sep ∉ r)
    (Lr LP : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, sep ∉ r) (s : siv_S)
    (hi : siv_OI G n h C s) (hP : s.b.P = enc rs) (hZ : s.b.Z.length ≤ h)
    (hR : s.b.R.length ≤ Lr) (hC : C.length ≤ Lr) (hLP : (enc rs).length ≤ LP) :
    ExecLe siv_ob s.st
      (if (hv_permOk (hv_tk n s.b.R) s.b.S && siv_inF G n (hv_tk n s.b.R) h C s.b.Z rs.head?)
        then .norm {s with b := {s.b with R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z, P := enc rs.tail}}.st
        else .halt false)
      (siv_Tob n h Lr LP (siv_Tib n s.b.M.length (hv_Tsc n G))) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hK, hY, hX, hXC, hF, hS, hNH, hC0, hRS, hK2,
    hDC⟩ := hi
  rcases s with ⟨⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, GG⟩, NH, C0, RS, K2, DC⟩
  simp only at *
  subst M Q CC GG T H RF CT N K Y X XC F NH C0 RS K2 DC P
  have hA := siv_lift (c := siv_obA) (by decide)
    (s := ⟨⟨R, enc G, enc rs, [], List.replicate n true, I, [], [], Z, S, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C, [], [], []⟩)
    (siv_ex_obA n _ rfl rfl rfl rfl rfl rfl rfl hS)
  rw [siv_glR_ite] at hA
  simp only [siv_glR_norm, siv_glR_halt] at hA
  unfold siv_ob
  by_cases hp : hv_permOk (hv_tk n R) S = true
  swap
  · rw [if_neg hp] at hA
    rw [if_neg (by simp [hp])]
    exact (ExecLe.seq_halt hA).cast rfl (by unfold siv_Tob; omega)
  rw [if_pos hp] at hA
  set X1 := hv_tk n R
  set R1 := R.drop n
  set S1 := hv_orV X1 S
  let mk : Str → Str → Str → Str → Str → Str → siv_S := fun R P X RS K2 DC =>
    ⟨⟨R, enc G, P, [], List.replicate n true, I, X, [], Z, S1, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C, RS, K2, DC⟩
  have h2 : ExecLe (hv_mvo 0 21) (mk R1 (enc rs) X1 [] [] []).st
      (.norm (mk [] (enc rs) X1 R1 [] []).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 0) (b := 21) (by decide) (by decide) (by decide)
      (mk R1 (enc rs) X1 [] [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h3 : ExecLe (copyVia 20 0 10) (mk [] (enc rs) X1 R1 [] []).st
      (.norm (mk C (enc rs) X1 R1 [] []).st) (5 * C.length + 4) :=
    (hv_ex_copy (a := 20) (b := 0) (by decide) (by decide) (by decide)
      (mk [] (enc rs) X1 R1 [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h4 : ExecLe (copyVia 19 22 10) (mk C (enc rs) X1 R1 [] []).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) []).st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h5 : ExecLe (copyVia 8 23 10) (mk C (enc rs) X1 R1 (List.replicate h true) []).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) Z).st) (5 * Z.length + 4) :=
    (hv_ex_copy (a := 8) (b := 23) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 (List.replicate h true) []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h6 := siv_ex_inL G n hsep (enc rs.tail) h rs.head?
    (mk C (enc rs) X1 R1 (List.replicate h true) Z)
    (fun r hr => hrs r (List.mem_of_mem_head? hr)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    rfl (by simp [mk, X1, hv_length_tk]) (by simp [mk, siv_pc_head]) rfl
  simp only [mk] at h6
  have hR1 : R1.length ≤ Lr := by simp only [R1, List.length_drop]; omega
  unfold siv_Tob
  by_cases hin : siv_inF G n X1 h C Z rs.head? = true
  swap
  · rw [if_neg (by simpa using hin)] at h6
    rw [if_neg (by simp [hin])]
    refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (ExecLe.seq_halt h6)))))).cast rfl ?_
    generalize (h + 1) * (siv_Tib n (List.length (enc G)) (hv_Tsc n G) + 1) = W
    omega
  rw [if_pos (by simpa using hin)] at h6
  rw [if_pos (by simp [hp, hin])]
  set C1 := C.drop (h * n)
  set P1 := siv_pc (rs.head?.map (List.drop h)) (enc rs.tail)
  set D1 := Z.drop h
  have h6' : ExecLe siv_inL (mk C (enc rs) X1 R1 (List.replicate h true) Z).st
      (.norm (mk C1 P1 X1 R1 [] D1).st) ((h + 1) * (siv_Tib n (enc G).length (hv_Tsc n G) + 1)) :=
    h6.cast rfl le_rfl
  have hP1 : P1.length ≤ LP :=
    le_trans (by simpa [siv_pc_head] using siv_length_pc_drop rs.head? (enc rs.tail) h) hLP
  have h7 : ExecLe (siv_skR 2) (mk C1 P1 X1 R1 [] D1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] D1).st) (3 * P1.length + 3) :=
    (siv_ex_skR_pc _ (fun r hr => by
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
        exact fun hm => hrs r' (List.mem_of_mem_head? hr') (List.mem_of_mem_drop hm))
      (enc rs.tail) (fun h0 => by rcases rs with _ | ⟨r, rs⟩ <;> simp_all [enc]) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h8 : ExecLe (drain 23) (mk C1 (enc rs.tail) X1 R1 [] D1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] []).st) (2 * D1.length + 2) :=
    (hv_ex_drain 23 _).cast (by simp [mk]) (by simp [mk])
  have h9 : ExecLe (drain 0) (mk C1 (enc rs.tail) X1 R1 [] []).st
      (.norm (mk [] (enc rs.tail) X1 R1 [] []).st) (2 * C1.length + 2) :=
    (hv_ex_drain 0 _).cast (by simp [mk]) (by simp [mk])
  have h10 : ExecLe (hv_mvo 21 0) (mk [] (enc rs.tail) X1 R1 [] []).st
      (.norm (mk R1 (enc rs.tail) X1 [] [] []).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 21) (b := 0) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h11 := ExecLe.push 8 false (mk R1 (enc rs.tail) X1 [] [] []).st
  have h12 := hv_ex_drain 6 (update (mk R1 (enc rs.tail) X1 [] [] []).st 8
    (false :: (mk R1 (enc rs.tail) X1 [] [] []).st 8))
  have hD1 : D1.length ≤ h := by simp only [D1, List.length_drop]; omega
  have hC1 : C1.length ≤ Lr := by simp only [C1, List.length_drop]; omega
  refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6'.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))).cast
    (by simp [mk]) ?_
  have hX1 : X1.length = n := hv_length_tk _ _
  simp [mk, hX1]
  generalize (h + 1) * (siv_Tib n (List.length (enc G)) (hv_Tsc n G) + 1) = W
  omega


def siv_outL : Cmd := .loop (.pop 5 (.halt true) siv_ob siv_ob)

theorem siv_ex_outL (G : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ G, sep ∉ r)
    (Lr LP : ℕ) (hC : C.length ≤ Lr) : ∀ (m : ℕ) (rs : List (List SatSym)) (s : siv_S),
    (∀ r ∈ rs, sep ∉ r) → siv_OI G n h C s → s.b.P = enc rs → s.b.I = List.replicate m true →
    s.b.Z.length + m ≤ h + 1 → s.b.R.length ≤ Lr → (enc rs).length ≤ LP →
    ExecLe siv_outL s.st (.halt (siv_outF G n h C m s.b.R s.b.S s.b.Z rs))
      ((m + 1) * (siv_Tob n h Lr LP (siv_Tib n s.b.M.length (hv_Tsc n G)) + 2))
  | 0, rs, s, _, _, _, hI, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil (by simp [hI]) (ExecLe.halt true _))).cast
      (by simp [siv_outF]) (by nlinarith)
  | m + 1, rs, s, hrs, hi, hP, hI, hZ, hR, hLP => by
    set s' : siv_S := {s with b := {s.b with I := List.replicate m true}}
    have hi' : siv_OI G n h C s' := by
      obtain ⟨⟨⟩⟩ := hi; constructor <;> first | assumption | constructor <;> assumption
    have hb := siv_ex_ob G n h C hsep Lr LP rs hrs s' hi' hP (by simp [s']; omega) hR hC hLP
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe siv_ob s'.st r T →
        ExecLe (.pop 5 (.halt true) siv_ob siv_ob) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hI, List.replicate_succ]) (by simpa [s'] using h)
    simp only [siv_outF]
    simp only [s'] at hb
    by_cases hok : (hv_permOk (hv_tk n s.b.R) s.b.S &&
        siv_inF G n (hv_tk n s.b.R) h C s.b.Z rs.head?) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s'' : siv_S := {s with b := {s.b with I := List.replicate m true, R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z, P := enc rs.tail}}
      have hi'' : siv_OI G n h C s'' := by
        obtain ⟨⟨⟩⟩ := hi; constructor <;> (try constructor) <;>
          simp_all [s'', hv_length_orV, hv_length_tk]
      have ih := siv_ex_outL G n h C hsep Lr LP hC m rs.tail s''
        (fun r hr => hrs r (List.mem_of_mem_tail hr)) hi'' rfl rfl
        (by simp [s'']; omega) (by simp [s'']; omega)
        (le_trans (by simpa using siv_length_enc_drop rs 1) hLP)
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast rfl ?_
      simp only [s'']
      generalize siv_Tob n h Lr LP (siv_Tib n (List.length s.b.M) (hv_Tsc n G)) = W
      nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      refine (ExecLe.loop_halt (hpre _ _ hb)).cast rfl ?_
      generalize siv_Tob n h Lr LP (siv_Tib n (List.length s.b.M) (hv_Tsc n G)) = W
      nlinarith


/-! ## The whole verifier -/

def siv_pre : Cmd :=
  .seq siv_hdL (.seq (copyVia 1 2 10) (.seq (copyVia 19 22 10) (.seq siv_skM (.seq (copyVia 1 3 10)
    (.seq hv_cntL (.seq hv_initS (.seq (copyVia 19 5 10) (.seq (.push 8 true) (copyVia 0 20 10)))))))))

def siv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq siv_pre siv_outL)))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def siv_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | hr :: rest => siv_outF (rest.drop hr.length) (rest.drop hr.length).length hr.length y
      hr.length y (List.replicate (rest.drop hr.length).length false) [true] rest

/-- The answer of the verifier on `(w, y)`. -/
def siv_res (w : List SatSym) (y : Str) : Bool := siv_resR (clauses w) y

/-- The state after parsing. -/
abbrev siv_s0 (y M : Str) : siv_S := ⟨hv_s0 y M, [], [], [], [], []⟩

theorem siv_st_big (s : siv_S) (j : ℕ) (h : 24 ≤ j) : s.st j = [] := by
  simp only [siv_S.st, siv_gl, siv_S.ex]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

/-- Cost of the run (main part). -/
def siv_Trun (Lm Ly h n Ts : ℕ) : ℕ :=
  30 * Lm + 10 * Ly + 20 * h + 20 * n + 60 + (h + 1) * (3 * Lm + 5) +
    (h + 1) * (siv_Tob n h Ly Lm (siv_Tib n Lm Ts) + 2)

theorem siv_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq siv_pre siv_outL) (siv_s0 y (enc rows)).st (.halt (siv_resR rows y))
      (siv_Trun (enc rows).length y.length (rows.headD []).length
        ((rows.drop 1).drop (rows.headD []).length).length
        (hv_Tsc ((rows.drop 1).drop (rows.headD []).length).length
          ((rows.drop 1).drop (rows.headD []).length))) := by
  rcases rows with _ | ⟨hr, rest⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (siv_ex_hdL_nil _ rfl))).cast rfl
      (by unfold siv_Trun; omega)
  have hhr : sep ∉ hr := hsep hr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  simp only [List.headD_cons, List.drop_one, List.tail_cons]
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have hG : ∀ r ∈ G, sep ∉ r := siv_enc_sep rest hrest h
  have e0 := enc_cons hr rest
  have h1 := siv_ex_hdL (enc rest) hr (siv_s0 y (enc (hr :: rest))) hhr e0
  simp only at h1
  set s1 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h1' : ExecLe siv_hdL (siv_s0 y (enc (hr :: rest))).st (.norm s1.st) (3 * h + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  have h2 : ExecLe (copyVia 1 2 10) s1.st (.norm {s1 with b := {s1.b with P := enc rest}}.st)
      (5 * (enc rest).length + 4) :=
    (hv_ex_copy (a := 1) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have h3 : ExecLe (copyVia 19 22 10) {s1 with b := {s1.b with P := enc rest}}.st
      (.norm {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have hLr : (enc rest).length ≤ (enc (hr :: rest)).length := by
    rw [siv_length_enc_cons]; omega
  have h4 := siv_ex_skM (enc rest).length h rest
    {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true} hrest le_rfl rfl rfl
  simp only at h4
  set s4 : siv_S := ⟨⟨y, enc G, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h4' : ExecLe siv_skM {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st
      (.norm s4.st) ((h + 1) * (3 * (enc rest).length + 5)) := h4.cast (by simp [s1, s4, G]) le_rfl
  have h5 : ExecLe (copyVia 1 3 10) s4.st (.norm {s4 with b := {s4.b with Q := enc G}}.st)
      (5 * (enc G).length + 4) :=
    (hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s4]) (by simp [s4])
  have h6 := siv_lift (c := hv_cntL) (by decide) (s := {s4 with b := {s4.b with Q := enc G}})
    (hv_ex_cntL (G.flatMap (· ++ [sep])) {s4.b with Q := enc G} (by simp [enc]))
  rw [hv_count_sep G hG] at h6
  simp only [siv_glR_norm, List.append_nil] at h6
  set s6 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
  have h6' : ExecLe hv_cntL {s4 with b := {s4.b with Q := enc G}}.st (.norm s6.st)
      (3 * (G.flatMap (· ++ [sep])).length + 2) := h6.cast (by simp only [s4, List.append_nil]; rfl) le_rfl
  have h7 := siv_lift (c := hv_initS) (by decide) (s := s6) (hv_ex_initS n s6.b rfl rfl rfl)
  simp only [siv_glR_norm, List.append_nil] at h7
  set s7 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [],
    List.replicate n false, [], [], [], [], [], [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
  have h7' : ExecLe hv_initS s6.st (.norm s7.st) (7 * n + 6) := h7.cast (by simp [s6, s7]) le_rfl
  have h8 : ExecLe (copyVia 19 5 10) s7.st
      (.norm {s7 with b := {s7.b with I := List.replicate h true}}.st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 5) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s7]) (by simp [s7])
  have h9 := ExecLe.push 8 true {s7 with b := {s7.b with I := List.replicate h true}}.st
  have h10 := hv_ex_copy (a := 0) (b := 20) (by decide) (by decide) (by decide)
    (update {s7 with b := {s7.b with I := List.replicate h true}}.st 8
      (true :: {s7 with b := {s7.b with I := List.replicate h true}}.st 8)) (by simp [s7])
  set s10 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, List.replicate h true, [], [],
    [true], List.replicate n false, [], [], [], [], [], [], [], [], []⟩, List.replicate h true, y,
    [], [], []⟩
  have h10' : ExecLe (copyVia 0 20 10)
      (update {s7 with b := {s7.b with I := List.replicate h true}}.st 8
        (true :: {s7 with b := {s7.b with I := List.replicate h true}}.st 8)) (.norm s10.st)
      (5 * y.length + 4) := h10.cast (by simp [s7, s10]) (by simp [s7])
  have hi : siv_OI G n h y s10 := by constructor <;> (try constructor) <;> simp [s10]
  have h11 := siv_ex_outL G n h y hG y.length (enc rest).length le_rfl h rest s10 hrest hi rfl rfl
    (by simp [s10]; omega) le_rfl le_rfl
  simp only [s10] at h11
  refine (ExecLe.seq_norm (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
    (h6'.seq_norm (h7'.seq_norm (h8.seq_norm (h9.seq_norm h10'))))))))) h11).cast
    (by simp [siv_resR, h, G, n]) ?_
  simp [s1, s4, s6, s7, s10]
  have hGr : (enc G).length ≤ (enc rest).length := siv_length_enc_drop rest h
  have hsum : (G.map List.length).sum + G.length ≤ (enc G).length := by
    simp only [enc, length_flatMap_ic]; rw [← sum_length_le]; omega
  set Lm := (enc (hr :: rest)).length
  have hmono : siv_Tob n h y.length (enc rest).length (siv_Tib n (enc G).length (hv_Tsc n G)) ≤
      siv_Tob n h y.length Lm (siv_Tib n Lm (hv_Tsc n G)) := by
    unfold siv_Tob siv_Tib siv_Tc; gcongr; all_goals omega
  have hm2 := Nat.mul_le_mul_left (h + 1) (Nat.add_le_add_right hmono 2)
  have hm3 := Nat.mul_le_mul_left (h + 1) (show 3 * (enc rest).length + 5 ≤ 3 * Lm + 5 by omega)
  unfold siv_Trun
  generalize (h + 1) * (siv_Tob n h y.length (enc rest).length
    (siv_Tib n (enc G).length (hv_Tsc n G)) + 2) = A at *
  generalize (h + 1) * (siv_Tob n h y.length Lm (siv_Tib n Lm (hv_Tsc n G)) + 2) = B at *
  generalize (h + 1) * (3 * (enc rest).length + 5) = C1 at *
  generalize (h + 1) * (3 * Lm + 5) = C2 at *
  omega


/-- Time bound of the verifier. -/
def siv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 4

theorem siv_length_enc (L : List (List SatSym)) :
    (enc L).length = 2 * ((L.map List.length).sum + L.length) := by
  simp only [enc, length_flatMap_ic]; rw [← sum_length_le]

theorem siv_bound (L Lm Ly h n Ts : ℕ) (hm : Lm ≤ 2 * L) (hy : Ly ≤ L) (hh : h ≤ L) (hn : n ≤ L)
    (hT : Ts ≤ 7 * (L * L) + 32 * L + 8) : siv_Trun Lm Ly h n Ts + 20 * L + 20 ≤ siv_Tver L := by
  have hib : siv_Tib n Lm Ts ≤ 7 * (L * L) + 80 * L + 58 := by
    unfold siv_Tib siv_Tc; omega
  have hob : siv_Tob n h Ly Lm (siv_Tib n Lm Ts) ≤
      76 * L + 60 + (L + 1) * (7 * (L * L) + 80 * L + 59) := by
    unfold siv_Tob
    have := Nat.mul_le_mul (show h + 1 ≤ L + 1 by omega)
      (show siv_Tib n Lm Ts + 1 ≤ 7 * (L * L) + 80 * L + 59 by omega)
    omega
  unfold siv_Trun siv_Tver
  have h1 := Nat.mul_le_mul (show h + 1 ≤ L + 1 by omega)
    (show siv_Tob n h Ly Lm (siv_Tib n Lm Ts) + 2 ≤
      76 * L + 62 + (L + 1) * (7 * (L * L) + 80 * L + 59) by omega)
  have h2 := Nat.mul_le_mul (show h + 1 ≤ L + 1 by omega) (show 3 * Lm + 5 ≤ 6 * L + 5 by omega)
  have e : (L + 2) ^ 4 = (L + 2) * (L + 2) * ((L + 2) * (L + 2)) := by ring
  rw [e]
  nlinarith [Nat.zero_le L, Nat.mul_le_mul (Nat.zero_le L) (Nat.zero_le L)]

theorem siv_run_bound (rows : List (List SatSym)) (L Ly : ℕ) (hL : (enc rows).length ≤ 2 * L)
    (hy : Ly ≤ L) :
    siv_Trun (enc rows).length Ly (rows.headD []).length
        ((rows.drop 1).drop (rows.headD []).length).length
        (hv_Tsc ((rows.drop 1).drop (rows.headD []).length).length
          ((rows.drop 1).drop (rows.headD []).length)) + 20 * L + 20 ≤ siv_Tver L := by
  set G := (rows.drop 1).drop (rows.headD []).length
  have hh : 2 * (rows.headD []).length ≤ (enc rows).length := by
    rcases rows with _ | ⟨r, rs⟩
    · simp
    · rw [siv_length_enc_cons]; simp; omega
  have hG : (enc G).length ≤ (enc rows).length :=
    le_trans (siv_length_enc_drop _ _) (siv_length_enc_drop _ _)
  have hGs := siv_length_enc G
  refine siv_bound L _ Ly _ _ _ hL hy (by omega) (by omega) ?_
  rw [hv_Tsc_eq]
  have := Nat.mul_le_mul (show G.length ≤ L by omega) (show 7 * G.length + 20 ≤ 7 * L + 20 by omega)
  nlinarith

theorem siv_exec_ver (z : Str) :
    ExecLe siv_ver (init [z]).stk (.halt (siv_res (dec z).1 (dec z).2)) (siv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 1 ((σ₂ 2).reverse ++ σ₂ 1) =
      (siv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 24
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, siv_S.st, siv_gl, siv_S.ex, hv_HS.st]
    · rw [siv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hR := siv_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hb := siv_run_bound (clauses w) z.length y.length (by omega) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  have := length_clauses_le w
  omega

theorem siv_Tver_le (n : ℕ) : siv_Tver n ≤ tb 14 n := by
  unfold siv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 14 = (n + 2) ^ 10 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.SubIso
