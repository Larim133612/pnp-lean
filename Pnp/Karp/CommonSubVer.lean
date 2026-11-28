import Pnp.Karp.CommonSub
import Pnp.Karp.SubIsoVer

/-!
# LARGEST COMMON SUBGRAPH ∈ NP: the checking loops

A variant of the SUBGRAPH ISOMORPHISM verifier loops (`Pnp/Karp/SubIsoVer.lean`): for a pattern
entry `(i, j)`, `i ≠ j`, that is `pos`, both host entries `(f i, f j)` and `(f j, f i)` must be
`pos`, and every such entry pushes a `true` onto the counter stack `24`.  The outer loop ends
normally (instead of accepting).  Record `cs_S`: the stacks `0 … 18` of `hv_HS`, then
`19 … 23` as in `siv_S`, and `24` counter `CN`, `25` saved pattern `PP`, `26` bound `KB`,
`27`, `28` temporaries.
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

structure cs_S where
  b : hv_HS
  NH : Str
  C0 : Str
  RS : Str
  K2 : Str
  DC : Str
  CN : Str
  PP : Str
  KB : Str
  T1 : Str
  T2 : Str

def cs_S.ex (s : cs_S) : ℕ → Str := fun j =>
  if j = 19 then s.NH else if j = 20 then s.C0 else if j = 21 then s.RS else
  if j = 22 then s.K2 else if j = 23 then s.DC else if j = 24 then s.CN else
  if j = 25 then s.PP else if j = 26 then s.KB else if j = 27 then s.T1 else
  if j = 28 then s.T2 else []

def cs_S.st (s : cs_S) : ℕ → Str := siv_gl 19 s.b.st s.ex

theorem cs_lift {c : Cmd} (hc : siv_ok 19 c = true) {s : cs_S} {r : Res} {T : ℕ}
    (h : ExecLe c s.b.st r T) : ExecLe c s.st (siv_glR 19 s.ex r) T :=
  siv_frameLe s.ex hc h

@[simp] theorem cs_glR_norm (s : cs_S) (t : hv_HS) :
    siv_glR 19 s.ex (.norm t.st) = .norm {s with b := t}.st := rfl

theorem cs_glR_ite (e : ℕ → Str) (p : Prop) [Decidable p] (a b : Res) :
    siv_glR 19 e (if p then a else b) = if p then siv_glR 19 e a else siv_glR 19 e b := by
  split_ifs <;> rfl

section St
variable (s : cs_S) (v : Str)
@[simp] theorem cs_st0 : s.st 0 = s.b.R := rfl
@[simp] theorem cs_st1 : s.st 1 = s.b.M := rfl
@[simp] theorem cs_st2 : s.st 2 = s.b.P := rfl
@[simp] theorem cs_st3 : s.st 3 = s.b.Q := rfl
@[simp] theorem cs_st4 : s.st 4 = s.b.N := rfl
@[simp] theorem cs_st5 : s.st 5 = s.b.I := rfl
@[simp] theorem cs_st6 : s.st 6 = s.b.X := rfl
@[simp] theorem cs_st7 : s.st 7 = s.b.Y := rfl
@[simp] theorem cs_st8 : s.st 8 = s.b.Z := rfl
@[simp] theorem cs_st9 : s.st 9 = s.b.S := rfl
@[simp] theorem cs_st10 : s.st 10 = s.b.T := rfl
@[simp] theorem cs_st11 : s.st 11 = s.b.K := rfl
@[simp] theorem cs_st14 : s.st 14 = s.b.H := rfl
@[simp] theorem cs_st19 : s.st 19 = s.NH := rfl
@[simp] theorem cs_st20 : s.st 20 = s.C0 := rfl
@[simp] theorem cs_st21 : s.st 21 = s.RS := rfl
@[simp] theorem cs_st22 : s.st 22 = s.K2 := rfl
@[simp] theorem cs_st23 : s.st 23 = s.DC := rfl
@[simp] theorem cs_st24 : s.st 24 = s.CN := rfl
@[simp] theorem cs_st25 : s.st 25 = s.PP := rfl
@[simp] theorem cs_st26 : s.st 26 = s.KB := rfl
@[simp] theorem cs_st27 : s.st 27 = s.T1 := rfl
@[simp] theorem cs_st28 : s.st 28 = s.T2 := rfl

theorem cs_u_lo {j : ℕ} (hj : j < 19) : update s.st j v = siv_gl 19 (update s.b.st j v) s.ex :=
  siv_gl_update hj _ _ _

local macro "csx" k:num : tactic =>
  `(tactic| (funext j; by_cases hj : j = $k
             · rw [hj]; simp [cs_S.st, siv_gl, cs_S.ex]
             · rw [update_of_ne hj]; simp only [cs_S.st, siv_gl, cs_S.ex]; simp [hj]))

@[simp] theorem cs_u0 : update s.st 0 v = {s with b := {s.b with R := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u0]; rfl
@[simp] theorem cs_u1 : update s.st 1 v = {s with b := {s.b with M := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u1]; rfl
@[simp] theorem cs_u2 : update s.st 2 v = {s with b := {s.b with P := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u2]; rfl
@[simp] theorem cs_u3 : update s.st 3 v = {s with b := {s.b with Q := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u3]; rfl
@[simp] theorem cs_u4 : update s.st 4 v = {s with b := {s.b with N := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u4]; rfl
@[simp] theorem cs_u5 : update s.st 5 v = {s with b := {s.b with I := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u5]; rfl
@[simp] theorem cs_u6 : update s.st 6 v = {s with b := {s.b with X := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u6]; rfl
@[simp] theorem cs_u7 : update s.st 7 v = {s with b := {s.b with Y := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u7]; rfl
@[simp] theorem cs_u8 : update s.st 8 v = {s with b := {s.b with Z := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u8]; rfl
@[simp] theorem cs_u9 : update s.st 9 v = {s with b := {s.b with S := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u9]; rfl
@[simp] theorem cs_u10 : update s.st 10 v = {s with b := {s.b with T := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u10]; rfl
@[simp] theorem cs_u14 : update s.st 14 v = {s with b := {s.b with H := v}}.st := by
  rw [cs_u_lo s v (by decide), hv_u14]; rfl
@[simp] theorem cs_u19 : update s.st 19 v = {s with NH := v}.st := by csx 19
@[simp] theorem cs_u20 : update s.st 20 v = {s with C0 := v}.st := by csx 20
@[simp] theorem cs_u21 : update s.st 21 v = {s with RS := v}.st := by csx 21
@[simp] theorem cs_u22 : update s.st 22 v = {s with K2 := v}.st := by csx 22
@[simp] theorem cs_u23 : update s.st 23 v = {s with DC := v}.st := by csx 23
@[simp] theorem cs_u24 : update s.st 24 v = {s with CN := v}.st := by csx 24
@[simp] theorem cs_u25 : update s.st 25 v = {s with PP := v}.st := by csx 25
@[simp] theorem cs_u26 : update s.st 26 v = {s with KB := v}.st := by csx 26
@[simp] theorem cs_u27 : update s.st 27 v = {s with T1 := v}.st := by csx 27
@[simp] theorem cs_u28 : update s.st 28 v = {s with T2 := v}.st := by csx 28
end St

theorem cs_st_big (s : cs_S) (j : ℕ) (h : 29 ≤ j) : s.st j = [] := by
  simp only [cs_S.st, siv_gl, cs_S.ex]
  repeat rw [if_neg (by omega)]


/-! ## The adjacency check and one pattern entry -/

/-- Check that the host entry selected by `a` (row) and `b` (column) is `pos`. -/
def cs_chkD (a b : ℕ) : Cmd := .seq (hv_scanP a b) (.pop 14 (.halt false) (.halt false) .skip)

/-- Check both host entries `X → Y` and `Y → X`. -/
def cs_chk : Cmd := .seq (cs_chkD 6 7) (cs_chkD 7 6)

theorem cs_ex_chk67 (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (s : cs_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe (cs_chkD 6 7) s.st (if hv_goS s.b.Y G s.b.X then .norm s.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  have h1 := cs_lift (c := hv_scanP 6 7) (by decide) (s := s)
    (hv_ex_scan67 G n s.b false hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT (by simp [hi.hH, CookLevin.fl])
      hi.hRF hi.hCT hX hY)
  simp only [cs_glR_norm, Bool.false_or] at h1
  unfold cs_chkD siv_Tc
  cases hg : hv_goS s.b.Y G s.b.X
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _))).cast (by simp)
      (by omega)
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (ExecLe.skip _))).cast ?_ (by omega)
    simp only [if_true, cs_u14]
    congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; have := hi.hH; cases b; simp_all

theorem cs_ex_chk76 (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (s : cs_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe (cs_chkD 7 6) s.st (if hv_goS s.b.X G s.b.Y then .norm s.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  have h1 := cs_lift (c := hv_scanP 7 6) (by decide) (s := s)
    (hv_ex_scan76 G n s.b false hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT (by simp [hi.hH, CookLevin.fl])
      hi.hRF hi.hCT hX hY)
  simp only [cs_glR_norm, Bool.false_or] at h1
  unfold cs_chkD siv_Tc
  cases hg : hv_goS s.b.X G s.b.Y
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _))).cast (by simp)
      (by omega)
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (ExecLe.skip _))).cast ?_ (by omega)
    simp only [if_true, cs_u14]
    congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; have := hi.hH; cases b; simp_all

theorem cs_ex_chk (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (s : cs_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe cs_chk s.st
      (if hv_goS s.b.Y G s.b.X && hv_goS s.b.X G s.b.Y then .norm s.st else .halt false)
      (2 * siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  have h1 := cs_ex_chk67 G n hsep s hi hX hY
  have h2 := cs_ex_chk76 G n hsep s hi hX hY
  unfold cs_chk
  cases hg : hv_goS s.b.Y G s.b.X
  · rw [hg] at h1
    exact (ExecLe.seq_halt h1).cast (by simp) (by omega)
  · rw [hg] at h1
    simp only [if_true] at h1
    simp only [Bool.true_and]
    exact (h1.seq_norm h2).cast rfl (by omega)

/-- Read the next pattern entry; if it is `pos` (and `chk`), check the host edge and count. -/
def cs_sym (chk : Bool) : Cmd :=
  .pop 2 .skip (.pop 2 .skip (.seq (.push 2 false) (.push 2 false)) .skip)
    (.pop 2 .skip (if chk then .seq cs_chk (.push 24 true) else .skip) .skip)

/-- The verdict of one entry. -/
def cs_okE (chk : Bool) (G : List (List SatSym)) (o : Option (List SatSym)) (X Y : Str) : Bool :=
  !(chk && isPos (siv_hd o)) || (hv_goS Y G X && hv_goS X G Y)

/-- The count of one entry. -/
def cs_cE (chk : Bool) (o : Option (List SatSym)) : ℕ := if chk && isPos (siv_hd o) then 1 else 0

theorem cs_ex_sym (chk : Bool) (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : cs_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n)
    (hP : s.b.P = siv_pc o Q) :
    ExecLe (cs_sym chk) s.st
      (if cs_okE chk G o s.b.X s.b.Y then
        .norm {s with b := {s.b with P := siv_pc (o.map List.tail) Q}, CN := List.replicate (cs_cE chk o) true ++ s.CN}.st else .halt false)
      (2 * siv_Tc n s.b.M.length (hv_Tsc n G) + 5) := by
  unfold cs_sym cs_okE cs_cE
  rcases o with _ | ⟨_ | ⟨x, r⟩⟩
  · simp only [siv_hd, isPos, Bool.and_false, Bool.not_false, Bool.true_or, if_true]
    refine (ExecLe.pop_nil (by simpa [siv_pc] using hP) (ExecLe.skip _)).cast ?_ (by omega)
    congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b; simp_all [siv_pc]
  · simp only [siv_hd, List.headD_nil, isPos, Bool.and_false, Bool.not_false, Bool.true_or,
      if_true]
    have hc : ExecLe (if false = true then Cmd.skip else .seq (.push 2 false) (.push 2 false))
        (update (update s.st 2 (false :: Q)) 2 Q)
        (.norm {s with b := {s.b with P := siv_pc (Option.map List.tail (some [])) Q}, CN := List.replicate (if false = true then 1 else 0) true ++ s.CN}.st) 2 := by
      simp only [Bool.false_eq_true, if_false, cs_u2]
      refine ((ExecLe.push 2 false _).seq_norm (ExecLe.push 2 false _)).cast ?_ le_rfl
      simp only [cs_st2, cs_u2]
      rfl
    exact (ExecLe.pop_cons (b := false) (s := false :: Q) (by simpa [siv_pc] using hP)
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) hc)).cast rfl (by omega)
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
        (by simp) (by omega)
    | neg =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.and_false, Bool.not_false, Bool.true_or,
        if_true]
      exact (ExecLe.pop_cons (b := true) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (ExecLe.skip _))).cast
        (by simp) (by omega)
    | pos =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.and_true]
      cases chk
      · simp only [Bool.not_false, Bool.true_or, if_true, Bool.false_eq_true, if_false]
        exact (ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP1, ic])
          (ExecLe.pop_cons (b := false) (s := P1) (by simp) (ExecLe.skip _))).cast
          (by simp) (by omega)
      · simp only [Bool.not_true, Bool.false_or, if_true]
        have hi' : siv_ScI G n {s.b with P := P1} := by
          obtain ⟨⟩ := hi; constructor <;> assumption
        have hc := cs_ex_chk G n hsep {s with b := {s.b with P := P1}} hi' hX hY
        simp only at hc
        have hc' : ExecLe (if false = true then Cmd.skip else .seq cs_chk (.push 24 true))
            (update (update s.st 2 (false :: P1)) 2 P1)
            (if (hv_goS s.b.Y G s.b.X && hv_goS s.b.X G s.b.Y) = true then
              .norm {s with b := {s.b with P := P1}, CN := List.replicate 1 true ++ s.CN}.st
              else .halt false) (2 * siv_Tc n s.b.M.length (hv_Tsc n G) + 1) := by
          simp only [Bool.false_eq_true, if_false, cs_u2]
          split_ifs with hg
          · rw [if_pos hg] at hc
            refine (hc.seq_norm (ExecLe.push 24 true _)).cast ?_ le_rfl
            simp only [cs_st24, cs_u24]; rfl
          · rw [if_neg hg] at hc
            exact (ExecLe.seq_halt hc).cast rfl (by omega)
        exact (ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP1, ic])
          (ExecLe.pop_cons (b := false) (s := P1) (by simp) hc')).cast rfl (by omega)


/-! ## The inner loop -/

/-- One step of the inner loop: read block `Y`, the diagonal bit and the pattern entry. -/
def cs_ib : Cmd :=
  .seq hv_takeN (.seq (.pop 23 (cs_sym true) (cs_sym true) (cs_sym false)) (drain 7))

def cs_Tib (n Lm Ts : ℕ) : ℕ := 2 * siv_Tc n Lm Ts + 12 * n + 22

theorem cs_ex_p23 (t : cs_S) (D : Str) (F : Bool → Str → Res) (T : ℕ)
    (hs : ∀ chk D', ExecLe (cs_sym chk) {t with DC := D'}.st (F chk D') T) :
    ExecLe (.pop 23 (cs_sym true) (cs_sym true) (cs_sym false)) {t with DC := D}.st
      (F (!(D.headD false)) D.tail) (T + 1) := by
  rcases D with _ | ⟨d, D⟩
  · exact ExecLe.pop_nil (by simp) (hs true [])
  · refine ExecLe.pop_cons (b := d) (s := D) (by simp) ?_
    simp only [cs_u23]
    cases d
    · exact hs true D
    · exact hs false D

theorem cs_ex_ib (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : cs_S)
    (hi : siv_ScI G n s.b) (hN : s.b.N = List.replicate n true) (hK : s.b.K = [])
    (hY : s.b.Y = []) (hX : s.b.X.length ≤ n) (hP : s.b.P = siv_pc o Q) :
    ExecLe cs_ib s.st
      (if cs_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) then
        .norm {s with b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail, CN := List.replicate (cs_cE (!(s.DC.headD false)) o) true ++ s.CN}.st else .halt false)
      (cs_Tib n s.b.M.length (hv_Tsc n G)) := by
  have h1 := cs_lift (c := hv_takeN) (by decide) (s := s) (hv_ex_takeN n s.b hN hK hi.hT hY)
  simp only [cs_glR_norm] at h1
  set s1 : cs_S := {s with b := {s.b with R := s.b.R.drop n, Y := hv_tk n s.b.R}}
  have hi1 : siv_ScI G n s1.b := by obtain ⟨⟩ := hi; constructor <;> assumption
  have hs := fun chk (D : Str) => cs_ex_sym chk G n hsep o ho Q {s1 with DC := D} hi1 hX
    (by simp [s1, hv_length_tk]) hP
  have h2 : ExecLe (.pop 23 (cs_sym true) (cs_sym true) (cs_sym false)) s1.st
      (if cs_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) then
        .norm {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail, CN := List.replicate (cs_cE (!(s.DC.headD false)) o) true ++ s.CN}.st
        else .halt false) (2 * siv_Tc n s.b.M.length (hv_Tsc n G) + 6) := by
    have := cs_ex_p23 s1 s.DC (fun chk D => if cs_okE chk G o s.b.X (hv_tk n s.b.R) then
        .norm {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := D, CN := List.replicate (cs_cE chk o) true ++ s.CN}.st
        else .halt false) (2 * siv_Tc n s.b.M.length (hv_Tsc n G) + 5)
        (fun chk D => (hs chk D).cast rfl le_rfl)
    exact this
  unfold cs_ib cs_Tib
  by_cases hok : cs_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) = true
  · rw [if_pos hok] at h2 ⊢
    have h3 := hv_ex_drain 7
      {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail, CN := List.replicate (cs_cE (!(s.DC.headD false)) o) true ++ s.CN}.st
    simp only [cs_st7, cs_u7] at h3
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
    · congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b; simp_all [s1]
    · simp [s1, hv_length_tk]; omega
  · rw [if_neg hok] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-- What the inner loop checks. -/
def cs_inF (G : List (List SatSym)) (n : ℕ) (X : Str) :
    ℕ → Str → Str → Option (List SatSym) → Bool
  | 0, _, _, _ => true
  | k + 1, R, D, o => cs_okE (!(D.headD false)) G o X (hv_tk n R) &&
      cs_inF G n X k (R.drop n) D.tail (o.map List.tail)

/-- What the inner loop counts. -/
def cs_inC : ℕ → Str → Option (List SatSym) → ℕ
  | 0, _, _ => 0
  | k + 1, D, o => cs_cE (!(D.headD false)) o + cs_inC k D.tail (o.map List.tail)

def cs_inL : Cmd := .loop (.pop 22 .brk cs_ib cs_ib)

theorem cs_ex_inL (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (Q : Str) :
    ∀ (k : ℕ) (o : Option (List SatSym)) (s : cs_S), (∀ r, o = some r → sep ∉ r) →
    siv_ScI G n s.b → s.b.N = List.replicate n true → s.b.K = [] → s.b.Y = [] →
    s.b.X.length ≤ n → s.b.P = siv_pc o Q → s.K2 = List.replicate k true →
    ExecLe cs_inL s.st
      (if cs_inF G n s.b.X k s.b.R s.DC o then
        .norm {s with b := {s.b with R := s.b.R.drop (k * n), P := siv_pc (o.map (List.drop k)) Q}, DC := s.DC.drop k, K2 := [], CN := List.replicate (cs_inC k s.DC o) true ++ s.CN}.st else .halt false)
      ((k + 1) * (cs_Tib n s.b.M.length (hv_Tsc n G) + 1))
  | 0, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK2]) (ExecLe.brk _))).cast ?_
      (by unfold cs_Tib siv_Tc; omega)
    simp only [cs_inF, cs_inC, if_true]
    congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b; rcases o with _ | o <;> simp_all [siv_pc]
  | k + 1, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    have hb := cs_ex_ib G n hsep o ho Q {s with K2 := List.replicate k true} hi hN hK hY hX hP
    simp only at hb
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe cs_ib {s with K2 := List.replicate k true}.st r T →
        ExecLe (.pop 22 .brk cs_ib cs_ib) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hK2, List.replicate_succ]) (by simpa using h)
    simp only [cs_inF, cs_inC]
    by_cases hok : cs_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s' : cs_S := {s with K2 := List.replicate k true, b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail, CN := List.replicate (cs_cE (!(s.DC.headD false)) o) true ++ s.CN}
      have ih := cs_ex_inL G n hsep Q k (o.map List.tail) s' (siv_ho_tail ho)
        (by obtain ⟨⟩ := hi; constructor <;> assumption) hN hK hY hX rfl rfl
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp only [s', List.drop_drop, siv_map_drop, List.drop_tail]
        split_ifs
        · congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b; simp_all
            [show n + k * n = (k + 1) * n by ring, Nat.add_comm, ← List.append_assoc]
        · rfl
      · simp only [s']; nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      exact (ExecLe.loop_halt (hpre _ _ hb)).cast (by simp) (by nlinarith)


/-! ## The outer loop -/

/-- One step of the outer loop. -/
def cs_ob : Cmd :=
  .seq siv_obA (.seq (hv_mvo 0 21) (.seq (copyVia 20 0 10) (.seq (copyVia 19 22 10)
    (.seq (copyVia 8 23 10) (.seq cs_inL (.seq (siv_skR 2) (.seq (drain 23) (.seq (drain 0)
      (.seq (hv_mvo 21 0) (.seq (.push 8 false) (drain 6)))))))))))

/-- The invariant of the outer loop (apart from `R`, `P`, `I`, `Z`, `S`, `CN` and `25 … 28`). -/
structure cs_OI (G : List (List SatSym)) (n h : ℕ) (C : Str) (s : cs_S) : Prop where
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

def cs_outF (G : List (List SatSym)) (n h : ℕ) (C : Str) :
    ℕ → Str → Str → Str → List (List SatSym) → Bool
  | 0, _, _, _, _ => true
  | m + 1, R, S, Z, rs =>
      (hv_permOk (hv_tk n R) S && cs_inF G n (hv_tk n R) h C Z rs.head?) &&
        cs_outF G n h C m (R.drop n) (hv_orV (hv_tk n R) S) (false :: Z) rs.tail

def cs_outC (h : ℕ) : ℕ → Str → List (List SatSym) → ℕ
  | 0, _, _ => 0
  | m + 1, Z, rs => cs_inC h Z rs.head? + cs_outC h m (false :: Z) rs.tail

def cs_outS (n : ℕ) : ℕ → Str → Str → Str
  | 0, _, S => S
  | m + 1, R, S => cs_outS n m (R.drop n) (hv_orV (hv_tk n R) S)

theorem cs_length_outS (n : ℕ) : ∀ (m : ℕ) (R S : Str), S.length = n → (cs_outS n m R S).length = n
  | 0, _, _, h => h
  | m + 1, R, S, h => cs_length_outS n m _ _ (by rw [hv_length_orV, hv_length_tk])

def cs_Tob (n h Lr LP Ti : ℕ) : ℕ := 30 * n + 20 * Lr + 20 * h + 3 * LP + 60 + (h + 1) * (Ti + 1)

theorem cs_ex_ob (G : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ G, sep ∉ r)
    (Lr LP : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, sep ∉ r) (s : cs_S)
    (hi : cs_OI G n h C s) (hP : s.b.P = enc rs) (hZ : s.b.Z.length ≤ h)
    (hR : s.b.R.length ≤ Lr) (hC : C.length ≤ Lr) (hLP : (enc rs).length ≤ LP) :
    ExecLe cs_ob s.st
      (if (hv_permOk (hv_tk n s.b.R) s.b.S && cs_inF G n (hv_tk n s.b.R) h C s.b.Z rs.head?)
        then .norm {s with b := {s.b with R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z, P := enc rs.tail}, CN := List.replicate (cs_inC h s.b.Z rs.head?) true ++ s.CN}.st
        else .halt false)
      (cs_Tob n h Lr LP (cs_Tib n s.b.M.length (hv_Tsc n G))) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hK, hY, hX, hXC, hF, hS, hNH, hC0, hRS, hK2,
    hDC⟩ := hi
  rcases s with ⟨⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, GG⟩, NH, C0, RS, K2, DC,
    CN, PP, KB, T1, T2⟩
  simp only at *
  subst M Q CC GG T H RF CT N K Y X XC F NH C0 RS K2 DC P
  have hA := cs_lift (c := siv_obA) (by decide)
    (s := ⟨⟨R, enc G, enc rs, [], List.replicate n true, I, [], [], Z, S, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C, [], [], [], CN, PP, KB, T1, T2⟩)
    (siv_ex_obA n _ rfl rfl rfl rfl rfl rfl rfl hS)
  rw [cs_glR_ite] at hA
  simp only [cs_glR_norm, siv_glR_halt] at hA
  unfold cs_ob
  by_cases hp : hv_permOk (hv_tk n R) S = true
  swap
  · rw [if_neg hp] at hA
    rw [if_neg (by simp [hp])]
    exact (ExecLe.seq_halt hA).cast rfl (by unfold cs_Tob; omega)
  rw [if_pos hp] at hA
  set X1 := hv_tk n R
  set R1 := R.drop n
  set S1 := hv_orV X1 S
  let mk : Str → Str → Str → Str → Str → Str → Str → cs_S := fun R P X RS K2 DC CN =>
    ⟨⟨R, enc G, P, [], List.replicate n true, I, X, [], Z, S1, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C, RS, K2, DC, CN, PP, KB, T1, T2⟩
  have h2 : ExecLe (hv_mvo 0 21) (mk R1 (enc rs) X1 [] [] [] CN).st
      (.norm (mk [] (enc rs) X1 R1 [] [] CN).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 0) (b := 21) (by decide) (by decide) (by decide)
      (mk R1 (enc rs) X1 [] [] [] CN).st rfl).cast (by simp [mk]) (by simp [mk])
  have h3 : ExecLe (copyVia 20 0 10) (mk [] (enc rs) X1 R1 [] [] CN).st
      (.norm (mk C (enc rs) X1 R1 [] [] CN).st) (5 * C.length + 4) :=
    (hv_ex_copy (a := 20) (b := 0) (by decide) (by decide) (by decide)
      (mk [] (enc rs) X1 R1 [] [] CN).st rfl).cast (by simp [mk]) (by simp [mk])
  have h4 : ExecLe (copyVia 19 22 10) (mk C (enc rs) X1 R1 [] [] CN).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) [] CN).st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 [] [] CN).st rfl).cast (by simp [mk]) (by simp [mk])
  have h5 : ExecLe (copyVia 8 23 10) (mk C (enc rs) X1 R1 (List.replicate h true) [] CN).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) Z CN).st) (5 * Z.length + 4) :=
    (hv_ex_copy (a := 8) (b := 23) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 (List.replicate h true) [] CN).st rfl).cast (by simp [mk]) (by simp [mk])
  have h6 := cs_ex_inL G n hsep (enc rs.tail) h rs.head?
    (mk C (enc rs) X1 R1 (List.replicate h true) Z CN)
    (fun r hr => hrs r (List.mem_of_mem_head? hr)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    rfl (by simp [mk, X1, hv_length_tk]) (by simp [mk, siv_pc_head]) rfl
  simp only [mk] at h6
  have hR1 : R1.length ≤ Lr := by simp only [R1, List.length_drop]; omega
  unfold cs_Tob
  by_cases hin : cs_inF G n X1 h C Z rs.head? = true
  swap
  · rw [if_neg (by simpa using hin)] at h6
    rw [if_neg (by simp [hin])]
    refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (ExecLe.seq_halt h6)))))).cast rfl ?_
    generalize (h + 1) * (cs_Tib n (List.length (enc G)) (hv_Tsc n G) + 1) = W
    omega
  rw [if_pos (by simpa using hin)] at h6
  rw [if_pos (by simp [hp, hin])]
  set C1 := C.drop (h * n)
  set P1 := siv_pc (rs.head?.map (List.drop h)) (enc rs.tail)
  set D1 := Z.drop h
  set CN1 := List.replicate (cs_inC h Z rs.head?) true ++ CN
  have h6' : ExecLe cs_inL (mk C (enc rs) X1 R1 (List.replicate h true) Z CN).st
      (.norm (mk C1 P1 X1 R1 [] D1 CN1).st) ((h + 1) * (cs_Tib n (enc G).length (hv_Tsc n G) + 1)) :=
    h6.cast rfl le_rfl
  have hP1 : P1.length ≤ LP :=
    le_trans (by simpa [siv_pc_head] using siv_length_pc_drop rs.head? (enc rs.tail) h) hLP
  have h7 : ExecLe (siv_skR 2) (mk C1 P1 X1 R1 [] D1 CN1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] D1 CN1).st) (3 * P1.length + 3) :=
    (siv_ex_skR_pc _ (fun r hr => by
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
        exact fun hm => hrs r' (List.mem_of_mem_head? hr') (List.mem_of_mem_drop hm))
      (enc rs.tail) (fun h0 => by rcases rs with _ | ⟨r, rs⟩ <;> simp_all [enc]) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h8 : ExecLe (drain 23) (mk C1 (enc rs.tail) X1 R1 [] D1 CN1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] [] CN1).st) (2 * D1.length + 2) :=
    (hv_ex_drain 23 _).cast (by simp [mk]) (by simp [mk])
  have h9 : ExecLe (drain 0) (mk C1 (enc rs.tail) X1 R1 [] [] CN1).st
      (.norm (mk [] (enc rs.tail) X1 R1 [] [] CN1).st) (2 * C1.length + 2) :=
    (hv_ex_drain 0 _).cast (by simp [mk]) (by simp [mk])
  have h10 : ExecLe (hv_mvo 21 0) (mk [] (enc rs.tail) X1 R1 [] [] CN1).st
      (.norm (mk R1 (enc rs.tail) X1 [] [] [] CN1).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 21) (b := 0) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h11 := ExecLe.push 8 false (mk R1 (enc rs.tail) X1 [] [] [] CN1).st
  have h12 := hv_ex_drain 6 (update (mk R1 (enc rs.tail) X1 [] [] [] CN1).st 8
    (false :: (mk R1 (enc rs.tail) X1 [] [] [] CN1).st 8))
  have hD1 : D1.length ≤ h := by simp only [D1, List.length_drop]; omega
  have hC1 : C1.length ≤ Lr := by simp only [C1, List.length_drop]; omega
  refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6'.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))).cast
    (by simp [mk, CN1]) ?_
  have hX1 : X1.length = n := hv_length_tk _ _
  simp [mk, hX1]
  generalize (h + 1) * (cs_Tib n (List.length (enc G)) (hv_Tsc n G) + 1) = W
  omega

theorem cs_rep_comm (a b : ℕ) (L : Str) :
    List.replicate b true ++ (List.replicate a true ++ L) = List.replicate (a + b) true ++ L := by
  rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]

def cs_outL : Cmd := .loop (.pop 5 .brk cs_ob cs_ob)

theorem cs_ex_outL (G : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ G, sep ∉ r)
    (Lr LP : ℕ) (hC : C.length ≤ Lr) : ∀ (m : ℕ) (rs : List (List SatSym)) (s : cs_S),
    (∀ r ∈ rs, sep ∉ r) → cs_OI G n h C s → s.b.P = enc rs → s.b.I = List.replicate m true →
    s.b.Z.length + m ≤ h + 1 → s.b.R.length ≤ Lr → (enc rs).length ≤ LP →
    ExecLe cs_outL s.st
      (if cs_outF G n h C m s.b.R s.b.S s.b.Z rs then
        .norm {s with b := {s.b with I := [], R := s.b.R.drop (m * n), S := cs_outS n m s.b.R s.b.S, Z := List.replicate m false ++ s.b.Z, P := enc (rs.drop m)}, CN := List.replicate (cs_outC h m s.b.Z rs) true ++ s.CN}.st
        else .halt false)
      ((m + 1) * (cs_Tob n h Lr LP (cs_Tib n s.b.M.length (hv_Tsc n G)) + 2))
  | 0, rs, s, _, _, hP, hI, _, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast ?_ (by nlinarith)
    simp only [cs_outF, if_true]
    congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b; simp_all [cs_outS, cs_outC]
  | m + 1, rs, s, hrs, hi, hP, hI, hZ, hR, hLP => by
    set s' : cs_S := {s with b := {s.b with I := List.replicate m true}}
    have hi' : cs_OI G n h C s' := by
      obtain ⟨⟨⟩⟩ := hi; constructor <;> first | assumption | constructor <;> assumption
    have hb := cs_ex_ob G n h C hsep Lr LP rs hrs s' hi' hP (by simp [s']; omega) hR hC hLP
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe cs_ob s'.st r T →
        ExecLe (.pop 5 .brk cs_ob cs_ob) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hI, List.replicate_succ]) (by simpa [s'] using h)
    simp only [cs_outF]
    simp only [s'] at hb
    by_cases hok : (hv_permOk (hv_tk n s.b.R) s.b.S &&
        cs_inF G n (hv_tk n s.b.R) h C s.b.Z rs.head?) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s'' : cs_S := {s with b := {s.b with I := List.replicate m true, R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z, P := enc rs.tail}, CN := List.replicate (cs_inC h s.b.Z rs.head?) true ++ s.CN}
      have hi'' : cs_OI G n h C s'' := by
        obtain ⟨⟨⟩⟩ := hi; constructor <;> (try constructor) <;>
          simp_all [s'', hv_length_orV, hv_length_tk]
      have ih := cs_ex_outL G n h C hsep Lr LP hC m rs.tail s''
        (fun r hr => hrs r (List.mem_of_mem_tail hr)) hi'' rfl rfl
        (by simp [s'']; omega) (by simp [s'']; omega)
        (le_trans (by simpa using siv_length_enc_drop rs 1) hLP)
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp only [s'']
        split_ifs
        · congr 1; rcases s with ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b
          simp_all [cs_outS, cs_outC, List.drop_drop, List.drop_tail, List.replicate_succ',
            show n + m * n = (m + 1) * n by ring, Nat.add_comm, cs_rep_comm]
        · rfl
      · simp only [s'']
        generalize cs_Tob n h Lr LP (cs_Tib n (List.length s.b.M) (hv_Tsc n G)) = W
        nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      refine (ExecLe.loop_halt (hpre _ _ hb)).cast (by simp) ?_
      generalize cs_Tob n h Lr LP (cs_Tib n (List.length s.b.M) (hv_Tsc n G)) = W
      nlinarith

end Pnp.Karp.CommonSub
