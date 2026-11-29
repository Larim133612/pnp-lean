import Pnp.Karp.MTspVerA
import Pnp.Karp.TFIS

/-!
# Triangle-free INDEPENDENT SET ∈ NP: the deterministic triangle check

A triple loop over the vertices in the stack layout `hv_HS` of the HAMILTONIAN CYCLE verifier
(`Pnp/Karp/HamVer.lean`), with the loops `mtv_forC` of the metric TSP triangle check
(`Pnp/Karp/MTspVerA.lean`): `u` on `X` (`6`), `x` on `Z` (`8`), `v` on `Y` (`7`), all one-hot.

* `tfv_ne a b C`: run `C` unless the flag lists on `a` and `b` have equal length (copies on
  `F`, `XC`);
* `tfv_pr a b`: two scans (`hv_scanP`) setting `H` to "some `pos` entry joins `a` and `b`";
* `tfv_step`: halt `false` if `u — v`, `v — x` and `u — x` are all edges;
* `tfv_tri`, `tfv_ex_tri`, `tfv_triB_iff`: the triple loop and its meaning.
-/

namespace Pnp.Karp.TFIS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp

/-! ## A guard: run `C` unless two flag lists have equal length -/

def tfv_D (C : Cmd) (k : ℕ) : Cmd := .seq (drain k) (.seq C .brk)

def tfv_neB (C : Cmd) : Cmd :=
  .pop 13 (.pop 12 .brk (tfv_D C 12) (tfv_D C 12)) (.pop 12 (tfv_D C 13) .skip .skip)
    (.pop 12 (tfv_D C 13) .skip .skip)

def tfv_neL (C : Cmd) : Cmd := .loop (tfv_neB C)

def tfv_ne (a b : ℕ) (C : Cmd) : Cmd :=
  .seq (copyVia a 13 10) (.seq (copyVia b 12 10) (tfv_neL C))

theorem tfv_ex_Dl {c C : Cmd} (σ0 : ℕ → Str) (k : ℕ) (s t : hv_HS) (q : Bool) (Tin : ℕ)
    (hst : update s.st k [] = t.st)
    (hin : ExecLe C t.st (if q then .norm t.st else .halt false) Tin)
    (wrap : ∀ (r : Res) (T : ℕ), ExecLe (tfv_D C k) s.st r T → ExecLe c σ0 r (T + 2)) :
    ExecLe (.loop c) σ0 (if q then .norm t.st else .halt false)
      (2 * (s.st k).length + Tin + 5) := by
  have h1 := hv_ex_drain k s.st
  rw [hst] at h1
  cases q
  · exact (ExecLe.loop_halt (wrap _ _ (h1.seq_norm (ExecLe.seq_halt hin)))).cast rfl (by omega)
  · rw [if_pos rfl] at hin ⊢
    exact (ExecLe.loop_brk (wrap _ _ (h1.seq_norm (hin.seq_norm (ExecLe.brk _))))).cast rfl
      (by omega)

theorem tfv_ex_neL (C : Cmd) (q : Bool) (Tin : ℕ) (t : hv_HS)
    (hin : ExecLe C t.st (if q then .norm t.st else .halt false) Tin) :
    ∀ (L1 L2 : Str) (s : hv_HS), {s with F := [], XC := []} = t → s.F = L1 → s.XC = L2 →
    ExecLe (tfv_neL C) s.st
      (if decide (L1.length = L2.length) || q then .norm t.st else .halt false)
      (3 * L1.length + 2 * L2.length + Tin + 10)
  | [], [], s, hs, h1, h2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h1)
      (ExecLe.pop_nil (by simpa using h2) (ExecLe.brk _)))).cast ?_ (by omega)
    simp only [List.length_nil, decide_true, Bool.true_or, if_true]
    rw [← hs]; congr 1; cases s; simp_all
  | [], y :: L2, s, hs, h1, h2 => by
    have hD := tfv_ex_Dl (c := tfv_neB C) s.st 12 {s with XC := L2} t q Tin
      (by rw [hv_u12, ← hs]; congr 1; cases s; simp_all) hin
      (fun r T h => (ExecLe.pop_nil (k := 13) (by simpa using h1) (ExecLe.pop_same (k := 12)
        (b := y) (s := L2) (by simpa using h2) (by rw [hv_u12]; exact h))))
    exact hD.cast (by simp) (by simp; omega)
  | x :: L1, [], s, hs, h1, h2 => by
    have hD := tfv_ex_Dl (c := tfv_neB C) s.st 13 {s with F := L1} t q Tin
      (by rw [hv_u13, ← hs]; congr 1; cases s; simp_all) hin
      (fun r T h => (ExecLe.pop_same (k := 13) (b := x) (s := L1) (by simpa using h1)
        (by rw [hv_u13]; exact ExecLe.pop_nil (k := 12) (by simpa using h2) h)))
    exact hD.cast (by simp) (by simp; omega)
  | x :: L1, y :: L2, s, hs, h1, h2 => by
    have ih := tfv_ex_neL C q Tin t hin L1 L2 {s with F := L1, XC := L2}
      (by rw [← hs]) rfl rfl
    have hbody : ExecLe (tfv_neB C) s.st (.norm {s with F := L1, XC := L2}.st) 3 := by
      refine ExecLe.pop_same (b := x) (s := L1) (by simpa using h1) ?_
      rw [hv_u13]
      exact ExecLe.pop_same (b := y) (s := L2) (by simpa using h2)
        (by rw [hv_u12]; exact ExecLe.skip _)
    refine (ExecLe.loop_norm hbody ih).cast (by simp) (by simp; omega)

theorem tfv_st_678 (s : hv_HS) (a : ℕ) (ha : a = 6 ∨ a = 7 ∨ a = 8) :
    (({s with F := []} : hv_HS).st a = s.st a) ∧ (({s with XC := []} : hv_HS).st a = s.st a) ∧
    (∀ v, ({s with F := v} : hv_HS).st a = s.st a) ∧
    (∀ v, ({s with XC := v} : hv_HS).st a = s.st a) ∧
    (∀ v, ({s with H := v} : hv_HS).st a = s.st a) ∧
    (∀ v, ({s with RF := v} : hv_HS).st a = s.st a) ∧
    (∀ v, ({s with CT := v} : hv_HS).st a = s.st a) := by
  rcases ha with rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

theorem tfv_ex_ne (C : Cmd) (q : Bool) (Tc Nb : ℕ) (a b : ℕ) (ha : a = 6 ∨ a = 7 ∨ a = 8)
    (hb : b = 6 ∨ b = 7 ∨ b = 8) (s : hv_HS) (hF : s.F = []) (hXC : s.XC = []) (hT : s.T = [])
    (hA : (s.st a).length ≤ Nb) (hB : (s.st b).length ≤ Nb)
    (hC : ExecLe C s.st (if q then .norm s.st else .halt false) Tc) :
    ExecLe (tfv_ne a b C) s.st
      (if decide ((s.st a).length = (s.st b).length) || q then .norm s.st else .halt false)
      (15 * Nb + Tc + 18) := by
  have h1 := hv_ex_copy (a := a) (b := 13) (by omega) (by omega) (by decide) s.st
    (by simpa using hT)
  rw [hv_u13, hv_st13, hF, List.append_nil] at h1
  have e2 : ({s with F := s.st a} : hv_HS).st b = s.st b := (tfv_st_678 s b hb).2.2.1 _
  have h2 := hv_ex_copy (a := b) (b := 12) (by omega) (by omega) (by decide)
    {s with F := s.st a}.st (by simpa using hT)
  rw [hv_u12, hv_st12, e2] at h2
  have h3 := tfv_ex_neL C q Tc s hC (s.st a) (s.st b ++ s.XC)
    {s with F := s.st a, XC := s.st b ++ s.XC} (by cases s; simp_all) rfl rfl
  refine (h1.seq_norm (h2.seq_norm h3)).cast (by simp [hXC]) ?_
  simp [hXC]; omega

/-! ## Edge tests -/

theorem tfv_ex_scanP (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (a b : ℕ) (ha : a = 6 ∨ a = 7 ∨ a = 8) (hb : b = 6 ∨ b = 7 ∨ b = 8) (s : hv_HS) (h : Bool)
    (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = []) (hG : s.G = []) (hT : s.T = [])
    (hH : s.H = CookLevin.fl h) (hRF : s.RF = []) (hCT : s.CT = [])
    (hA : (s.st a).length ≤ Nb) (hB : (s.st b).length ≤ Nb) :
    ExecLe (hv_scanP a b) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS (s.st b) rows (s.st a))}.st)
      (5 * s.M.length + 26 * Nb + hv_Tsc Nb rows + 24) := by
  have h1 := hv_ex_copy (a := a) (b := 15) (by omega) (by omega) (by decide) s.st
    (by simpa using hT)
  rw [hv_u15, hv_st15, hRF, List.append_nil] at h1
  have e2 : ({s with RF := s.st a} : hv_HS).st b = s.st b := (tfv_st_678 s b hb).2.2.2.2.2.1 _
  have h2 := hv_ex_copy (a := b) (b := 16) (by omega) (by omega) (by decide)
    {s with RF := s.st a}.st (by simpa using hT)
  rw [hv_u16, hv_st16, e2] at h2
  have h3 := hv_ex_scanCore rows Nb {s with RF := s.st a, CT := s.st b ++ s.CT} h hsep hM hQ
    hCC hG hT hH (by simpa [hCT] using hB)
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by simp [hCT]; omega)
  congr 1; cases s; simp_all

def tfv_pr (a b : ℕ) : Cmd := .seq (hv_scanP a b) (hv_scanP b a)

def tfv_Tp (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  2 * (5 * Lm + 26 * Nb + hv_Tsc Nb rows + 24)

/-- The empty work stacks of the triangle check. -/
structure tfv_Emp (rows : List (List SatSym)) (s : hv_HS) : Prop where
  hM : s.M = enc rows
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hT : s.T = []
  hRF : s.RF = []
  hCT : s.CT = []
  hXC : s.XC = []
  hF : s.F = []
  hH : s.H = []

theorem tfv_ex_pr (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (a b : ℕ) (ha : a = 6 ∨ a = 7 ∨ a = 8) (hb : b = 6 ∨ b = 7 ∨ b = 8) (s : hv_HS)
    (he : tfv_Emp rows s) (hA : (s.st a).length ≤ Nb) (hB : (s.st b).length ≤ Nb) :
    ExecLe (tfv_pr a b) s.st
      (.norm {s with H := CookLevin.fl (hv_edgeB rows (s.st a) (s.st b))}.st)
      (tfv_Tp Nb rows s.M.length) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hRF, hCT, hXC, hF, hH⟩ := he
  have h1 := tfv_ex_scanP rows Nb hsep a b ha hb s false hM hQ hCC hG hT
    (by simp [hH, CookLevin.fl]) hRF hCT hA hB
  set s1 : hv_HS := {s with H := CookLevin.fl (false || hv_goS (s.st b) rows (s.st a))}
  have ea : s1.st a = s.st a := (tfv_st_678 s a ha).2.2.2.2.1 _
  have eb : s1.st b = s.st b := (tfv_st_678 s b hb).2.2.2.2.1 _
  have h2 := tfv_ex_scanP rows Nb hsep b a hb ha s1 _ hM hQ hCC hG hT rfl hRF hCT
    (by rw [eb]; exact hB) (by rw [ea]; exact hA)
  rw [ea, eb] at h2
  refine (h1.seq_norm h2).cast ?_ (by simp [tfv_Tp, s1]; omega)
  simp only [s1, hv_edgeB, Bool.false_or]

def tfv_tst (a b : ℕ) (C : Cmd) : Cmd := .seq (tfv_pr a b) (.pop 14 .skip .skip C)

theorem tfv_ex_tst (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (a b : ℕ) (ha : a = 6 ∨ a = 7 ∨ a = 8) (hb : b = 6 ∨ b = 7 ∨ b = 8) (s : hv_HS)
    (he : tfv_Emp rows s) (hA : (s.st a).length ≤ Nb) (hB : (s.st b).length ≤ Nb)
    (C : Cmd) (r : Res) (Tc : ℕ) (hC : ExecLe C s.st r Tc) :
    ExecLe (tfv_tst a b C) s.st (if hv_edgeB rows (s.st a) (s.st b) then r else .norm s.st)
      (tfv_Tp Nb rows s.M.length + Tc + 2) := by
  have h1 := tfv_ex_pr rows Nb hsep a b ha hb s he hA hB
  have hH := he.hH
  cases hE : hv_edgeB rows (s.st a) (s.st b)
  · rw [hE] at h1
    have e : ({s with H := CookLevin.fl false} : hv_HS) = s := by
      cases s; simp_all [CookLevin.fl]
    rw [e] at h1
    refine (h1.seq_norm (ExecLe.pop_nil (by simpa using hH) (ExecLe.skip _))).cast rfl
      (by omega)
  · rw [hE] at h1
    have e : update ({s with H := CookLevin.fl true} : hv_HS).st 14 [] = s.st := by
      rw [hv_u14]; cases s; simp_all
    refine (h1.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (by rw [e]; exact hC))).cast rfl (by omega)

/-- The triangle test of the vertices on `X`, `Y`, `Z`. -/
def tfv_step : Cmd := tfv_tst 6 7 (tfv_tst 7 8 (tfv_tst 6 8 (.halt false)))

def tfv_Tst (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  3 * (tfv_Tp Nb rows Lm + 2) + 1

theorem tfv_ex_step (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (hX : s.X.length ≤ Nb) (hY : s.Y.length ≤ Nb)
    (hZ : s.Z.length ≤ Nb) :
    ExecLe tfv_step s.st
      (if !(hv_edgeB rows s.X s.Y && hv_edgeB rows s.Y s.Z && hv_edgeB rows s.X s.Z) then
        .norm s.st else .halt false) (tfv_Tst Nb rows s.M.length) := by
  have h3 := tfv_ex_tst rows Nb hsep 6 8 (by omega) (by omega) s he hX hZ _ _ _
    (ExecLe.halt false s.st)
  have h2 := tfv_ex_tst rows Nb hsep 7 8 (by omega) (by omega) s he hY hZ _ _ _ h3
  have h1 := tfv_ex_tst rows Nb hsep 6 7 (by omega) (by omega) s he hX hY _ _ _ h2
  simp only [hv_st6, hv_st7, hv_st8] at h1
  refine h1.cast ?_ (by unfold tfv_Tst; omega)
  rcases Bool.eq_false_or_eq_true (hv_edgeB rows s.X s.Y) with e1 | e1 <;>
  rcases Bool.eq_false_or_eq_true (hv_edgeB rows s.Y s.Z) with e2 | e2 <;>
  rcases Bool.eq_false_or_eq_true (hv_edgeB rows s.X s.Z) with e3 | e3 <;> simp [e1, e2, e3]

/-! ## The body: distinct vertices, then the triangle test -/

def tfv_body : Cmd := tfv_ne 6 7 (tfv_ne 7 8 (tfv_ne 6 8 tfv_step))

/-- What the body checks for `u` (on `X`), `v` (on `Y`), `x` (on `Z`). -/
def tfv_ok (rows : List (List SatSym)) (u v x : ℕ) : Bool :=
  decide (u = v) || (decide (v = x) || (decide (u = x) ||
    !(hv_edgeB rows (mtv_oh u) (mtv_oh v) && hv_edgeB rows (mtv_oh v) (mtv_oh x) &&
      hv_edgeB rows (mtv_oh u) (mtv_oh x))))

def tfv_Tb (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  tfv_Tst Nb rows Lm + 3 * (15 * Nb + 18)

theorem tfv_ex_body (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (u v x : ℕ) (hX : s.X = mtv_oh u) (hY : s.Y = mtv_oh v)
    (hZ : s.Z = mtv_oh x) (hu : u < Nb) (hv : v < Nb) (hx : x < Nb) :
    ExecLe tfv_body s.st (if tfv_ok rows u v x then .norm s.st else .halt false)
      (tfv_Tb Nb rows s.M.length) := by
  have hX' : s.X.length ≤ Nb := by rw [hX, mtv_length_oh]; omega
  have hY' : s.Y.length ≤ Nb := by rw [hY, mtv_length_oh]; omega
  have hZ' : s.Z.length ≤ Nb := by rw [hZ, mtv_length_oh]; omega
  have h0 := tfv_ex_step rows Nb hsep s he hX' hY' hZ'
  have h1 := tfv_ex_ne _ _ _ Nb 6 8 (by omega) (by omega) s he.hF he.hXC he.hT hX' hZ' h0
  have h2 := tfv_ex_ne _ _ _ Nb 7 8 (by omega) (by omega) s he.hF he.hXC he.hT hY' hZ' h1
  have h3 := tfv_ex_ne _ _ _ Nb 6 7 (by omega) (by omega) s he.hF he.hXC he.hT hX' hY' h2
  simp only [hv_st6, hv_st7, hv_st8, hX, hY, hZ, mtv_length_oh, Nat.add_right_cancel_iff] at h3
  exact h3.cast rfl (by unfold tfv_Tb; omega)

/-! ## The three loops -/

def tfv_inner : Cmd := mtv_forC 11 7 tfv_body

def tfv_Tin (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  n * (tfv_Tb n rows Lm + 2) + 7 * n + 12

theorem tfv_ex_inner (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (u x : ℕ) (hX : s.X = mtv_oh u) (hZ : s.Z = mtv_oh x)
    (hY : s.Y = []) (hK : s.K = []) (hN : s.N = List.replicate n true) (hu : u < n)
    (hx : x < n) :
    ExecLe tfv_inner s.st
      (if (List.range n).all (fun b => tfv_ok rows u b x) then .norm s.st else .halt false)
      (tfv_Tin n rows s.M.length) := by
  refine mtv_ex_forC 11 7 (by decide) (by decide) (by decide) (by decide) (by decide) _ s.st _ _ n
    (by simpa using hN) (by simpa using he.hT) (by simpa using hY) (by simpa using hK)
    (fun b k hb => ?_)
  rw [hv_u7, hv_u11]
  exact tfv_ex_body rows n hsep {s with Y := mtv_oh b, K := List.replicate k true}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u b x hX rfl hZ hu hb hx

def tfv_mid : Cmd := mtv_forC 9 8 tfv_inner

def tfv_Tmid (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  n * (tfv_Tin n rows Lm + 2) + 7 * n + 12

theorem tfv_ex_mid (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (u : ℕ) (hX : s.X = mtv_oh u) (hZ : s.Z = [])
    (hS : s.S = []) (hY : s.Y = []) (hK : s.K = []) (hN : s.N = List.replicate n true)
    (hu : u < n) :
    ExecLe tfv_mid s.st
      (if (List.range n).all (fun x => (List.range n).all (fun b => tfv_ok rows u b x)) then
        .norm s.st else .halt false) (tfv_Tmid n rows s.M.length) := by
  refine mtv_ex_forC 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) _ s.st _ _ n
    (by simpa using hN) (by simpa using he.hT) (by simpa using hZ) (by simpa using hS)
    (fun x k hx => ?_)
  rw [hv_u8, hv_u9]
  exact tfv_ex_inner rows n hsep {s with Z := mtv_oh x, S := List.replicate k true}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u x hX rfl hY hK hN hu hx

def tfv_tri : Cmd := mtv_forC 5 6 tfv_mid

def tfv_Ttri (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  n * (tfv_Tmid n rows Lm + 2) + 7 * n + 12

/-- What the triangle check computes. -/
def tfv_triB (rows : List (List SatSym)) (n : ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun x => (List.range n).all fun v =>
    tfv_ok rows u v x

theorem tfv_ex_tri (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (hX : s.X = []) (hI : s.I = []) (hZ : s.Z = [])
    (hS : s.S = []) (hY : s.Y = []) (hK : s.K = []) (hN : s.N = List.replicate n true) :
    ExecLe tfv_tri s.st (if tfv_triB rows n then .norm s.st else .halt false)
      (tfv_Ttri n rows s.M.length) := by
  refine mtv_ex_forC 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) _ s.st _ _ n
    (by simpa using hN) (by simpa using he.hT) (by simpa using hX) (by simpa using hI)
    (fun u k hu => ?_)
  rw [hv_u6, hv_u5]
  exact tfv_ex_mid rows n hsep {s with X := mtv_oh u, I := List.replicate k true}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u rfl hZ hS hY hK hN hu

/-! ## Meaning of the check -/

theorem tfv_edgeB_oh (rows : List (List SatSym)) (u v : ℕ) :
    hv_edgeB rows (mtv_oh u) (mtv_oh v) = true ↔
      Pnp.Karp.POKnap.ent rows u v = pos ∨ Pnp.Karp.POKnap.ent rows v u = pos := by
  rw [hv_edgeB_iff]
  simp only [mtv_oh_getD, decide_eq_true_eq, Pnp.Karp.POKnap.ent]
  constructor
  · rintro ⟨i, j, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩

theorem tfv_ok_iff (rows : List (List SatSym)) (u v x : ℕ) :
    tfv_ok rows u v x = true ↔ (tAdj rows u v → tAdj rows v x → tAdj rows u x → False) := by
  unfold tfv_ok tAdj
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  have e1 := tfv_edgeB_oh rows u v
  have e2 := tfv_edgeB_oh rows v x
  have e3 := tfv_edgeB_oh rows u x
  constructor
  · rintro (h | h | h | (h | h) | h) ⟨h1, h1'⟩ ⟨h2, h2'⟩ ⟨h3, h3'⟩
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · rw [h] at e1; exact absurd (e1.2 h1') (by simp)
    · rw [h] at e2; exact absurd (e2.2 h2') (by simp)
    · rw [h] at e3; exact absurd (e3.2 h3') (by simp)
  · intro H
    by_cases huv : u = v
    · exact Or.inl huv
    by_cases hvx : v = x
    · exact Or.inr (Or.inl hvx)
    by_cases hux : u = x
    · exact Or.inr (Or.inr (Or.inl hux))
    refine Or.inr (Or.inr (Or.inr ?_))
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    exact H ⟨huv, e1.1 hc.1.1⟩ ⟨hvx, e2.1 hc.1.2⟩ ⟨hux, e3.1 hc.2⟩

theorem tfv_triB_iff (rows : List (List SatSym)) (n : ℕ) :
    tfv_triB rows n = true ↔ ∀ a < n, ∀ b < n, ∀ c < n,
      tAdj rows a b → tAdj rows b c → tAdj rows a c → False := by
  simp only [tfv_triB, List.all_eq_true, List.mem_range, tfv_ok_iff]
  constructor
  · intro h a ha b hb c hc
    exact h a ha c hc b hb
  · intro h a ha c hc b hb
    exact h a ha b hb c hc

end Pnp.Karp.TFIS
