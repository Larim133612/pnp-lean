import Pnp.Karp.SplitDS
import Pnp.Karp.HamVer
import Pnp.Karp.DomSetNP

/-!
# Split DOMINATING SET ∈ NP: the split check (pair loop)

The split check runs on the stack layout `hv_HS` of `Pnp/Karp/HamVer.lean`, with `M` (stack `1`)
the internal code of all rows `L = clauses w` (the budget row first, so that graph vertex `u`
is row `u + 1`), `N = 1^n` (stack `4`, `n = |L| - 1`), the colour vector `C` on `Z` (stack `8`).
For every pair `(u, v)` of vertices `< n`, with one-hot vectors `e_u = 0^u 1` (`sdv_e`) on `X`
(stack `6`) and `e_v` on `Y` (stack `7`), two scans (`hv_scanCore`, row flags `false :: e_u`,
column template `e_v`, and vice versa) compute the adjacency flag `H`; then the colours
`C_u` (static in the inner loop), `C_v` (stack `2`) and `[u = v]` (stack `12`, a copy of `e_u`)
decide (`sdv_bad`): two distinct clique vertices must be adjacent, two independent vertices
(equal or not) must not.

* `sdv_ex_iL`: the inner loop over `v`; `sdv_ex_oL`: the outer loop over `u` (colours `C_u`
  popped from stack `13`).
-/

namespace Pnp.Karp.SplitDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Semantics -/

/-- The one-hot vector of `u`. -/
def sdv_e (u : ℕ) : Str := List.replicate u false ++ [true]

/-- A violated pair: colours `cu`, `cv`, equality `d`, adjacency `h`. -/
def sdv_bad (cu cv d h : Bool) : Bool := (cu && cv && !d && !h) || (!cu && !cv && h)

/-- Adjacency between the rows flagged by `X` (shifted past the budget row) and `Y`. -/
def sdv_adj (L : List (List SatSym)) (X Y : Str) : Bool :=
  hv_goS Y L (false :: X) || hv_goS X L (false :: Y)

/-- The inner loop accepts. -/
def sdv_inOk (L : List (List SatSym)) (X : Str) (cu : Bool) : ℕ → ℕ → Str → Str → Bool
  | 0, _, _, _ => true
  | k + 1, v, XC, P => !sdv_bad cu (P.headD false) (XC.headD false) (sdv_adj L X (sdv_e v)) &&
      sdv_inOk L X cu k (v + 1) XC.tail P.tail

/-- The outer loop accepts. -/
def sdv_outOk (L : List (List SatSym)) (C : Str) (n : ℕ) : ℕ → ℕ → Str → Bool
  | 0, _, _ => true
  | k + 1, u, F => sdv_inOk L (sdv_e u) (F.headD false) n 0 (sdv_e u) C &&
      sdv_outOk L C n k (u + 1) F.tail

theorem sdv_e_succ (u : ℕ) : sdv_e (u + 1) = false :: sdv_e u := by
  simp [sdv_e, List.replicate_succ]

theorem sdv_e_length (u : ℕ) : (sdv_e u).length = u + 1 := by simp [sdv_e]

/-! ## Generic pop -/

theorem sdv_popD {k : ℕ} {c : Bool → Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h : ExecLe (c ((σ k).headD false)) (update σ k (σ k).tail) r T) :
    ExecLe (.pop k (c false) (c false) (c true)) σ r (T + 1) := by
  cases hk : σ k with
  | nil =>
    rw [hk] at h
    simp only [List.headD_nil, List.tail_nil] at h
    rw [← hk, update_eq_self] at h
    exact ExecLe.pop_nil hk h
  | cons b l =>
    rw [hk] at h
    simp only [List.headD_cons, List.tail_cons] at h
    refine ExecLe.pop_cons hk ?_
    cases b <;> exact h

/-! ## The two scans -/

def sdv_sc (a b : ℕ) : Cmd :=
  .seq (copyVia a 15 10) (.seq (.push 15 false) (.seq (copyVia b 16 10) hv_scanCore))

theorem sdv_ex_sc67 (L : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ L, sep ∉ r) (hM : s.M = enc L) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ Nb) (hY : s.Y.length ≤ Nb) :
    ExecLe (sdv_sc 6 7) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.Y L (false :: s.X))}.st)
      (5 * s.M.length + 30 * Nb + hv_Tsc Nb L + 30) := by
  have h1 := hv_ex_copy (a := 6) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st6, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h1b := ExecLe.push 15 false {s with RF := s.X}.st
  simp only [hv_st15, hv_u15] at h1b
  have h2 := hv_ex_copy (a := 7) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := false :: s.X}.st (by simpa)
  simp only [hv_st7, hv_st16, hv_u16] at h2
  have h3 := hv_ex_scanCore L Nb {s with RF := false :: s.X, CT := s.Y ++ s.CT} h hsep hM hQ
    hCC hG hT hH (by simp [hCT]; omega)
  simp only at h3
  refine (h1.seq_norm (h1b.seq_norm (h2.seq_norm h3))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [List.length_cons]; omega

theorem sdv_ex_sc76 (L : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ L, sep ∉ r) (hM : s.M = enc L) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ Nb) (hY : s.Y.length ≤ Nb) :
    ExecLe (sdv_sc 7 6) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.X L (false :: s.Y))}.st)
      (5 * s.M.length + 30 * Nb + hv_Tsc Nb L + 30) := by
  have h1 := hv_ex_copy (a := 7) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h1b := ExecLe.push 15 false {s with RF := s.Y}.st
  simp only [hv_st15, hv_u15] at h1b
  have h2 := hv_ex_copy (a := 6) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := false :: s.Y}.st (by simpa)
  simp only [hv_st6, hv_st16, hv_u16] at h2
  have h3 := hv_ex_scanCore L Nb {s with RF := false :: s.Y, CT := s.X ++ s.CT} h hsep hM hQ
    hCC hG hT hH (by simp [hCT]; omega)
  simp only at h3
  refine (h1.seq_norm (h1b.seq_norm (h2.seq_norm h3))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [List.length_cons]; omega

/-! ## The decision -/

def sdv_dC (cu d cv h : Bool) : Cmd := if sdv_bad cu cv d h then .halt false else .skip
def sdv_dB (cu d cv : Bool) : Cmd :=
  .pop 14 (sdv_dC cu d cv false) (sdv_dC cu d cv false) (sdv_dC cu d cv true)
def sdv_dA (cu d : Bool) : Cmd := .pop 2 (sdv_dB cu d false) (sdv_dB cu d false) (sdv_dB cu d true)
def sdv_dec (cu : Bool) : Cmd := .pop 12 (sdv_dA cu false) (sdv_dA cu false) (sdv_dA cu true)

theorem sdv_ex_dec (cu : Bool) (s : hv_HS) (h : Bool) (hH : s.H = CookLevin.fl h) :
    ExecLe (sdv_dec cu) s.st
      (if sdv_bad cu (s.P.headD false) (s.XC.headD false) h then .halt false
        else .norm {s with XC := s.XC.tail, P := s.P.tail, H := []}.st) 4 := by
  refine sdv_popD (c := sdv_dA cu) ?_
  simp only [hv_st12, hv_u12]
  refine sdv_popD (c := sdv_dB cu (s.XC.headD false)) ?_
  simp only [hv_st2, hv_u2]
  refine sdv_popD (c := sdv_dC cu (s.XC.headD false) (s.P.headD false)) ?_
  simp only [hv_st14, hv_u14, hH]
  have e1 : (CookLevin.fl h).headD false = h := by cases h <;> rfl
  have e2 : (CookLevin.fl h).tail = [] := by cases h <;> rfl
  rw [e1, e2]
  unfold sdv_dC
  split_ifs
  · exact (ExecLe.halt false _).cast rfl (by omega)
  · exact (ExecLe.skip _).cast rfl (by omega)

/-! ## The inner loop -/

def sdv_iB (cu : Bool) : Cmd :=
  .seq (sdv_sc 6 7) (.seq (sdv_sc 7 6) (.seq (sdv_dec cu) (.push 7 false)))

def sdv_iL (cu : Bool) : Cmd := .loop (.pop 11 .brk (sdv_iB cu) (sdv_iB cu))

/-- Cost of one pair. -/
def sdv_Tb (Lm Nb Ts : ℕ) : ℕ := 10 * Lm + 60 * Nb + 2 * Ts + 70

theorem sdv_ex_iB (L : List (List SatSym)) (Nb : ℕ) (cu : Bool) (s : hv_HS)
    (hsep : ∀ r ∈ L, sep ∉ r) (hM : s.M = enc L) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = []) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ Nb) (hY : s.Y.length ≤ Nb) :
    ExecLe (sdv_iB cu) s.st
      (if sdv_bad cu (s.P.headD false) (s.XC.headD false) (sdv_adj L s.X s.Y) then .halt false
        else .norm {s with XC := s.XC.tail, P := s.P.tail, Y := false :: s.Y}.st)
      (sdv_Tb s.M.length Nb (hv_Tsc Nb L)) := by
  have h1 := sdv_ex_sc67 L Nb s false hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl])
    hRF hCT hX hY
  have h2 := sdv_ex_sc76 L Nb {s with H := CookLevin.fl (false || hv_goS s.Y L (false :: s.X))}
    (false || hv_goS s.Y L (false :: s.X)) hsep hM hQ hCC hG hT rfl hRF hCT hX hY
  simp only at h2
  have h3 := sdv_ex_dec cu {s with H := CookLevin.fl ((false || hv_goS s.Y L (false :: s.X)) || hv_goS s.X L (false :: s.Y))} _ rfl
  simp only [Bool.false_or] at h3
  have hadj : (hv_goS s.Y L (false :: s.X) || hv_goS s.X L (false :: s.Y)) =
      sdv_adj L s.X s.Y := rfl
  rw [hadj] at h3
  simp only [Bool.false_or] at h2
  unfold sdv_Tb
  split_ifs with hb
  · rw [if_pos hb] at h3
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl (by omega)
  · rw [if_neg hb] at h3
    have h4 := ExecLe.push 7 false
      {s with H := [], XC := s.XC.tail, P := s.P.tail}.st
    simp only [hv_st7, hv_u7] at h4
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ (by omega)
    congr 1; cases s; simp_all

theorem sdv_ex_iL (L : List (List SatSym)) (Nb : ℕ) (cu : Bool) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS) (v : ℕ), s.M = enc L → s.Q = [] → s.CC = [] → s.G = [] →
    s.T = [] → s.H = [] → s.RF = [] → s.CT = [] → s.X.length ≤ Nb → v + k ≤ Nb →
    s.K = List.replicate k true → s.Y = sdv_e v →
    ExecLe (sdv_iL cu) s.st
      (if sdv_inOk L s.X cu k v s.XC s.P then
        .norm {s with K := [], Y := sdv_e (v + k), XC := s.XC.drop k, P := s.P.drop k}.st
      else .halt false)
      (k * (sdv_Tb s.M.length Nb (hv_Tsc Nb L) + 1) + 2)
  | 0, s, v, _, _, _, _, _, _, _, _, _, _, hK, hY => by
    simp only [sdv_inOk, if_true]
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hK) (ExecLe.brk _))).cast ?_
      (by omega)
    congr 1; cases s; simp_all
  | k + 1, s, v, hM, hQ, hCC, hG, hT, hH, hRF, hCT, hX, hv, hK, hY => by
    have hYl : s.Y.length ≤ Nb := by rw [hY, sdv_e_length]; omega
    have hb := sdv_ex_iB L Nb cu {s with K := List.replicate k true} hsep hM hQ hCC hG hT hH
      hRF hCT hX hYl
    simp only at hb
    have hK' : s.st 11 = true :: List.replicate k true := by
      simp [hK, List.replicate_succ]
    simp only [sdv_inOk, Bool.and_eq_true, Bool.not_eq_true']
    rw [show sdv_e v = s.Y from hY.symm]
    by_cases hbad : sdv_bad cu (s.P.headD false) (s.XC.headD false) (sdv_adj L s.X s.Y) = true
    · rw [if_pos hbad] at hb
      rw [if_neg (by rw [hbad]; simp)]
      refine (ExecLe.loop_halt (ExecLe.pop_cons hK' (by simpa using hb))).cast rfl ?_
      rw [Nat.succ_mul]; omega
    · rw [if_neg hbad] at hb
      have ih := sdv_ex_iL L Nb cu hsep k
        {s with K := List.replicate k true, XC := s.XC.tail, P := s.P.tail, Y := false :: s.Y}
        (v + 1) hM hQ hCC hG hT hH hRF hCT hX (by omega) rfl (by rw [hY, sdv_e_succ])
      simp only at ih
      have hstep := ExecLe.loop_norm (ExecLe.pop_cons hK' (by simpa using hb)) ih
      refine hstep.cast ?_ ?_
      · simp only [Bool.not_eq_true] at hbad
        simp only [hbad, true_and]
        by_cases hin : sdv_inOk L s.X cu k (v + 1) s.XC.tail s.P.tail = true
        · rw [if_pos hin, if_pos hin]
          congr 1
          simp only [List.drop_tail, show v + 1 + k = v + (k + 1) by omega]
        · rw [if_neg hin, if_neg hin]
      · rw [Nat.succ_mul]; omega

/-! ## The outer loop -/

def sdv_oI (cu : Bool) : Cmd := .seq (sdv_iL cu) (.seq (drain 7) (.push 6 false))

def sdv_oB : Cmd :=
  .seq (copyVia 6 12 10) (.seq (copyVia 8 2 10) (.seq (copyVia 4 11 10) (.seq (.push 7 true)
    (.pop 13 (sdv_oI false) (sdv_oI false) (sdv_oI true)))))

def sdv_oL : Cmd := .loop (.pop 5 .brk sdv_oB sdv_oB)

/-- Cost of one outer iteration. -/
def sdv_To (n Tb : ℕ) : ℕ := n * (Tb + 1) + 20 * n + 40

theorem sdv_ex_oL (L : List (List SatSym)) (n : ℕ) (C : Str) (hsep : ∀ r ∈ L, sep ∉ r)
    (hC : C.length = n) :
    ∀ (k : ℕ) (s : hv_HS) (u : ℕ), s.M = enc L → s.Q = [] → s.CC = [] → s.G = [] →
    s.T = [] → s.H = [] → s.RF = [] → s.CT = [] → s.K = [] → s.Y = [] → s.XC = [] →
    s.P = [] → s.N = List.replicate n true → s.Z = C → u + k ≤ n →
    s.I = List.replicate k true → s.X = sdv_e u →
    ExecLe sdv_oL s.st
      (if sdv_outOk L C n k u s.F then
        .norm {s with I := [], X := sdv_e (u + k), F := s.F.drop k}.st
      else .halt false)
      (k * (sdv_To n (sdv_Tb s.M.length n (hv_Tsc n L)) + 1) + 2)
  | 0, s, u, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hI, hX => by
    simp only [sdv_outOk, if_true]
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast ?_
      (by omega)
    congr 1; cases s; simp_all
  | k + 1, s, u, hM, hQ, hCC, hG, hT, hH, hRF, hCT, hK, hY, hXC, hP, hN, hZ, hu, hI, hX => by
    have hI' : s.st 5 = true :: List.replicate k true := by
      simp [hI, List.replicate_succ]
    set s0 : hv_HS := {s with I := List.replicate k true}
    have c1 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide) s0.st
      (by simpa [s0])
    simp only [hv_st6, hv_st12, hv_u12, s0] at c1
    have c2 := hv_ex_copy (a := 8) (b := 2) (by decide) (by decide) (by decide)
      {s with I := List.replicate k true, XC := s.X ++ s.XC}.st (by simpa)
    simp only [hv_st8, hv_st2, hv_u2] at c2
    have c3 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
      {s with I := List.replicate k true, XC := s.X ++ s.XC, P := s.Z ++ s.P}.st (by simpa)
    simp only [hv_st4, hv_st11, hv_u11] at c3
    set s3 : hv_HS := {s with I := List.replicate k true, XC := s.X ++ s.XC, P := s.Z ++ s.P, K := s.N ++ s.K}
    have c4 := ExecLe.push 7 true s3.st
    simp only [hv_st7, hv_u7, s3] at c4
    set s1 : hv_HS := {s with I := List.replicate k true, XC := s.X ++ s.XC, P := s.Z ++ s.P, K := s.N ++ s.K, Y := true :: s.Y}
    have hXl : s.X.length ≤ n := by rw [hX, sdv_e_length]; omega
    have hin := sdv_ex_iL L n (s.F.headD false) hsep n {s1 with F := s.F.tail} 0 hM hQ hCC hG hT
      hH hRF hCT hXl (by omega) (by simp [s1, hN, hK]) (by simp [s1, hY, sdv_e])
    simp only [s1, Nat.zero_add] at hin
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe (sdv_oI (s.F.headD false))
        {s1 with F := s.F.tail}.st r T →
        ExecLe (.pop 5 .brk sdv_oB sdv_oB) s.st r
          (T + 1 + (5 * s.X.length + 4 + (5 * s.Z.length + 4 + (5 * s.N.length + 4 + 1))) + 1) := by
      intro r T h
      have hp : ExecLe (.pop 13 (sdv_oI false) (sdv_oI false) (sdv_oI true)) s1.st r (T + 1) :=
        sdv_popD (by simpa [s1] using h)
      refine ExecLe.pop_cons hI' ?_
      simp only [if_true, hv_u5]
      have hc := c1.seq_norm (c2.seq_norm (c3.seq_norm (c4.seq_norm hp)))
      exact hc.cast rfl (by omega)
    have hTb : (s1.M).length = s.M.length := rfl
    have hlens : s.Z.length = n ∧ s.N.length = n := by simp [hZ, hC, hN]
    simp only [sdv_outOk, Bool.and_eq_true]
    have hokE : sdv_inOk L s.X (s.F.headD false) n 0 (s.X ++ s.XC) (s.Z ++ s.P) =
        sdv_inOk L (sdv_e u) (s.F.headD false) n 0 (sdv_e u) C := by
      rw [hX, hZ, hXC, hP, List.append_nil, List.append_nil]
    rw [← hokE]
    by_cases hok : sdv_inOk L s.X (s.F.headD false) n 0 (s.X ++ s.XC) (s.Z ++ s.P) = true
    · rw [if_pos hok] at hin
      have hd := hv_ex_drain 7 {s1 with F := s.F.tail, K := [], Y := sdv_e n, XC := (s.X ++ s.XC).drop n, P := (s.Z ++ s.P).drop n}.st
      simp only [hv_st7, hv_u7, sdv_e_length] at hd
      have hp := ExecLe.push 6 false {s1 with F := s.F.tail, K := [], Y := [], XC := (s.X ++ s.XC).drop n, P := (s.Z ++ s.P).drop n}.st
      simp only [hv_st6, hv_u6, s1] at hp
      have hb := hpre _ _ (hin.seq_norm (hd.seq_norm hp))
      have ih := sdv_ex_oL L n C hsep hC k {s with I := List.replicate k true, X := sdv_e (u + 1), F := s.F.tail} (u + 1) hM hQ hCC hG hT hH hRF hCT hK hY hXC hP hN hZ
        (by omega) rfl rfl
      simp only at ih
      have hx : (s.X ++ s.XC).drop n = [] := List.drop_eq_nil_of_le (by simp [hXC]; omega)
      have hz : (s.Z ++ s.P).drop n = [] := List.drop_eq_nil_of_le (by simp [hP]; omega)
      rw [hx, hz] at hb
      have hb' : ExecLe (.pop 5 .brk sdv_oB sdv_oB) s.st
          (.norm {s with I := List.replicate k true, X := sdv_e (u + 1), F := s.F.tail}.st)
          (sdv_To n (sdv_Tb s.M.length n (hv_Tsc n L))) := by
        refine hb.cast ?_ ?_
        · congr 1; cases s; simp_all [sdv_e_succ]
        · rw [hlens.1, hlens.2]; unfold sdv_To; omega
      refine (ExecLe.loop_norm hb' ih).cast ?_ ?_
      · simp only [hok, true_and]
        by_cases hin2 : sdv_outOk L C n k (u + 1) s.F.tail = true
        · rw [if_pos hin2, if_pos hin2]
          congr 1
          simp only [List.drop_tail, show u + 1 + k = u + (k + 1) by omega]
        · rw [if_neg hin2, if_neg hin2]
      · rw [Nat.succ_mul]; omega
    · rw [if_neg hok] at hin
      have hb := hpre _ _ (ExecLe.seq_halt hin)
      refine (ExecLe.loop_halt hb).cast ?_ ?_
      · rw [if_neg (fun h => hok h.1)]
      · have h1 := Nat.le_mul_of_pos_left (sdv_To n (sdv_Tb s.M.length n (hv_Tsc n L)) + 1)
          (show 0 < k + 1 by omega)
        have := hXl
        have := hlens
        unfold sdv_To at h1 ⊢
        omega

end Pnp.Karp.SplitDS
