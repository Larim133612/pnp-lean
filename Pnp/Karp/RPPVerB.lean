import Pnp.Karp.RPPVerA

/-!
# RURAL POSTMAN ∈ NP: the verifier, part B (diagonal, steps, main loop)

With `n` matrix rows the certificate is `B_0 (1 B_1) (1 B_2) … (1 B_{L-1}) 0` with blocks `B_i`
of `n` bits (the walk `σ_i`, one-hot).  The verifier works on a copy `W` of the matrix (code on
stack `1`):

1. `rv_diag`: for `u < n` rewrite the entry `(u, u)` (`pos ↦ neg`), so that diagonal entries
   are never required;
2. per step `(X, Y) = (B_i, B_{i+1})` (`rv_chk`): `X` is one-hot and differs from the previous
   block `S` (`hv_permC`); the entry `(X, Y)` or `(Y, X)` is an edge (`pos` or `neg`), and both
   are rewritten `pos ↦ neg` (two rewriting scans `rv_rwP`); `S := X`, `X := Y`;
3. the main loop runs at most `|br|` times (the budget on stack `5`); a `0` (or the end of the
   certificate) instead of a `1` before a block ends the walk: the last step goes back to the copy
   `Z` of `B_0`, `B_0` is checked against the last block, and the walk is accepted iff no `pos`
   entry (`< n`) is left (`hv_scanP 4 4`).
-/

namespace Pnp.Karp.RPP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.HamComp

/-! ## Preservation of the shape -/

theorem rv_Tsc_rw (Nb : ℕ) (C : Str) : ∀ (rows : List (List SatSym)) (RF : Str),
    hv_Tsc Nb (rv_rw C rows RF) = hv_Tsc Nb rows
  | [], _ => rfl
  | r :: rows, RF => by simp only [rv_rw, hv_Tsc, rv_length_rwR, rv_Tsc_rw Nb C rows]

/-! ## The diagonal -/

/-- The rows after `k` diagonal rewrites starting with the flags `X`. -/
def rv_dgF : ℕ → Str → List (List SatSym) → List (List SatSym)
  | 0, _, W => W
  | k + 1, X, W => rv_dgF k (false :: X) (rv_rw X W X)

theorem rv_dgF_sep : ∀ (k : ℕ) (X : Str) (W : List (List SatSym)), (∀ r ∈ W, sep ∉ r) →
    ∀ r ∈ rv_dgF k X W, sep ∉ r
  | 0, _, _, h => h
  | k + 1, X, W, h => rv_dgF_sep k _ _ (rv_rw_sep X W X h)

theorem rv_dgF_len : ∀ (k : ℕ) (X : Str) (W : List (List SatSym)),
    (enc (rv_dgF k X W)).length = (enc W).length
  | 0, _, _ => rfl
  | k + 1, X, W => by rw [rv_dgF, rv_dgF_len k, rv_length_enc_rw]

theorem rv_dgF_Tsc (Nb : ℕ) : ∀ (k : ℕ) (X : Str) (W : List (List SatSym)),
    hv_Tsc Nb (rv_dgF k X W) = hv_Tsc Nb W
  | 0, _, _ => rfl
  | k + 1, X, W => by rw [rv_dgF, rv_dgF_Tsc Nb k, rv_Tsc_rw]

def rv_dB : Cmd := .seq (rv_rwP 6 6) (.seq (drain 14) (.push 6 false))
def rv_dL : Cmd := .loop (.pop 11 .brk rv_dB rv_dB)
def rv_diag : Cmd := .seq (.push 6 true) (.seq (copyVia 4 11 10) (.seq rv_dL (drain 6)))

theorem rv_ex_dB (Nb : ℕ) (s : hv_HS) (W : List (List SatSym)) (hsep : ∀ r ∈ W, sep ∉ r)
    (hM : s.M = enc W) (hP : s.P = []) (hCC : s.CC = []) (hG : s.G = []) (hT : s.T = [])
    (hH : s.H = []) (hRF : s.RF = []) (hCT : s.CT = []) (hX : s.X.length ≤ Nb) :
    ExecLe rv_dB s.st (.norm {s with X := false :: s.X, M := enc (rv_rw s.X W s.X)}.st)
      (2 * s.M.length + 19 * Nb + hv_Tsc Nb W + 30) := by
  have h1 := rv_ex_rwP 6 6 (by decide) (by decide) W Nb s false hsep hM hP hCC hG hT
    (by simp [hH, CookLevin.fl]) hRF hCT (by simp [hX]) rfl
  simp only [hv_st6] at h1
  have h2 := hv_ex_drain 14 {s with M := enc (rv_rw s.X W s.X),
                                    H := CookLevin.fl (false || rv_hit s.X W s.X)}.st
  simp only [hv_u14, hv_st14] at h2
  have h3 := ExecLe.push 6 false {s with M := enc (rv_rw s.X W s.X), H := []}.st
  simp only [hv_u6, hv_st6] at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 1; cases s; simp_all
  · have : (CookLevin.fl (false || rv_hit s.X W s.X)).length ≤ 1 := by
      cases rv_hit s.X W s.X <;> simp [CookLevin.fl]
    omega

theorem rv_ex_dL (Nb Lm Ts : ℕ) : ∀ (k : ℕ) (s : hv_HS) (W : List (List SatSym)),
    (∀ r ∈ W, sep ∉ r) → s.M = enc W → s.K = List.replicate k true → s.P = [] → s.CC = [] →
    s.G = [] → s.T = [] → s.H = [] → s.RF = [] → s.CT = [] → s.X.length + k ≤ Nb →
    (enc W).length = Lm → hv_Tsc Nb W = Ts →
    ExecLe rv_dL s.st (.norm {s with K := [], X := List.replicate k false ++ s.X,
                                     M := enc (rv_dgF k s.X W)}.st)
      (k * (2 * Lm + 19 * Nb + Ts + 31) + 2)
  | 0, s, W, _, hM, hK, _, _, _, _, _, _, _, _, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast ?_ (by omega)
    congr 1; cases s; simp_all [rv_dgF]
  | k + 1, s, W, hsep, hM, hK, hP, hCC, hG, hT, hH, hRF, hCT, hX, hL, hTs => by
    have hb := rv_ex_dB Nb {s with K := List.replicate k true} W hsep hM hP hCC hG hT hH hRF hCT
      (by simp; omega)
    simp only at hb
    have ih := rv_ex_dL Nb Lm Ts k
      {s with K := List.replicate k true, X := false :: s.X, M := enc (rv_rw s.X W s.X)}
      (rv_rw s.X W s.X) (rv_rw_sep _ _ _ hsep) rfl rfl hP hCC hG hT hH hRF hCT (by simp; omega)
      (by rw [rv_length_enc_rw, hL]) (by rw [rv_Tsc_rw, hTs])
    simp only at ih
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
      (by simp [hK, List.replicate_succ]) (by simpa using hb)) ih).cast ?_ ?_
    · congr 1; cases s; simp_all [rv_dgF, List.replicate_succ']
    · have e : (k + 1) * (2 * Lm + 19 * Nb + Ts + 31) =
          k * (2 * Lm + 19 * Nb + Ts + 31) + (2 * Lm + 19 * Nb + Ts + 31) := Nat.succ_mul _ _
      have e2 : s.M.length = Lm := by rw [hM, hL]
      simp only [e2, hTs]
      omega

theorem rv_ex_diag (n Lm Ts : ℕ) (s : hv_HS) (W : List (List SatSym)) (hsep : ∀ r ∈ W, sep ∉ r)
    (hM : s.M = enc W) (hN : s.N = List.replicate n true) (hK : s.K = []) (hP : s.P = [])
    (hCC : s.CC = []) (hG : s.G = []) (hT : s.T = []) (hH : s.H = []) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X = []) (hL : (enc W).length = Lm) (hTs : hv_Tsc (n + 1) W = Ts) :
    ExecLe rv_diag s.st (.norm {s with M := enc (rv_dgF n [true] W)}.st)
      (n * (2 * Lm + 19 * (n + 1) + Ts + 31) + 9 * n + 20) := by
  have h1 := ExecLe.push 6 true s.st
  simp only [hv_u6, hv_st6, hX] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with X := [true]}.st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := rv_ex_dL (n + 1) Lm Ts n {s with X := [true], K := s.N ++ s.K} W hsep hM
    (by simp [hN, hK]) hP
    hCC hG hT hH hRF hCT (by simp; omega) hL hTs
  simp only at h3
  have h4 := hv_ex_drain 6 {s with X := List.replicate n false ++ [true], K := [],
                                   M := enc (rv_dgF n [true] W)}.st
  simp only [hv_u6, hv_st6] at h4
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · have e2 : s.M.length = Lm := by rw [hM, hL]
    simp [hN, hK]; omega

/-! ## One step -/

/-- The checks of a step `X → Y` (previous block `S`) on the rows `W`. -/
def rv_okS (W : List (List SatSym)) (X S Y : Str) : Bool :=
  hv_permOk X S && (rv_hit Y W X || rv_hit X (rv_rw Y W X) Y)

/-- The rows after a step `X → Y`. -/
def rv_stW (W : List (List SatSym)) (X Y : Str) : List (List SatSym) :=
  rv_rw X (rv_rw Y W X) Y

def rv_chk : Cmd :=
  .seq hv_permC (.seq (drain 9) (.seq (copyVia 6 9 10) (.seq (rv_rwP 6 7) (.seq (rv_rwP 7 6)
    (.seq (.pop 14 (.halt false) (.halt false) .skip) (.seq (drain 6) (hv_mvo 7 6)))))))

def rv_body : Cmd := .seq hv_takeN rv_chk

/-- The invariant of the main loop (apart from `R`, `M`, `I`, `X`, `Z`, `S`). -/
structure rv_Inv (n : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hK : s.K = []
  hT : s.T = []
  hY : s.Y = []
  hXC : s.XC = []
  hF : s.F = []
  hQ : s.Q = []
  hP : s.P = []
  hCC : s.CC = []
  hG : s.G = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hX : s.X.length = n
  hS : s.S.length ≤ n

/-- Cost of the loop body. -/
def rv_Tb (n Lm Ts : ℕ) : ℕ := 80 * n + 4 * Lm + 2 * Ts + 100

theorem rv_ex_chk (n Lm Ts : ℕ) (s : hv_HS) (hi : rv_Inv n s) (W : List (List SatSym))
    (hsep : ∀ r ∈ W, sep ∉ r) (hM : s.M = enc W) (hL : (enc W).length = Lm)
    (hTs : hv_Tsc n W = Ts) (Y : Str) (hYl : Y.length = n) :
    ExecLe rv_chk {s with Y := Y}.st
      (if rv_okS W s.X s.S Y then
        .norm {s with X := Y, S := s.X, M := enc (rv_stW W s.X Y)}.st
      else .halt false) (70 * n + 4 * Lm + 2 * Ts + 90) := by
  have h1 := hv_ex_permC {s with Y := Y} hi.hXC hi.hF hi.hT (by simp [hi.hX]; exact hi.hS)
  simp only at h1
  by_cases hp : hv_permOk s.X s.S = true
  · rw [if_pos hp] at h1
    have h2 := hv_ex_drain 9 {s with Y := Y, S := hv_orV s.X s.S}.st
    simp only [hv_u9, hv_st9] at h2
    have h3 := hv_ex_copy (a := 6) (b := 9) (by decide) (by decide) (by decide)
      {s with Y := Y, S := []}.st (by simpa using hi.hT)
    simp only [hv_st6, hv_st9, hv_u9, List.append_nil] at h3
    have h4 := rv_ex_rwP 6 7 (by decide) (by decide) W n {s with Y := Y, S := s.X} false hsep hM
      hi.hP hi.hCC hi.hG hi.hT (by simp [hi.hH, CookLevin.fl]) hi.hRF hi.hCT
      (by simp [hi.hX, hYl]) rfl
    simp only [hv_st6, hv_st7, Bool.false_or] at h4
    have h5 := rv_ex_rwP 7 6 (by decide) (by decide) (rv_rw Y W s.X) n
      {s with Y := Y, S := s.X, M := enc (rv_rw Y W s.X), H := CookLevin.fl (rv_hit Y W s.X)}
      (rv_hit Y W s.X) (rv_rw_sep _ _ _ hsep) rfl hi.hP hi.hCC hi.hG hi.hT rfl hi.hRF hi.hCT
      (by simp [hi.hX, hYl]) rfl
    simp only [hv_st6, hv_st7] at h5
    have hMl : (enc (rv_rw Y W s.X)).length = Lm := by rw [rv_length_enc_rw, hL]
    have hTs' : hv_Tsc n (rv_rw Y W s.X) = Ts := by rw [rv_Tsc_rw, hTs]
    have hML : s.M.length = Lm := by rw [hM, hL]
    set s5 : hv_HS := {s with Y := Y, S := s.X, M := enc (rv_stW W s.X Y)}
    have h8 := hv_ex_drain 6 s5.st
    simp only [hv_u6, hv_st6] at h8
    have h9 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
      {s5 with X := []}.st (by simpa [s5] using hi.hT)
    simp only [hv_u6, hv_st6, hv_u7, hv_st7, List.append_nil] at h9
    have hc : (CookLevin.fl (rv_hit Y W s.X)).length ≤ 1 := by
      cases rv_hit Y W s.X <;> simp [CookLevin.fl]
    have hlo : (hv_orV s.X s.S).length = n := by rw [hv_length_orV, hi.hX]
    by_cases he : (rv_hit Y W s.X || rv_hit s.X (rv_rw Y W s.X) Y) = true
    · rw [if_pos (by simp [rv_okS, hp, he])]
      have h6 : ExecLe (.pop 14 (.halt false) (.halt false) .skip)
          {s with Y := Y, S := s.X, M := enc (rv_rw s.X (rv_rw Y W s.X) Y),
                  H := CookLevin.fl (rv_hit Y W s.X || rv_hit s.X (rv_rw Y W s.X) Y)}.st
          (.norm s5.st) 2 := by
        refine ExecLe.pop_cons (b := true) (s := []) (by simp [he, CookLevin.fl]) ?_
        refine (ExecLe.skip _).cast ?_ le_rfl
        have := hi.hH
        congr 1; cases s; simp_all [s5, rv_stW]
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
        (h6.seq_norm (h8.seq_norm h9))))))).cast ?_ ?_
      · have := hi.hT
        have := hi.hY
        congr 1; cases s; simp_all [s5]
      · simp [s5, hi.hX, hlo, hYl]; omega
    · rw [if_neg (by simp [rv_okS, hp, he])]
      have h6 : ExecLe (.pop 14 (.halt false) (.halt false) .skip)
          {s with Y := Y, S := s.X, M := enc (rv_rw s.X (rv_rw Y W s.X) Y),
                  H := CookLevin.fl (rv_hit Y W s.X || rv_hit s.X (rv_rw Y W s.X) Y)}.st
          (.halt false) 2 :=
        ExecLe.pop_nil (by simp [Bool.eq_false_iff.mpr he, CookLevin.fl]) (ExecLe.halt false _)
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
        (ExecLe.seq_halt h6)))))).cast rfl ?_
      simp [hi.hX, hlo, hYl]; omega
  · rw [if_neg hp] at h1
    rw [if_neg (by simp [rv_okS, hp])]
    exact (ExecLe.seq_halt h1).cast rfl (by simp [hi.hX]; omega)

theorem rv_ex_body (n Lm Ts : ℕ) (s : hv_HS) (hi : rv_Inv n s) (W : List (List SatSym))
    (hsep : ∀ r ∈ W, sep ∉ r) (hM : s.M = enc W) (hL : (enc W).length = Lm)
    (hTs : hv_Tsc n W = Ts) :
    ExecLe rv_body s.st
      (if rv_okS W s.X s.S (hv_tk n s.R) then
        .norm {s with R := s.R.drop n, X := hv_tk n s.R, S := s.X,
                      M := enc (rv_stW W s.X (hv_tk n s.R))}.st
      else .halt false) (rv_Tb n Lm Ts) := by
  have h1 := hv_ex_takeN n s hi.hN hi.hK hi.hT hi.hY
  have hi' : rv_Inv n {s with R := s.R.drop n} := by
    obtain ⟨⟩ := hi; constructor <;> assumption
  have h2 := rv_ex_chk n Lm Ts {s with R := s.R.drop n} hi' W hsep hM hL hTs (hv_tk n s.R)
    (hv_length_tk _ _)
  simp only at h2
  by_cases hc : rv_okS W s.X s.S (hv_tk n s.R) = true
  · rw [if_pos hc] at h2 ⊢
    exact (h1.seq_norm h2).cast rfl (by unfold rv_Tb; omega)
  · rw [if_neg hc] at h2 ⊢
    exact (h1.seq_norm h2).cast rfl (by unfold rv_Tb; omega)

/-! ## The end of the walk -/

def rv_fin : Cmd := .seq (hv_scanP 4 4) (.pop 14 (.halt true) (.halt false) (.halt false))

def rv_finB : Cmd := .seq (drain 0) (.seq (hv_mvo 8 0) (.seq rv_body (.seq hv_permC rv_fin)))

theorem rv_ex_fin (n : ℕ) (s : hv_HS) (hi : rv_Inv n s) (W : List (List SatSym))
    (hsep : ∀ r ∈ W, sep ∉ r) (hM : s.M = enc W) :
    ExecLe rv_fin s.st
      (.halt (!hv_goS (List.replicate n true) W (List.replicate n true)))
      (5 * s.M.length + 26 * n + hv_Tsc n W + 26) := by
  obtain ⟨hN, hK, hT, hY, hXC, hF, hQ, hP, hCC, hG, hH, hRF, hCT, hX, hS⟩ := hi
  rcases s with ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩
  simp only at *
  subst hN hK hT hY hXC hF hQ hP hCC hG hH hRF hCT hM
  have h1 := hv_ex_copy (a := 4) (b := 15) (by decide) (by decide) (by decide)
    (⟨R, enc W, [], [], List.replicate n true, I, X, [], Z, S, [], [], [], [], [], [], [], [], []⟩
      : hv_HS).st rfl
  simp only [hv_st4, hv_st15, hv_u15, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 4) (b := 16) (by decide) (by decide) (by decide)
    (⟨R, enc W, [], [], List.replicate n true, I, X, [], Z, S, [], [], [], [], [],
      List.replicate n true, [], [], []⟩ : hv_HS).st rfl
  simp only [hv_st4, hv_st16, hv_u16, List.append_nil] at h2
  have h3 := hv_ex_scanCore W n (⟨R, enc W, [], [], List.replicate n true, I, X, [], Z, S, [], [],
    [], [], [], List.replicate n true, List.replicate n true, [], []⟩ : hv_HS) false hsep rfl rfl
    rfl rfl rfl rfl (by simp)
  simp only [Bool.false_or, List.length_replicate] at h3
  cases hg : hv_goS (List.replicate n true) W (List.replicate n true)
  · rw [hg] at h3
    refine ((h1.seq_norm (h2.seq_norm h3)).seq_norm (ExecLe.pop_nil (k := 14)
      (by simp [CookLevin.fl]) (ExecLe.halt true _))).cast rfl ?_
    simp; omega
  · rw [hg] at h3
    refine ((h1.seq_norm (h2.seq_norm h3)).seq_norm (ExecLe.pop_cons (k := 14) (b := true)
      (s := []) (by simp [CookLevin.fl]) (ExecLe.halt false _))).cast rfl ?_
    simp; omega

/-- What the last iteration computes. -/
def rv_finF (n : ℕ) (W : List (List SatSym)) (Z X S : Str) : Bool :=
  rv_okS W X S (hv_tk n Z) && hv_permOk (hv_tk n Z) X &&
    !hv_goS (List.replicate n true) (rv_stW W X (hv_tk n Z)) (List.replicate n true)

theorem rv_ex_finB (n Lm Ts Lr : ℕ) (s : hv_HS) (hi : rv_Inv n s) (W : List (List SatSym))
    (hsep : ∀ r ∈ W, sep ∉ r) (hM : s.M = enc W) (hL : (enc W).length = Lm)
    (hTs : hv_Tsc n W = Ts) (hR : s.R.length ≤ Lr) (hZ : s.Z.length = n) :
    ExecLe rv_finB s.st (.halt (rv_finF n W s.Z s.X s.S))
      (2 * Lr + rv_Tb n Lm Ts + 5 * Lm + 46 * n + Ts + 50) := by
  have h1 := hv_ex_drain 0 s.st
  simp only [hv_u0, hv_st0] at h1
  have h2 := hv_ex_mvo (a := 8) (b := 0) (by decide) (by decide) (by decide)
    {s with R := []}.st (by simpa using hi.hT)
  simp only [hv_u0, hv_st0, hv_u8, hv_st8, List.append_nil] at h2
  have hi' : rv_Inv n {s with R := s.Z, Z := []} := by
    obtain ⟨⟩ := hi; constructor <;> assumption
  have h3 := rv_ex_body n Lm Ts _ hi' W hsep hM hL hTs
  simp only at h3
  unfold rv_finF
  by_cases hc : rv_okS W s.X s.S (hv_tk n s.Z) = true
  · rw [if_pos hc] at h3
    set W2 := rv_stW W s.X (hv_tk n s.Z)
    set s3 : hv_HS := {s with R := s.Z.drop n, Z := [], X := hv_tk n s.Z, S := s.X, M := enc W2}
    have h4 := hv_ex_permC s3 hi.hXC hi.hF hi.hT (by simp [s3, hi.hX, hv_length_tk])
    simp only [s3] at h4
    have hW2 : ∀ r ∈ W2, sep ∉ r := rv_rw_sep _ _ _ (rv_rw_sep _ _ _ hsep)
    have hL2 : (enc W2).length = Lm := by simp only [W2, rv_stW, rv_length_enc_rw, hL]
    have hT2 : hv_Tsc n W2 = Ts := by simp only [W2, rv_stW, rv_Tsc_rw, hTs]
    by_cases hp : hv_permOk (hv_tk n s.Z) s.X = true
    · rw [if_pos hp] at h4
      have hi5 : rv_Inv n {s3 with S := hv_orV (hv_tk n s.Z) s.X} := by
        obtain ⟨⟩ := hi
        constructor <;> simp_all [s3, hv_length_tk, hv_length_orV]
      have h5 := rv_ex_fin n _ hi5 W2 hW2 rfl
      simp only [s3] at h5
      rw [hL2, hT2] at h5
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast
        (by simp [hc, hp]) ?_
      simp [hZ, hv_length_tk, hi.hX]; omega
    · rw [if_neg hp] at h4
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).cast
        (by simp [hc, Bool.eq_false_iff.mpr hp]) ?_
      simp [hZ, hv_length_tk, hi.hX]; omega
  · rw [if_neg hc] at h3
    refine (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast
      (by simp [Bool.eq_false_iff.mpr hc]) ?_
    simp [hZ]; omega

/-! ## The main loop -/

def rv_stepC : Cmd := .pop 0 rv_finB rv_finB rv_body

def rv_mainL : Cmd := .loop (.pop 5 (.halt false) rv_stepC rv_stepC)

/-- What the main loop computes (`k`: the remaining budget). -/
def rv_mainF (n : ℕ) (Z : Str) : ℕ → Str → Str → Str → List (List SatSym) → Bool
  | 0, _, _, _, _ => false
  | k + 1, R, X, S, W =>
    if R.headD false then
      rv_okS W X S (hv_tk n R.tail) &&
        rv_mainF n Z k (R.tail.drop n) (hv_tk n R.tail) X (rv_stW W X (hv_tk n R.tail))
    else rv_finF n W Z X S

theorem rv_ex_mainL (n Lm Ts Lr : ℕ) : ∀ (k : ℕ) (s : hv_HS) (W : List (List SatSym)),
    rv_Inv n s → (∀ r ∈ W, sep ∉ r) → s.M = enc W → (enc W).length = Lm → hv_Tsc n W = Ts →
    s.I = List.replicate k true → s.R.length ≤ Lr → s.Z.length = n →
    ExecLe rv_mainL s.st (.halt (rv_mainF n s.Z k s.R s.X s.S W))
      (k * (rv_Tb n Lm Ts + 3) + 2 * Lr + rv_Tb n Lm Ts + 5 * Lm + 46 * n + Ts + 53)
  | 0, s, W, _, _, _, _, _, hI, _, _ => by
    exact (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) (ExecLe.halt false _))).cast
      rfl (by omega)
  | k + 1, s, W, hi, hsep, hM, hL, hTs, hI, hR, hZ => by
    have e : (k + 1) * (rv_Tb n Lm Ts + 3) = k * (rv_Tb n Lm Ts + 3) + (rv_Tb n Lm Ts + 3) :=
      Nat.succ_mul _ _
    have hi' : rv_Inv n {s with I := List.replicate k true} := by
      obtain ⟨⟩ := hi; constructor <;> assumption
    have hI' : s.st 5 = true :: List.replicate k true := by simp [hI, List.replicate_succ]
    rcases hRc : s.R with _ | ⟨b, R'⟩
    · have hf := rv_ex_finB n Lm Ts Lr _ hi' W hsep hM hL hTs (by simp [hRc]) hZ
      simp only at hf
      refine (ExecLe.loop_halt (ExecLe.pop_cons hI' (by
        simp only [hv_u5, ↓reduceIte]
        exact ExecLe.pop_nil (by simp [hRc]) hf))).cast ?_ ?_
      · simp [rv_mainF, hRc]
      · omega
    · cases b
      · have hf := rv_ex_finB n Lm Ts Lr {s with I := List.replicate k true, R := R'}
          (by obtain ⟨⟩ := hi; constructor <;> assumption) W hsep hM hL hTs
          (by simp [hRc] at hR ⊢; omega) hZ
        simp only at hf
        refine (ExecLe.loop_halt (ExecLe.pop_cons hI' (by
          simp only [hv_u5, ↓reduceIte]
          exact ExecLe.pop_cons (b := false) (s := R') (by simp [hRc])
            (by simpa using hf)))).cast ?_ ?_
        · simp [rv_mainF, hRc]
        · omega
      · have hi2 : rv_Inv n {s with I := List.replicate k true, R := R'} := by
          obtain ⟨⟩ := hi; constructor <;> assumption
        have hb := rv_ex_body n Lm Ts _ hi2 W hsep hM hL hTs
        simp only at hb
        have hbody : ExecLe (.pop 5 (.halt false) rv_stepC rv_stepC) s.st
            (if rv_okS W s.X s.S (hv_tk n R') then
              .norm {s with I := List.replicate k true, R := R'.drop n, X := hv_tk n R',
                            S := s.X, M := enc (rv_stW W s.X (hv_tk n R'))}.st
            else .halt false) (rv_Tb n Lm Ts + 2) := by
          refine ExecLe.pop_cons hI' ?_
          simp only [hv_u5, ↓reduceIte]
          exact ExecLe.pop_cons (b := true) (s := R') (by simp [hRc]) (by simpa using hb)
        by_cases hc : rv_okS W s.X s.S (hv_tk n R') = true
        · rw [if_pos hc] at hbody
          set W2 := rv_stW W s.X (hv_tk n R')
          have hi3 : rv_Inv n {s with I := List.replicate k true, R := R'.drop n,
                                      X := hv_tk n R', S := s.X, M := enc W2} := by
            obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk]
          have ih := rv_ex_mainL n Lm Ts Lr k _ W2 hi3
            (rv_rw_sep _ _ _ (rv_rw_sep _ _ _ hsep)) rfl
            (by simp only [W2, rv_stW, rv_length_enc_rw, hL])
            (by simp only [W2, rv_stW, rv_Tsc_rw, hTs]) rfl
            (by simp [hRc] at hR ⊢; omega) hZ
          simp only at ih
          refine (ExecLe.loop_norm hbody ih).cast ?_ ?_
          · simp [rv_mainF, hRc, hc, W2]
          · omega
        · rw [if_neg hc] at hbody
          refine (ExecLe.loop_halt hbody).cast ?_ ?_
          · simp [rv_mainF, hRc, Bool.eq_false_iff.mpr hc]
          · omega

end Pnp.Karp.RPP
