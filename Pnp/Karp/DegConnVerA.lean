import Pnp.Karp.DegConn
import Pnp.Karp.DegTreeNP
import Pnp.Karp.MinEqDiNP

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP: the check of one chosen entry

The verifier keeps the matrix of the chosen entries `B` on stack `1` (as the code `enc B`), the
unary `d` on stack `5` (`I`) and the "slot seen" vector `SS` on stack `8` (`Z`).  For a chosen
entry `(u, v)` (`u`, `v` in unary on the stacks `17`, `18`) `dcv_eChk` reads two slot blocks
`A`, `D` of `n d` bits (slot `x d + c`, `c < d`, belongs to the vertex `x`), checks that both are
one-hot and new (`dcv_permC8` of `Pnp/Karp/DegTreeVer.lean`), that the compression of `A` has
bit `u` and that of `D` bit `v` (`lpv_cb`), and that `B` has no `pos` entry `(v, u)`
(`dcv_lk`: a row-major scan, `hv_scanP 7 6`).

* `dcv_eF`: what the check computes (the rest of the certificate and the new `SS`);
* `dcv_ex_eChk`: the program halts with `false` or terminates as `dcv_eF` says.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-! ## One slot block -/

/-- Read a slot block of `n d` bits (`d = |I|`), check it against `Z` (and add it), leave its
compression in `X`. -/
def dcv_half : Cmd := .seq (copyVia 5 2 10) (.seq dcv_cmp (.seq dcv_permC8 (.seq (drain 6)
  (.seq (drain 2) (hv_mvo 7 6)))))

/-- The invariant of the check of one entry (apart from `R`, `Q`, `Z`, `CC`, `G`). -/
structure dcv_HI (B : List (List SatSym)) (n d : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hM : s.M = enc B
  hI : s.I = List.replicate d true
  hP : s.P = []
  hK : s.K = []
  hT : s.T = []
  hX : s.X = []
  hY : s.Y = []
  hXC : s.XC = []
  hF : s.F = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hS : s.S = []
  hZ : s.Z.length ≤ n * d

def dcv_Th (n d : ℕ) : ℕ := 30 * (n * d) + 10 * d + 30 * n + 40

theorem dcv_ex_half (B : List (List SatSym)) (n d : ℕ) (s : hv_HS) (hi : dcv_HI B n d s) :
    ExecLe dcv_half s.st
      (if hv_permOk (hv_tk (n * d) s.R) s.Z then
        .norm {s with R := s.R.drop (n * d), X := dcv_comp n d s.R, Z := hv_orV (hv_tk (n * d) s.R) s.Z}.st
      else .halt false) (dcv_Th n d) := by
  have h1 := hv_ex_copy (a := 5) (b := 2) (by decide) (by decide) (by decide) s.st
    (by simpa using hi.hT)
  simp only [hv_st5, hv_st2, hv_u2] at h1
  have h1' : ExecLe (copyVia 5 2 10) s.st (.norm {s with P := List.replicate d true}.st)
      (5 * d + 4) :=
    h1.cast (by rw [hi.hI, hi.hP, List.append_nil]) (by rw [hi.hI, List.length_replicate])
  clear h1
  have h2 := dcv_ex_cmp n {s with P := List.replicate d true} hi.hN hi.hK hi.hF hi.hT hi.hH
    hi.hRF hi.hCT hi.hX hi.hY
  simp only [List.length_replicate] at h2
  set s2 : hv_HS := {s with P := List.replicate d true, R := s.R.drop (n * d), X := hv_tk (n * d) s.R, Y := dcv_comp n d s.R}
  have h3 := dcv_ex_permC8 s2 hi.hXC hi.hF hi.hT (by simp [s2, hv_length_tk]; exact hi.hZ)
  have e2 : s2.X = hv_tk (n * d) s.R ∧ s2.Z = s.Z := ⟨rfl, rfl⟩
  rw [e2.1, e2.2] at h3
  have hc : 5 * d + 4 + (14 * (n * d) + 18 * n + 12) + (12 * (n * d) + 10) +
      (2 * (n * d) + 2) + (2 * d + 2) + (4 * n + 4) ≤ dcv_Th n d := by
    unfold dcv_Th; omega
  by_cases hp : hv_permOk (hv_tk (n * d) s.R) s.Z = true
  · rw [if_pos hp] at h3
    rw [if_pos hp]
    have h4 := hv_ex_drain 6 {s2 with Z := hv_orV (hv_tk (n * d) s.R) s.Z}.st
    simp only [hv_u6, hv_st6] at h4
    have h5 := hv_ex_drain 2 {s2 with Z := hv_orV (hv_tk (n * d) s.R) s.Z, X := []}.st
    simp only [hv_u2, hv_st2] at h5
    have h6 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
      {s2 with Z := hv_orV (hv_tk (n * d) s.R) s.Z, X := [], P := []}.st (by simpa using hi.hT)
    simp only [hv_u6, hv_st6, hv_u7, hv_st7, List.append_nil] at h6
    refine (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
    · have := hi.hY; have := hi.hP
      congr 1; cases s; simp_all [s2]
    · simp only [s2, hv_length_tk, dcv_length_comp, List.length_replicate]; omega
  · rw [if_neg hp] at h3
    rw [if_neg hp]
    exact (h1'.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl (by rw [hv_length_tk]; omega)

/-! ## The lookup of the reversed entry -/

/-- Halt `false` if some row of `Y` has a `pos` entry at a column of `X`; clear `X`, `Y`. -/
def dcv_lk : Cmd := .seq (hv_scanP 7 6) (.seq (.pop 14 .skip .skip (.halt false))
  (.seq (drain 6) (drain 7)))

theorem dcv_ex_lk (B : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (hsep : ∀ r ∈ B, sep ∉ r)
    (hM : s.M = enc B) (hQ : s.Q = []) (hCC : s.CC = []) (hG : s.G = []) (hT : s.T = [])
    (hH : s.H = []) (hRF : s.RF = []) (hCT : s.CT = []) (hX : s.X.length ≤ Nb)
    (hY : s.Y.length ≤ Nb) :
    ExecLe dcv_lk s.st
      (if hv_goS s.X B s.Y then .halt false else .norm {s with X := [], Y := []}.st)
      (5 * s.M.length + 30 * Nb + hv_Tsc Nb B + 32) := by
  have hXY := hX; have hYX := hY
  have h1 := hv_ex_scan76 B Nb s false hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl]) hRF
    hCT hX hY
  simp only [Bool.false_or] at h1
  cases hg : hv_goS s.X B s.Y
  · simp only [hg] at h1
    have es : ({s with H := CookLevin.fl false} : hv_HS) = s := by
      cases s; simp_all [CookLevin.fl]
    rw [es] at h1
    have h2 := hv_ex_drain 6 s.st
    simp only [hv_u6, hv_st6] at h2
    have h3 := hv_ex_drain 7 {s with X := []}.st
    simp only [hv_u7, hv_st7] at h3
    refine (h1.seq_norm ((ExecLe.pop_nil (by simp [hH]) (ExecLe.skip _)).seq_norm
      (h2.seq_norm h3))).cast (by simp) ?_
    omega
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.seq_halt (ExecLe.pop_cons (b := true) (s := [])
      (by simp [CookLevin.fl]) (ExecLe.halt false _)))).cast (by simp) ?_
    omega

/-! ## The check of one entry -/

def dcv_eChk : Cmd :=
  .seq dcv_half (.seq (hv_mvo 17 2) (.seq lpv_cb (.seq (hv_mvo 6 3) (.seq dcv_half
    (.seq (hv_mvo 18 2) (.seq lpv_cb (.seq (hv_mvo 6 7) (.seq (hv_mvo 3 6) dcv_lk))))))))

/-- What the check of the entry `(u, v)` computes: the rest of the certificate and the new
slot seen vector. -/
def dcv_eF (B : List (List SatSym)) (n d u v : ℕ) (R SS : Str) : Option (Str × Str) :=
  if (hv_permOk (hv_tk (n * d) R) SS && (dcv_comp n d R).getD u false &&
      hv_permOk (hv_tk (n * d) (R.drop (n * d))) (hv_orV (hv_tk (n * d) R) SS) &&
      (dcv_comp n d (R.drop (n * d))).getD v false &&
      !hv_goS (dcv_comp n d R) B (dcv_comp n d (R.drop (n * d)))) = true then
    some ((R.drop (n * d)).drop (n * d),
      hv_orV (hv_tk (n * d) (R.drop (n * d))) (hv_orV (hv_tk (n * d) R) SS))
  else none

/-- The result of the check as a result of the program. -/
def dcv_eRes (s : hv_HS) : Option (Str × Str) → Res
  | some (R, SS) => .norm {s with R := R, Z := SS, CC := [], G := []}.st
  | none => .halt false

def dcv_Te (n d Lm Ts u v : ℕ) : ℕ := 2 * dcv_Th n d + 5 * Lm + 60 * n + Ts + 12 * u + 12 * v + 80

theorem dcv_ex_eChk (B : List (List SatSym)) (n d u v : ℕ) (hsep : ∀ r ∈ B, sep ∉ r)
    (s : hv_HS) (hi : dcv_HI B n d s) (hQ : s.Q = []) (hu : s.CC = List.replicate u true)
    (hv : s.G = List.replicate v true) :
    ExecLe dcv_eChk s.st (dcv_eRes s (dcv_eF B n d u v s.R s.Z))
      (dcv_Te n d s.M.length (hv_Tsc n B) u v) := by
  obtain ⟨hN, hM, hI, hP, hK, hT, hX, hY, hXC, hF, hH, hRF, hCT, hS, hZ⟩ := hi
  cases s with
  | mk R0 M0 P0 Q0 N0 I0 X0 Y0 Z0 S0 T0 K0 XC0 F0 H0 RF0 CT0 CC0 G0 => ?_
  simp only at hN hM hI hP hK hT hX hY hXC hF hH hRF hCT hS hZ hQ hu hv ⊢
  subst hN hM hI hP hK hT hX hY hXC hF hH hRF hCT hS hQ hu hv
  set N := n * d
  set A := hv_tk N R0
  set R1 := R0.drop N
  set D := hv_tk N R1
  set CA := dcv_comp n d R0
  set CD := dcv_comp n d R1
  set Nn := List.replicate n true
  set Id := List.replicate d true
  set Uu := List.replicate u true
  set Vv := List.replicate v true
  set ZA := hv_orV A Z0
  set ZD := hv_orV D ZA
  set R2 := R1.drop N
  have hCA : CA.length = n := dcv_length_comp _ _ _
  have hCD : CD.length = n := dcv_length_comp _ _ _
  have hAl : A.length = N := hv_length_tk _ _
  have hZA : ZA.length = N := by simp [ZA, hv_length_orV, hAl]
  set s0 : hv_HS := ⟨R0, enc B, [], [], Nn, Id, [], [], Z0, [], [], [], [], [], [], [], [], Uu, Vv⟩
  set s1 : hv_HS := ⟨R1, enc B, [], [], Nn, Id, CA, [], ZA, [], [], [], [], [], [], [], [], Uu, Vv⟩
  set s2 : hv_HS := ⟨R1, enc B, Uu, [], Nn, Id, CA, [], ZA, [], [], [], [], [], [], [], [], [], Vv⟩
  set s3 : hv_HS := ⟨R1, enc B, [], [], Nn, Id, CA, [], ZA, [], [], [], [], [], [], [], [], [], Vv⟩
  set s4 : hv_HS := ⟨R1, enc B, [], CA, Nn, Id, [], [], ZA, [], [], [], [], [], [], [], [], [], Vv⟩
  set s5 : hv_HS := ⟨R2, enc B, [], CA, Nn, Id, CD, [], ZD, [], [], [], [], [], [], [], [], [], Vv⟩
  set s6 : hv_HS := ⟨R2, enc B, Vv, CA, Nn, Id, CD, [], ZD, [], [], [], [], [], [], [], [], [], []⟩
  set s7 : hv_HS := ⟨R2, enc B, [], CA, Nn, Id, CD, [], ZD, [], [], [], [], [], [], [], [], [], []⟩
  set s8 : hv_HS := ⟨R2, enc B, [], CA, Nn, Id, [], CD, ZD, [], [], [], [], [], [], [], [], [], []⟩
  set s9 : hv_HS := ⟨R2, enc B, [], [], Nn, Id, CA, CD, ZD, [], [], [], [], [], [], [], [], [], []⟩
  set s10 : hv_HS := ⟨R2, enc B, [], [], Nn, Id, [], [], ZD, [], [], [], [], [], [], [], [], [], []⟩
  -- 1. the slot of `u`
  have h1 := dcv_ex_half B n d s0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, hZ⟩
  have e1 : ({s0 with R := s0.R.drop (n * d), X := dcv_comp n d s0.R, Z := hv_orV (hv_tk (n * d) s0.R) s0.Z} : hv_HS) = s1 := rfl
  rw [e1] at h1
  have h2 := hv_ex_mvo (a := 17) (b := 2) (by decide) (by decide) (by decide) s1.st rfl
  simp only [hv_u17, hv_st17, hv_u2, hv_st2] at h2
  have h2' : ExecLe (hv_mvo 17 2) s1.st (.norm s2.st) (4 * u + 4) :=
    h2.cast (by simp [s1, s2]) (by simp [s1, Uu])
  have h3 := lpv_ex_cb u s2 rfl rfl rfl
  have e3 : s2.X = CA := rfl
  rw [e3, hCA] at h3
  have h4 := hv_ex_mvo (a := 6) (b := 3) (by decide) (by decide) (by decide) s3.st rfl
  simp only [hv_u6, hv_st6, hv_u3, hv_st3] at h4
  have h4' : ExecLe (hv_mvo 6 3) s3.st (.norm s4.st) (4 * n + 4) :=
    h4.cast (by simp [s3, s4]) (by simp [s3, hCA])
  -- 2. the slot of `v`
  have h5 := dcv_ex_half B n d s4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, by simp [s4, hZA, N]⟩
  have e5 : ({s4 with R := s4.R.drop (n * d), X := dcv_comp n d s4.R, Z := hv_orV (hv_tk (n * d) s4.R) s4.Z} : hv_HS) = s5 := rfl
  rw [e5] at h5
  have h6 := hv_ex_mvo (a := 18) (b := 2) (by decide) (by decide) (by decide) s5.st rfl
  simp only [hv_u18, hv_st18, hv_u2, hv_st2] at h6
  have h6' : ExecLe (hv_mvo 18 2) s5.st (.norm s6.st) (4 * v + 4) :=
    h6.cast (by simp [s5, s6]) (by simp [s5, Vv])
  have h7 := lpv_ex_cb v s6 rfl rfl rfl
  have e7 : s6.X = CD := rfl
  rw [e7, hCD] at h7
  have h8 := hv_ex_mvo (a := 6) (b := 7) (by decide) (by decide) (by decide) s7.st rfl
  simp only [hv_u6, hv_st6, hv_u7, hv_st7] at h8
  have h8' : ExecLe (hv_mvo 6 7) s7.st (.norm s8.st) (4 * n + 4) :=
    h8.cast (by simp [s7, s8]) (by simp [s7, hCD])
  have h9 := hv_ex_mvo (a := 3) (b := 6) (by decide) (by decide) (by decide) s8.st rfl
  simp only [hv_u6, hv_st6, hv_u3, hv_st3] at h9
  have h9' : ExecLe (hv_mvo 3 6) s8.st (.norm s9.st) (4 * n + 4) :=
    h9.cast (by simp [s8, s9]) (by simp [s8, hCA])
  -- 3. the lookup
  have h10 := dcv_ex_lk B n s9 hsep rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [s9, hCA]) (by simp [s9, hCD])
  have e10 : s9.X = CA ∧ s9.Y = CD ∧ s9.M = enc B ∧ ({s9 with X := [], Y := []} : hv_HS) = s10 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [e10.1, e10.2.1, e10.2.2.1, e10.2.2.2] at h10
  have hTe : dcv_Th n d + (4 * u + 4) + (7 * n + 3 * u + 10) + (4 * n + 4) + dcv_Th n d +
      (4 * v + 4) + (7 * n + 3 * v + 10) + (4 * n + 4) + (4 * n + 4) +
      (5 * (enc B).length + 30 * n + hv_Tsc n B + 32) ≤
      dcv_Te n d (enc B).length (hv_Tsc n B) u v := by
    unfold dcv_Te; omega
  have hEF : dcv_eF B n d u v R0 Z0 = if (hv_permOk A Z0 && CA.getD u false &&
      hv_permOk D ZA && CD.getD v false && !hv_goS CA B CD) = true then some (R2, ZD)
      else none := rfl
  show ExecLe dcv_eChk s0.st (dcv_eRes s0 (dcv_eF B n d u v R0 Z0)) _
  rw [hEF]
  unfold dcv_eChk
  by_cases hp1 : hv_permOk A Z0 = true
  swap
  · rw [if_neg hp1] at h1
    rw [if_neg (by rw [Bool.eq_false_iff.mpr hp1]; simp)]
    exact (ExecLe.seq_halt h1).mono (by unfold dcv_Te; omega)
  rw [if_pos hp1] at h1
  by_cases hb1 : CA.getD u false = true
  swap
  · rw [if_neg hb1] at h3
    rw [if_neg (by rw [Bool.eq_false_iff.mpr hb1]; simp)]
    exact (h1.seq_norm (h2'.seq_norm (ExecLe.seq_halt h3))).mono (by omega)
  rw [if_pos hb1] at h3
  by_cases hp2 : hv_permOk D ZA = true
  swap
  · rw [if_neg hp2] at h5
    rw [if_neg (by rw [Bool.eq_false_iff.mpr hp2]; simp)]
    exact (h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (ExecLe.seq_halt h5))))).mono
      (by omega)
  rw [if_pos hp2] at h5
  by_cases hb2 : CD.getD v false = true
  swap
  · rw [if_neg hb2] at h7
    rw [if_neg (by rw [Bool.eq_false_iff.mpr hb2]; simp)]
    exact (h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm (h6'.seq_norm
      (ExecLe.seq_halt h7))))))).mono (by omega)
  rw [if_pos hb2] at h7
  by_cases hg : hv_goS CA B CD = true
  · rw [if_pos hg] at h10
    rw [if_neg (by simp [hg])]
    exact (h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm (h6'.seq_norm
      (h7.seq_norm (h8'.seq_norm (h9'.seq_norm h10))))))))).mono (by omega)
  · rw [if_neg hg] at h10
    rw [if_pos (by rw [hp1, hb1, hp2, hb2, Bool.eq_false_iff.mpr hg]; rfl)]
    exact (h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm (h6'.seq_norm
      (h7.seq_norm (h8'.seq_norm (h9'.seq_norm h10))))))))).mono (by omega)

end Pnp.Karp.DegConn
