import Pnp.Karp.PCSProgB

/-!
# PRECEDENCE CONSTRAINED SCHEDULING, the reduction program (part C): the phases

With `n` rows (`N`), `J = |kr|` (`P`), `A = n + n²`:
* `pp_hdr`: print `zero ^ (A + 1) sep`, `zero zero zero sep`, `sep ^ n`; set `F := true ^ f`,
  `f = 2 A + 1 - J`, `X := dp_oh 1`, `I := N` (for the pair loop of part B);
* `pp_post1`: from `N` and `F` compute `A`, `d₁ = f - A`, `J = A + 1 - d₁`, `L = J (J - 1) / 2`,
  `d₂ = A + 1 - (n - J + L)`, `d₃ = n + 1 + L`;
* `pp_post2`: print the three dummy layers.
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

/-! ## Unary helpers -/

theorem pp_ex_copyU {a b : ℕ} (hab : a ≠ b) (ha : a ≠ 10) (hb : b ≠ 10) (σ : ℕ → Str) (x y : ℕ)
    (hx : σ a = List.replicate x true) (hy : σ b = List.replicate y true) (ht : σ 10 = []) :
    ExecLe (copyVia a b 10) σ (.norm (update σ b (List.replicate (x + y) true))) (5 * x + 4) :=
  (hv_ex_copy hab ha hb σ ht).cast (by rw [hx, hy, List.replicate_add]) (by rw [hx]; simp)

theorem pp_ex_pushU (b : ℕ) (σ : ℕ → Str) (x : ℕ) (hx : σ b = List.replicate x true) :
    ExecLe (.push b true) σ (.norm (update σ b (List.replicate (x + 1) true))) 1 :=
  (ExecLe.push b true σ).cast (by rw [hx, List.replicate_succ]) le_rfl

/-! ## `Y := n + n²` -/

def pp_sq : Cmd := .seq (copyVia 4 7 10) (.seq (copyVia 4 5 10) (pp_mulL 5 4 7))

theorem pp_ex_sq (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hY : s.Y = [])
    (hI : s.I = []) (hT : s.T = []) :
    ExecLe pp_sq s.st (.norm {s with Y := List.replicate (n + n * n) true}.st)
      (n * (5 * n + 5) + 10 * n + 10) := by
  have h1 := pp_ex_copyU (a := 4) (b := 7) (by decide) (by decide) (by decide) s.st n 0
    (by simpa using hN) (by simpa using hY) (by simpa using hT)
  rw [hv_u7] at h1
  have h2 := pp_ex_copyU (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s with Y := List.replicate (n + 0) true}.st n 0 (by simpa using hN) (by simpa using hI)
    (by simpa using hT)
  rw [hv_u5] at h2
  have h3 := pp_ex_mulL (a := 5) (b := 4) (c := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) n n (n + 0)
    {s with Y := List.replicate (n + 0) true, I := List.replicate (n + 0) true}.st
    (by simp) (by simpa using hN) (by simp) (by simpa using hT)
  rw [hv_u5, hv_u7] at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  congr 1; cases s; simp_all

/-! ## The header -/

def pp_hdr : Cmd :=
  .seq pp_sq (.seq (pp_cpE 7 [zero]) (.seq (dp_em [zero, sep, zero, zero, zero, sep])
    (.seq (pp_cpE 4 [sep]) (.seq (copyVia 7 13 10) (.seq (copyVia 7 13 10) (.seq (.push 13 true)
    (.seq (pp_subL 2 13) (.seq (drain 7) (.seq (copyVia 4 5 10)
    (.seq (.push 6 true) (.push 6 false)))))))))))

/-- The printed header. -/
def pp_hdrW (n : ℕ) : List SatSym :=
  (List.replicate (n + n * n) [zero]).flatten ++ [zero, sep, zero, zero, zero, sep] ++
    (List.replicate n [sep]).flatten

theorem pp_ex_hdr (n J : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hP : s.P = List.replicate J true) (hY : s.Y = []) (hI : s.I = []) (hT : s.T = [])
    (hZ : s.Z = []) (hF : s.F = []) (hX : s.X = []) (hR : s.R = rv E) :
    ExecLe pp_hdr s.st
      (.norm {s with R := rv (E ++ pp_hdrW n), P := [],
                     F := List.replicate (n + n * n + (n + n * n) + 1 - J) true,
                     I := List.replicate n true, X := dp_oh 1}.st)
      (n * (5 * n + 5) + 10 * n + 10 + ((n + n * n) * 9 + 6) + 13 + (n * 9 + 6) +
        (5 * (n + n * n) + 4) + (5 * (n + n * n) + 4) + 1 + (3 * J + 2) +
        (2 * (n + n * n) + 2) + (5 * n + 4) + 1 + 1) := by
  set A := n + n * n
  have h1 := pp_ex_sq n s hN hY hI hT
  set s1 : hv_HS := {s with Y := List.replicate A true}
  have h2 := pp_ex_cpE (a := 7) (by decide) (by decide) [zero] A s1 E (by simp [s1])
    (by simpa [s1] using hZ) (by simpa [s1] using hT) (by simpa [s1] using hR)
  set E2 := E ++ (List.replicate A [zero]).flatten
  set s2 : hv_HS := {s1 with R := rv E2}
  have h3 := dp_ex_em [zero, sep, zero, zero, zero, sep] E2 s2 rfl
  set E3 := E2 ++ [zero, sep, zero, zero, zero, sep]
  set s3 : hv_HS := {s2 with R := rv E3}
  have h4 := pp_ex_cpE (a := 4) (by decide) (by decide) [sep] n s3 E3 (by simpa [s3, s2, s1])
    (by simpa [s3, s2, s1] using hZ) (by simpa [s3, s2, s1] using hT) rfl
  set E4 := E3 ++ (List.replicate n [sep]).flatten
  set s4 : hv_HS := {s3 with R := rv E4}
  have h5 := pp_ex_copyU (a := 7) (b := 13) (by decide) (by decide) (by decide) s4.st A 0
    (by simp [s4, s3, s2, s1]) (by simpa [s4, s3, s2, s1] using hF)
    (by simpa [s4, s3, s2, s1] using hT)
  rw [hv_u13] at h5
  have h6 := pp_ex_copyU (a := 7) (b := 13) (by decide) (by decide) (by decide)
    {s4 with F := List.replicate (A + 0) true}.st A (A + 0)
    (by simp [s4, s3, s2, s1]) (by simp) (by simpa [s4, s3, s2, s1] using hT)
  rw [hv_u13] at h6
  have h7 := pp_ex_pushU 13 {s4 with F := List.replicate (A + (A + 0)) true}.st (A + (A + 0))
    (by simp)
  rw [hv_u13] at h7
  have h8 := pp_ex_subL (a := 2) (b := 13) (by decide) J (A + (A + 0) + 1)
    {s4 with F := List.replicate (A + (A + 0) + 1) true}.st (by simpa [s4, s3, s2, s1] using hP)
    (by simp)
  rw [hv_u2, hv_u13] at h8
  have h9 := hv_ex_drain 7
    {s4 with P := [], F := List.replicate (A + (A + 0) + 1 - J) true}.st
  rw [hv_u7] at h9
  have h10 := pp_ex_copyU (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s4 with P := [], F := List.replicate (A + (A + 0) + 1 - J) true, Y := []}.st n 0
    (by simpa [s4, s3, s2, s1] using hN) (by simpa [s4, s3, s2, s1] using hI)
    (by simpa [s4, s3, s2, s1] using hT)
  rw [hv_u5] at h10
  have h11 := ExecLe.push 6 true
    {s4 with P := [], F := List.replicate (A + (A + 0) + 1 - J) true, Y := [],
             I := List.replicate (n + 0) true}.st
  rw [hv_u6] at h11
  have h12 := ExecLe.push 6 false
    {s4 with P := [], F := List.replicate (A + (A + 0) + 1 - J) true, Y := [],
             I := List.replicate (n + 0) true, X := true :: s4.X}.st
  rw [hv_u6] at h12
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))).cast ?_ ?_
  · congr 1
    simp only [s4, s3, s2, s1, E4, E3, E2, A, pp_hdrW, List.append_assoc, Nat.add_zero]
    cases s; simp_all [dp_oh]
  · simp [s4, s3, s2, s1, A]
    omega

/-! ## The numbers of the dummy layers -/

def pp_post1 : Cmd :=
  .seq (drain 6) (.seq pp_sq (.seq (copyVia 7 8 10) (.seq (pp_subL 8 13)
    (.seq (copyVia 7 9 10) (.seq (.push 9 true) (.seq (copyVia 13 8 10) (.seq (pp_subL 8 9)
    (.seq (copyVia 9 11 10) (.seq (pp_triL 11 12 14)
    (.seq (copyVia 4 17 10) (.seq (copyVia 9 8 10) (.seq (pp_subL 8 17) (.seq (copyVia 14 17 10)
    (.seq (copyVia 7 15 10) (.seq (.push 15 true) (.seq (pp_subL 17 15)
    (.seq (copyVia 4 16 10) (.seq (.push 16 true) (copyVia 14 16 10)))))))))))))))))))

/-- The cost bound of `pp_post1` (`V` bounds all the unary numbers). -/
def pp_Tp1 (V : ℕ) : ℕ := 20 * (V * V) + 150 * V + 150

set_option maxHeartbeats 2000000 in
theorem pp_ex_post1 (n f V : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true)
    (hF : s.F = List.replicate f true) (hY : s.Y = []) (hI : s.I = []) (hT : s.T = [])
    (hZ : s.Z = []) (hS : s.S = []) (hK : s.K = []) (hXC : s.XC = []) (hH : s.H = [])
    (hCC : s.CC = []) (hRF : s.RF = []) (hCT : s.CT = [])
    (hfA : n + n * n ≤ f) (hV1 : f ≤ V) (hX : s.X.length ≤ V) :
    let A := n + n * n
    let d1 := f - A
    let J := A + 1 - d1
    let L := pp_ts 0 J
    ExecLe pp_post1 s.st
      (.norm {s with X := [], Y := List.replicate A true, F := List.replicate d1 true,
                     S := List.replicate J true, XC := List.replicate J true,
                     H := List.replicate L true,
                     RF := List.replicate (A + 1 - (L + (n - J))) true,
                     CT := List.replicate (L + (n + 1)) true}.st) (pp_Tp1 V) := by
  intro A d1 J L
  have h0 := hv_ex_drain 6 s.st
  rw [hv_u6, hv_st6] at h0
  set s0 : hv_HS := {s with X := []}
  have h1 := pp_ex_sq n s0 hN hY hI hT
  set s1 : hv_HS := {s0 with Y := List.replicate A true}
  have h2 := pp_ex_copyU (a := 7) (b := 8) (by decide) (by decide) (by decide) s1.st A 0
    (by simp [s1]) (by simpa [s1, s0] using hZ) (by simpa [s1, s0] using hT)
  rw [hv_u8] at h2
  have h3 := pp_ex_subL (a := 8) (b := 13) (by decide) (A + 0) f
    {s1 with Z := List.replicate (A + 0) true}.st (by simp) (by simpa [s1, s0] using hF)
  rw [hv_u8, hv_u13] at h3
  set s3 : hv_HS := {s1 with Z := [], F := List.replicate (f - (A + 0)) true}
  have h4 := pp_ex_copyU (a := 7) (b := 9) (by decide) (by decide) (by decide) s3.st A 0
    (by simp [s3, s1]) (by simpa [s3, s1, s0] using hS) (by simpa [s3, s1, s0] using hT)
  rw [hv_u9] at h4
  have h5 := pp_ex_pushU 9 {s3 with S := List.replicate (A + 0) true}.st (A + 0) (by simp)
  rw [hv_u9] at h5
  have h6 := pp_ex_copyU (a := 13) (b := 8) (by decide) (by decide) (by decide)
    {s3 with S := List.replicate (A + 0 + 1) true}.st (f - (A + 0)) 0
    (by simp [s3]) (by simp [s3]) (by simpa [s3, s1, s0] using hT)
  rw [hv_u8] at h6
  have h7 := pp_ex_subL (a := 8) (b := 9) (by decide) (f - (A + 0) + 0) (A + 0 + 1)
    {s3 with S := List.replicate (A + 0 + 1) true,
             Z := List.replicate (f - (A + 0) + 0) true}.st (by simp) (by simp)
  rw [hv_u8, hv_u9] at h7
  set s7 : hv_HS := {s3 with S := List.replicate J true}
  have h7' : ExecLe (pp_subL 8 9) {s3 with S := List.replicate (A + 0 + 1) true,
                                           Z := List.replicate (f - (A + 0) + 0) true}.st (.norm s7.st)
      (3 * (f - (A + 0) + 0) + 2) :=
    h7.cast rfl le_rfl
  have h8 := pp_ex_copyU (a := 9) (b := 11) (by decide) (by decide) (by decide) s7.st J 0
    (by simp [s7]) (by simpa [s7, s3, s1, s0] using hK) (by simpa [s7, s3, s1, s0] using hT)
  rw [hv_u11] at h8
  have h9 := pp_ex_triL (a := 11) (b := 12) (c := 14) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (J + 0) 0 0
    {s7 with K := List.replicate (J + 0) true}.st (by simp)
    (by simpa [s7, s3, s1, s0] using hXC) (by simpa [s7, s3, s1, s0] using hH)
    (by simpa [s7, s3, s1, s0] using hT)
  rw [hv_u11, hv_u12, hv_u14] at h9
  set s9 : hv_HS := {s7 with K := [], XC := List.replicate J true, H := List.replicate L true}
  have h9' : ExecLe (pp_triL 11 12 14) {s7 with K := List.replicate (J + 0) true}.st
      (.norm s9.st) ((J + 0) * (5 * (0 + (J + 0)) + 7) + 2) :=
    h9.cast (by simp only [s9, L, Nat.zero_add, Nat.add_zero]) le_rfl
  have h10 := pp_ex_copyU (a := 4) (b := 17) (by decide) (by decide) (by decide) s9.st n 0
    (by simpa [s9, s7, s3, s1, s0] using hN) (by simpa [s9, s7, s3, s1, s0] using hCC)
    (by simpa [s9, s7, s3, s1, s0] using hT)
  rw [hv_u17] at h10
  have h11 := pp_ex_copyU (a := 9) (b := 8) (by decide) (by decide) (by decide)
    {s9 with CC := List.replicate (n + 0) true}.st J 0
    (by simp [s9, s7]) (by simp [s9, s7, s3]) (by simpa [s9, s7, s3, s1, s0] using hT)
  rw [hv_u8] at h11
  have h12 := pp_ex_subL (a := 8) (b := 17) (by decide) (J + 0) (n + 0)
    {s9 with CC := List.replicate (n + 0) true, Z := List.replicate (J + 0) true}.st
    (by simp) (by simp)
  rw [hv_u8, hv_u17] at h12
  have h13 := pp_ex_copyU (a := 14) (b := 17) (by decide) (by decide) (by decide)
    {s9 with CC := List.replicate (n + 0 - (J + 0)) true, Z := []}.st L (n + 0 - (J + 0))
    (by simp [s9]) (by simp) (by simpa [s9, s7, s3, s1, s0] using hT)
  rw [hv_u17] at h13
  set s13 : hv_HS := {s9 with CC := List.replicate (L + (n - J)) true}
  have h13' : ExecLe (copyVia 14 17 10)
      {s9 with CC := List.replicate (n + 0 - (J + 0)) true, Z := []}.st (.norm s13.st)
      (5 * L + 4) :=
    h13.cast rfl le_rfl
  have h14 := pp_ex_copyU (a := 7) (b := 15) (by decide) (by decide) (by decide) s13.st A 0
    (by simp [s13, s9, s7, s3, s1]) (by simpa [s13, s9, s7, s3, s1, s0] using hRF)
    (by simpa [s13, s9, s7, s3, s1, s0] using hT)
  rw [hv_u15] at h14
  have h15 := pp_ex_pushU 15 {s13 with RF := List.replicate (A + 0) true}.st (A + 0) (by simp)
  rw [hv_u15] at h15
  have h16 := pp_ex_subL (a := 17) (b := 15) (by decide) (L + (n - J)) (A + 0 + 1)
    {s13 with RF := List.replicate (A + 0 + 1) true}.st (by simp [s13]) (by simp)
  rw [hv_u17, hv_u15] at h16
  set s16 : hv_HS := {s13 with CC := [], RF := List.replicate (A + 1 - (L + (n - J))) true}
  have h16' : ExecLe (pp_subL 17 15) {s13 with RF := List.replicate (A + 0 + 1) true}.st
      (.norm s16.st) (3 * (L + (n - J)) + 2) :=
    h16.cast rfl le_rfl
  have h17 := pp_ex_copyU (a := 4) (b := 16) (by decide) (by decide) (by decide) s16.st n 0
    (by simpa [s16, s13, s9, s7, s3, s1, s0] using hN)
    (by simpa [s16, s13, s9, s7, s3, s1, s0] using hCT)
    (by simpa [s16, s13, s9, s7, s3, s1, s0] using hT)
  rw [hv_u16] at h17
  have h18 := pp_ex_pushU 16 {s16 with CT := List.replicate (n + 0) true}.st (n + 0) (by simp)
  rw [hv_u16] at h18
  have h19 := pp_ex_copyU (a := 14) (b := 16) (by decide) (by decide) (by decide)
    {s16 with CT := List.replicate (n + 0 + 1) true}.st L (n + 0 + 1)
    (by simp [s16, s13, s9]) (by simp) (by simpa [s16, s13, s9, s7, s3, s1, s0] using hT)
  rw [hv_u16] at h19
  refine (h0.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm (h7'.seq_norm (h8.seq_norm (h9'.seq_norm (h10.seq_norm (h11.seq_norm
    (h12.seq_norm (h13'.seq_norm (h14.seq_norm (h15.seq_norm (h16'.seq_norm (h17.seq_norm
    (h18.seq_norm h19))))))))))))))))))).cast ?_ ?_
  · congr 1; simp only [s16, s13, s9, s7, s3, s1, s0, A, d1, J, L, Nat.add_zero]
    cases s; simp_all
  · clear h0 h1 h2 h3 h4 h5 h6 h7 h7' h8 h9 h9' h10 h11 h12 h13 h13' h14 h15 h16 h16' h17 h18 h19
    clear s16 s13 s9 s7 s3 s1 s0
    have hAd : A = n + n * n := rfl
    have hJd : J = A + 1 - (f - A) := rfl
    have hLd : 2 * L = J * (J - 1) := by have := pp_ts_two J 0; simpa [L] using this
    clear_value L J d1 A
    simp only [pp_Tp1, Nat.add_zero, Nat.zero_add]
    have hA : A ≤ V := by omega
    have hn : n ≤ V := by subst hAd; nlinarith
    have hJ : J ≤ V + 1 := by omega
    have h2 : J * (J - 1) ≤ (V + 1) * (V + 1) := Nat.mul_le_mul hJ (by omega)
    have m1 : n * (5 * n + 5) ≤ V * (5 * V + 5) := Nat.mul_le_mul hn (by omega)
    have m2 : J * (5 * J + 7) ≤ (V + 1) * (5 * (V + 1) + 7) := Nat.mul_le_mul hJ (by omega)
    have e1 : V * (5 * V + 5) = 5 * (V * V) + 5 * V := by ring
    have e2 : (V + 1) * (5 * (V + 1) + 7) = 5 * (V * V) + 17 * V + 12 := by ring
    have e3 : (V + 1) * (V + 1) = V * V + 2 * V + 1 := by ring
    have hnJ : n - J ≤ n := Nat.sub_le n J
    clear hAd
    have q1 : n * (5 * n + 5) ≤ 5 * (V * V) + 5 * V := e1 ▸ m1
    have q2 : J * (5 * J + 7) ≤ 5 * (V * V) + 17 * V + 12 := e2 ▸ m2
    have q3 : 2 * L ≤ V * V + 2 * V + 1 := by rw [hLd]; exact e3 ▸ h2
    clear m1 m2 h2 e1 e2 e3 hLd hJd hfA
    generalize n * (5 * n + 5) = a at q1 ⊢
    generalize J * (5 * J + 7) = b at q2 ⊢
    generalize V * V = c at q1 q2 q3 ⊢
    have r1 : f - A ≤ V := by omega
    have r2 : n - J ≤ V := by omega
    generalize f - A = u at *
    generalize n - J = w at *
    linarith

/-! ## The dummy layers -/

/-- The row of an `X₂` task. -/
def pp_row2 (A d1 : ℕ) : List SatSym :=
  (List.replicate A [zero]).flatten ++ (List.replicate d1 [pos]).flatten ++ [sep]

/-- The row of an `X₃` task. -/
def pp_row3 (A d1 d2 : ℕ) : List SatSym :=
  (List.replicate A [zero]).flatten ++ (List.replicate d1 [zero]).flatten ++
    (List.replicate d2 [pos]).flatten ++ [sep]

def pp_body2 : Cmd := .seq (pp_cpE 7 [zero]) (.seq (pp_cpE 13 [pos]) (dp_em [sep]))

def pp_body3 : Cmd :=
  .seq (pp_cpE 7 [zero]) (.seq (pp_cpE 13 [zero]) (.seq (pp_cpE 15 [pos]) (dp_em [sep])))

theorem pp_ex_body2 (A d1 : ℕ) (s : hv_HS) (E : List SatSym) (hY : s.Y = List.replicate A true)
    (hF : s.F = List.replicate d1 true) (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe pp_body2 s.st (.norm {s with R := rv (E ++ pp_row2 A d1)}.st)
      (9 * A + 9 * d1 + 15) := by
  have h1 := pp_ex_cpE (a := 7) (by decide) (by decide) [zero] A s E (by simpa using hY) hZ hT hR
  have h2 := pp_ex_cpE (a := 13) (by decide) (by decide) [pos] d1
    {s with R := rv (E ++ (List.replicate A [zero]).flatten)} _ (by simpa using hF) hZ hT rfl
  have h3 := dp_ex_em [sep] _
    {s with R := rv (E ++ (List.replicate A [zero]).flatten ++ (List.replicate d1 [pos]).flatten)}
    rfl
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · simp [pp_row2, List.append_assoc]
  · simp; omega

theorem pp_ex_body3 (A d1 d2 : ℕ) (s : hv_HS) (E : List SatSym)
    (hY : s.Y = List.replicate A true) (hF : s.F = List.replicate d1 true)
    (hRF : s.RF = List.replicate d2 true) (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe pp_body3 s.st (.norm {s with R := rv (E ++ pp_row3 A d1 d2)}.st)
      (9 * A + 9 * d1 + 9 * d2 + 21) := by
  have h1 := pp_ex_cpE (a := 7) (by decide) (by decide) [zero] A s E (by simpa using hY) hZ hT hR
  have h2 := pp_ex_cpE (a := 13) (by decide) (by decide) [zero] d1
    {s with R := rv (E ++ (List.replicate A [zero]).flatten)} _ (by simpa using hF) hZ hT rfl
  have h3 := pp_ex_cpE (a := 15) (by decide) (by decide) [pos] d2
    {s with R := rv (E ++ (List.replicate A [zero]).flatten ++ (List.replicate d1 [zero]).flatten)}
    _ (by simpa using hRF) hZ hT rfl
  have h4 := dp_ex_em [sep] _
    {s with R := rv (E ++ (List.replicate A [zero]).flatten ++ (List.replicate d1 [zero]).flatten ++
      (List.replicate d2 [pos]).flatten)} rfl
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · simp [pp_row3, List.append_assoc]
  · simp; omega

def pp_rowL2 : Cmd := .loop (.pop 11 .brk pp_body2 pp_body2)

theorem pp_ex_rowL2 (A d1 : ℕ) : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym),
    s.K = List.replicate k true → s.Y = List.replicate A true →
    s.F = List.replicate d1 true → s.Z = [] → s.T = [] → s.R = rv E →
    ExecLe pp_rowL2 s.st
      (.norm {s with K := [], R := rv (E ++ (List.replicate k (pp_row2 A d1)).flatten)}.st)
      (k * (9 * A + 9 * d1 + 16) + 2)
  | 0, s, E, hK, _, _, _, _, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hK) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hK, hY, hF, hZ, hT, hR => by
    have h1 := pp_ex_body2 A d1 {s with K := List.replicate k true} E hY hF hZ hT hR
    have hb : ExecLe (.pop 11 .brk pp_body2 pp_body2) s.st
        (.norm {s with K := List.replicate k true, R := rv (E ++ pp_row2 A d1)}.st)
        (9 * A + 9 * d1 + 16) :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using h1)).cast rfl le_rfl
    have ih := pp_ex_rowL2 A d1 k {s with K := List.replicate k true, R := rv (E ++ pp_row2 A d1)}
      (E ++ pp_row2 A d1) rfl hY hF hZ hT rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [Nat.add_mul, Nat.one_mul]; omega)
    simp [List.replicate_succ, List.append_assoc]

def pp_rowL3 : Cmd := .loop (.pop 16 .brk pp_body3 pp_body3)

theorem pp_ex_rowL3 (A d1 d2 : ℕ) : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym),
    s.CT = List.replicate k true → s.Y = List.replicate A true →
    s.F = List.replicate d1 true → s.RF = List.replicate d2 true → s.Z = [] → s.T = [] →
    s.R = rv E →
    ExecLe pp_rowL3 s.st
      (.norm {s with CT := [], R := rv (E ++ (List.replicate k (pp_row3 A d1 d2)).flatten)}.st)
      (k * (9 * A + 9 * d1 + 9 * d2 + 22) + 2)
  | 0, s, E, hK, _, _, _, _, _, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hK) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hK, hY, hF, hRF, hZ, hT, hR => by
    have h1 := pp_ex_body3 A d1 d2 {s with CT := List.replicate k true} E hY hF hRF hZ hT hR
    have hb : ExecLe (.pop 16 .brk pp_body3 pp_body3) s.st
        (.norm {s with CT := List.replicate k true, R := rv (E ++ pp_row3 A d1 d2)}.st)
        (9 * A + 9 * d1 + 9 * d2 + 22) :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using h1)).cast rfl le_rfl
    have ih := pp_ex_rowL3 A d1 d2 k
      {s with CT := List.replicate k true, R := rv (E ++ pp_row3 A d1 d2)}
      (E ++ pp_row3 A d1 d2) rfl hY hF hRF hZ hT rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [Nat.add_mul, Nat.one_mul]; omega)
    simp [List.replicate_succ, List.append_assoc]

def pp_post2 : Cmd := .seq (pp_cpE 13 [sep]) (.seq (copyVia 15 11 10) (.seq pp_rowL2 pp_rowL3))

/-- The printed dummy layers. -/
def pp_layW (A d1 d2 d3 : ℕ) : List SatSym :=
  (List.replicate d1 [sep]).flatten ++ (List.replicate d2 (pp_row2 A d1)).flatten ++
    (List.replicate d3 (pp_row3 A d1 d2)).flatten

def pp_Tp2 (V : ℕ) : ℕ := 50 * (V * V) + 70 * V + 30

theorem pp_ex_post2 (A d1 d2 d3 V : ℕ) (s : hv_HS) (E : List SatSym)
    (hY : s.Y = List.replicate A true) (hF : s.F = List.replicate d1 true)
    (hRF : s.RF = List.replicate d2 true) (hCT : s.CT = List.replicate d3 true)
    (hK : s.K = []) (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E)
    (hA : A ≤ V) (h1 : d1 ≤ V) (h2 : d2 ≤ V) (h3 : d3 ≤ V) :
    ∃ s' : hv_HS, ExecLe pp_post2 s.st (.norm s'.st) (pp_Tp2 V) ∧
      s'.R = rv (E ++ pp_layW A d1 d2 d3) := by
  have g1 := pp_ex_cpE (a := 13) (by decide) (by decide) [sep] d1 s E (by simpa using hF) hZ hT hR
  set E1 := E ++ (List.replicate d1 [sep]).flatten
  have g2 := pp_ex_copyU (a := 15) (b := 11) (by decide) (by decide) (by decide)
    {s with R := rv E1}.st d2 0 (by simpa using hRF) (by simpa using hK) (by simpa using hT)
  rw [hv_u11, Nat.add_zero] at g2
  have g3 := pp_ex_rowL2 A d1 d2 {s with R := rv E1, K := List.replicate d2 true} E1 rfl hY hF
    hZ hT rfl
  set E2 := E1 ++ (List.replicate d2 (pp_row2 A d1)).flatten
  have g3' : ExecLe pp_rowL2 {s with R := rv E1, K := List.replicate d2 true}.st
      (.norm {s with R := rv E2, K := []}.st) (d2 * (9 * A + 9 * d1 + 16) + 2) := g3
  have g4 := pp_ex_rowL3 A d1 d2 d3 {s with R := rv E2, K := []} E2 hCT hY hF hRF hZ hT rfl
  refine ⟨_, (g1.seq_norm (g2.seq_norm (g3'.seq_norm g4))).cast rfl ?_, ?_⟩
  · simp only [pp_Tp2, List.length_singleton]
    have m1 : d2 * (9 * A + 9 * d1 + 16) ≤ V * (9 * V + 9 * V + 16) :=
      Nat.mul_le_mul h2 (by omega)
    have m2 : d3 * (9 * A + 9 * d1 + 9 * d2 + 22) ≤ V * (9 * V + 9 * V + 9 * V + 22) :=
      Nat.mul_le_mul h3 (by omega)
    have e1 : V * (9 * V + 9 * V + 16) = 18 * (V * V) + 16 * V := by ring
    have e2 : V * (9 * V + 9 * V + 9 * V + 22) = 27 * (V * V) + 22 * V := by ring
    rw [e1] at m1; rw [e2] at m2
    generalize d2 * (9 * A + 9 * d1 + 16) = a at m1 ⊢
    generalize d3 * (9 * A + 9 * d1 + 9 * d2 + 22) = b at m2 ⊢
    generalize V * V = c at m1 m2 ⊢
    linarith
  · simp [pp_layW, E2, E1, List.append_assoc]

end Pnp.Karp.PCS
