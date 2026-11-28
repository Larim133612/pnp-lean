import Pnp.Karp.IsoTreeVer

/-!
# ISOMORPHIC SPANNING TREE ∈ NP: the verifier program

For an instance with rows `hr :: rest`, `n = |hr|` (graph `G` in the rows `< n` of `rest`, tree
`T` in the rows `n + u`), the certificate is read as `n` blocks `F_u` of `n` bits (the bijection
`f`: `F_u` one-hot at `f u`), a block `B_0` (the root `σ₀`) and, for `i = 1, …, n - 1`, two
blocks `A_i` (the vertex `σᵢ`) and `D_i` (its parent `p σᵢ`).

Program (`isv_ver`): parse; `n = 0` accepts; read the `F_u`, check that they form a permutation
and keep them in `P` (`isv_fL`); read `B_0`, check it one-hot and without a `T`-loop; then per
step (`isv_body`): `D` one-hot, `D` among the seen vertices `S`, `A` one-hot and not in `S`
(`S := S ∪ A`), `A`–`D` a `T`-edge, no `T`-edge from `A` to `S ∖ D`, and `F_A`–`F_D` a
`G`-edge (the blocks `F_A`, `F_D` are looked up in `P`).
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.SubsetSum Pnp.Karp.DegTree

/-! ## One step -/

def isv_body : Cmd :=
  .seq hv_takeN (.seq (hv_mvo 7 3) (.seq hv_takeN (.seq (hv_mvo 7 6) (.seq dcv_permC8
  (.seq (hv_mvo 6 7) (.seq (hv_mvo 3 6) (.seq dcv_hitC (.seq hv_permC (.seq isv_edgeT
  (.seq (drain 7) (.seq isv_mnC (.seq isv_negT (.seq (drain 7)
  (.seq isv_lkD (.seq (hv_mvo 8 3) (.seq isv_lkA (.seq (hv_mvo 8 6) (.seq (hv_mvo 3 7)
  (.seq hv_edgeC (.seq (drain 6) (drain 7)))))))))))))))))))))

/-- The checks of one step (remaining certificate `R`, seen vector `S`, bijection blocks `F`). -/
def isv_ok (rows : List (List SatSym)) (n : ℕ) (F R S : Str) : Bool :=
  hv_permOk (hv_tk n (R.drop n)) [] && (dcv_hit (hv_tk n (R.drop n)) S &&
    (hv_permOk (hv_tk n R) S && (isv_eT rows n (hv_tk n R) (hv_tk n (R.drop n)) &&
    (!isv_eT rows n (hv_tk n R) (isv_mn (hv_orV (hv_tk n R) S) (hv_tk n (R.drop n))) &&
    hv_edgeB rows (isv_lkZ n (hv_tk n R) (F ++ (R.drop n).drop n) [])
      (isv_lkZ n (hv_tk n (R.drop n)) (F ++ (R.drop n).drop n) [])))))

/-- The invariant of the main loop. -/
structure isv_Inv (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hM : s.M = enc rows
  hK : s.K = []
  hT : s.T = []
  hX : s.X = []
  hY : s.Y = []
  hZ : s.Z = []
  hXC : s.XC = []
  hF : s.F = []
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hS : s.S.length = n
  hP : s.P.length = n * n

theorem isv_nchk {c d : Cmd} {σ σ' : ℕ → Str} {b : Bool} {r : Res} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (if b then .halt false else .norm σ') T₁) (h2 : b = false → ExecLe d σ' r T₂) :
    ExecLe (.seq c d) σ (if b then .halt false else r) (T₁ + T₂) := by
  cases b
  · exact h1.seq_norm (h2 rfl)
  · exact (ExecLe.seq_halt h1).mono (by omega)

theorem isv_if6 (b1 b2 b3 b4 b5 b6 : Bool) (r : Res) :
    (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then .halt false else
      (if b6 then r else .halt false)) else .halt false) else .halt false) else .halt false)
      else .halt false) =
    (if (b1 && (b2 && (b3 && (b4 && (!b5 && b6))))) then r else .halt false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

theorem isv_cost_aux (n q a d m t : ℕ) (ha : a ≤ q) (hd : d ≤ q) :
    10 * n + 8 + (4 * n + 4 + (10 * n + 8 + (4 * n + 4 + (12 * n + 10 + (4 * n + 4 +
      (4 * n + 4 + (11 * n + 7 * n + 16 + (12 * n + 10 + (2 * (5 * m + 40 * n + t + 40) + 2 +
      (2 * n + 2 + (13 * n + 7 * n + 20 + (2 * (5 * m + 40 * n + t + 40) + 2 + (2 * n + 2 +
      (16 * q + 16 * n + 5 * q + 7 * n + 12 + (4 * d + 4 + (16 * q + 16 * n + 5 * q + 7 * n + 12 +
      (4 * a + 4 + (4 * d + 4 + (10 * m + 52 * (2 * n) + 2 * t + 50 +
      (2 * a + 2 + (2 * d + 2))))))))))))))))))))) ≤
    80 * q + 600 * n + 40 * m + 6 * t + 600 := by linarith

/-- Cost of the loop body. -/
def isv_Tb (n Lm Ts : ℕ) : ℕ := 80 * (n * n) + 600 * n + 40 * Lm + 6 * Ts + 600

theorem isv_ex_body (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : isv_Inv rows n s) :
    ExecLe isv_body s.st
      (if isv_ok rows n s.P s.R s.S then
        .norm {s with R := (s.R.drop n).drop n, S := hv_orV (hv_tk n s.R) s.S}.st
      else .halt false) (isv_Tb n s.M.length (hv_Tsc (2 * n) rows)) := by
  obtain ⟨hN, hM, hK, hT, hX, hY, hZ, hXC, hF, hQ, hCC, hG, hH, hRF, hCT, hS, hP⟩ := hi
  cases s with
  | mk R0 M0 P0 Q0 N0 I0 X0 Y0 Z0 S0 T0 K0 XC0 F0 H0 RF0 CT0 CC0 G0 => ?_
  simp only at hN hM hK hT hX hY hZ hXC hF hQ hCC hG hH hRF hCT hS hP ⊢
  subst hN hM hK hT hX hY hZ hXC hF hQ hCC hG hH hRF hCT
  set s : hv_HS := ⟨R0, enc rows, P0, [], List.replicate n true, I0, [], [], [], S0, [], [], [],
    [], [], [], [], [], []⟩ with hs
  set A := hv_tk n R0
  set R1 := R0.drop n
  set D := hv_tk n R1
  set R2 := R1.drop n
  have hA : A.length = n := hv_length_tk _ _
  have hD : D.length = n := hv_length_tk _ _
  -- 1-4. read A (parked in Q) and D (in X)
  have h1 := hv_ex_takeN n s rfl rfl rfl rfl
  have h2 := hv_ex_mvo (a := 7) (b := 3) (by decide) (by decide) (by decide)
    {s with R := R1, Y := A}.st rfl
  simp only [hv_u7, hv_st7, hv_u3, hv_st3] at h2
  have h3 := hv_ex_takeN n {s with R := R1, Y := [], Q := A ++ s.Q} rfl rfl rfl rfl
  have h4 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s with R := R1.drop n, Y := D, Q := A ++ s.Q}.st rfl
  simp only [hv_u6, hv_st6, hv_u7, hv_st7] at h4
  set s4 : hv_HS := {s with R := R2, Y := [], X := D ++ s.X, Q := A ++ s.Q}
  -- 5. D one-hot
  have h5 := dcv_ex_permC8 s4 rfl rfl rfl (by simp [s4, s])
  -- 6-7. D to Y, A to X
  have h6 := hv_ex_mvo (a := 6) (b := 7) (by decide) (by decide) (by decide)
    {s4 with Z := hv_orV s4.X s4.Z}.st rfl
  simp only [hv_u6, hv_st6, hv_u7, hv_st7] at h6
  have h7 := hv_ex_mvo (a := 3) (b := 6) (by decide) (by decide) (by decide)
    {s4 with Z := hv_orV s4.X s4.Z, X := [], Y := s4.X ++ s4.Y}.st rfl
  simp only [hv_u6, hv_st6, hv_u3, hv_st3] at h7
  set s7 : hv_HS := {s with R := R2, X := A, Y := D, Z := D}
  -- 8. D among the seen vertices
  have h8 := dcv_ex_hitC s7 rfl rfl rfl rfl
  -- 9. A new
  have h9 := hv_ex_permC s7 rfl rfl rfl (by simp [s7, s]; omega)
  set S1 := hv_orV A S0
  set s9 : hv_HS := {s7 with S := S1}
  have hS1 : S1.length = n := by simp [S1, hv_length_orV, hA]
  -- 10. the tree edge
  have h10 := isv_ex_edgeT rows n s9 hsep
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [s9, s7, hA], by simp [s9, s7, hD]⟩
  -- 11-13. no other tree edge to the seen vertices
  have h11 := hv_ex_drain 7 s9.st
  simp only [hv_u7, hv_st7] at h11
  have h12 := isv_ex_mnC {s9 with Y := []} rfl rfl rfl rfl
  simp only at h12
  set E := isv_mn S1 D
  have hE : E.length = n := by simp [E, isv_length_mn, hS1]
  have h13 := isv_ex_negT rows n {s9 with Y := E} hsep
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [s9, s7, hA], by simp [hE]⟩
  have h14 := hv_ex_drain 7 {s9 with Y := E}.st
  simp only [hv_u7, hv_st7] at h14
  -- 15-18. look up the images
  have h15 := isv_ex_lkD n {s9 with Y := []} rfl rfl rfl rfl rfl hP (by simp [s9, s7, hD])
  simp only at h15
  set D' := isv_lkZ n D (P0 ++ R2) []
  have h16 := hv_ex_mvo (a := 8) (b := 3) (by decide) (by decide) (by decide)
    {s9 with Y := [], Z := D'}.st rfl
  simp only [hv_u8, hv_st8, hv_u3, hv_st3] at h16
  have h17 := isv_ex_lkA n {s9 with Y := [], Z := [], Q := D' ++ []} rfl rfl rfl rfl rfl hP
    (by simp [s9, s7, hA])
  simp only at h17
  set A' := isv_lkZ n A (P0 ++ R2) []
  have h18 := hv_ex_mvo (a := 8) (b := 6) (by decide) (by decide) (by decide)
    {s9 with Y := [], Z := A', Q := D' ++ [], X := []}.st rfl
  simp only [hv_u8, hv_st8, hv_u6, hv_st6] at h18
  have h19 := hv_ex_mvo (a := 3) (b := 7) (by decide) (by decide) (by decide)
    {s9 with Y := [], Z := [], Q := D' ++ [], X := A' ++ []}.st rfl
  simp only [hv_u3, hv_st3, hv_u7, hv_st7] at h19
  set s19 : hv_HS := {s9 with Y := D', Z := [], Q := [], X := A'}
  have h20 : hv_permOk D [] = true → hv_permOk A S0 = true →
      ExecLe hv_edgeC s19.st (if hv_edgeB rows A' D' then .norm s19.st else .halt false)
        (10 * s.M.length + 52 * (2 * n) + 2 * hv_Tsc (2 * n) rows + 50) := by
    intro hD1 hA1
    have hA' : A'.length = n := by
      simp [A', isv_length_lkZ, isv_permOk_count _ _ hA1]
    have hD' : D'.length = n := by
      simp [D', isv_length_lkZ, isv_permOk_count _ _ hD1]
    exact hv_ex_edgeC rows (2 * n) s19 hsep rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [s19, hA']; omega) (by simp [s19, hD']; omega)
  have h21 := hv_ex_drain 6 s19.st
  simp only [hv_u6, hv_st6] at h21
  have h22 := hv_ex_drain 7 {s19 with X := []}.st
  simp only [hv_u7, hv_st7] at h22
  simp only [s19, s9, s7, s4, hs, List.append_nil, isv_orV_nil] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 ⊢
  have e20 := fun hD1 hA1 => dcv_chk (h20 hD1 hA1) (fun _ => h21.seq_norm h22)
  have e13 := fun hD1 hA1 => isv_nchk h13 (fun _ => h14.seq_norm (h15.seq_norm (h16.seq_norm
    (h17.seq_norm (h18.seq_norm (h19.seq_norm (e20 hD1 hA1)))))))
  have e10 := fun hD1 hA1 => dcv_chk h10 (fun _ => h11.seq_norm (h12.seq_norm (e13 hD1 hA1)))
  have e9 := fun hD1 => dcv_chk h9 (fun hA1 => e10 hD1 hA1)
  have e8 := fun hD1 => dcv_chk h8 (fun _ => e9 hD1)
  have e5 := dcv_chk h5 (fun hD1 => h6.seq_norm (h7.seq_norm (e8 hD1)))
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm e5)))).cast ?_ ?_
  · rw [isv_if6]; rfl
  · simp only [isv_Tb, isv_Tsh, hA, hD, hS, hE, hv_length_orV, List.length_append, List.length_nil]
    have hA'l : A'.length ≤ n * n := by
      simp only [A', isv_length_lkZ, List.length_nil, Nat.add_zero]
      exact Nat.mul_le_mul_right n (hA ▸ List.count_le_length)
    have hD'l : D'.length ≤ n * n := by
      simp only [D', isv_length_lkZ, List.length_nil, Nat.add_zero]
      exact Nat.mul_le_mul_right n (hD ▸ List.count_le_length)
    rw [hS1]
    have : n * (16 * n + 16) = 16 * (n * n) + 16 * n := by ring
    clear e5 e8 e9 e10 e13 e20 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
    generalize A'.length = a at hA'l ⊢
    generalize D'.length = d at hD'l ⊢
    generalize (enc rows).length = m
    generalize hv_Tsc (2 * n) rows = t
    generalize n * n = q at hA'l hD'l this ⊢
    rw [this]
    exact isv_cost_aux n q a d m t hA'l hD'l


/-! ## The main loop -/

def isv_mainL : Cmd := .loop (.pop 5 (.halt true) isv_body isv_body)

/-- What the main loop computes (`k`: the remaining iterations). -/
def isv_mainF (rows : List (List SatSym)) (n : ℕ) (F : Str) : ℕ → Str → Str → Bool
  | 0, _, _ => true
  | k + 1, R, S => isv_ok rows n F R S &&
      isv_mainF rows n F k ((R.drop n).drop n) (hv_orV (hv_tk n R) S)

theorem isv_ex_mainL (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), isv_Inv rows n s → s.I = List.replicate k true →
    ExecLe isv_mainL s.st (.halt (isv_mainF rows n s.P k s.R s.S))
      ((k + 1) * (isv_Tb n s.M.length (hv_Tsc (2 * n) rows) + 1) + 2)
  | 0, s, hi, hI => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) (ExecLe.halt true _))).cast
      rfl ?_
    omega
  | k + 1, s, hi, hI => by
    have hb := isv_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    by_cases hc : isv_ok rows n s.P s.R s.S = true
    · rw [if_pos hc] at hb
      have hi' : isv_Inv rows n {s with I := List.replicate k true, R := (s.R.drop n).drop n, S := hv_orV (hv_tk n s.R) s.S} := by
        obtain ⟨⟩ := hi
        constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := isv_ex_mainL rows n hsep k _ hi' rfl
      simp only at ih
      have e : isv_mainF rows n s.P (k + 1) s.R s.S =
          isv_mainF rows n s.P k ((s.R.drop n).drop n) (hv_orV (hv_tk n s.R) s.S) := by
        simp [isv_mainF, hc]
      rw [e]
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast rfl ?_
      simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      have e : isv_mainF rows n s.P (k + 1) s.R s.S = false := by simp [isv_mainF, hc]
      rw [e]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

/-! ## The whole verifier -/

def isv_run : Cmd :=
  .seq isv_nL (.seq pv2_chk0 (.seq (copyVia 4 5 10) (.seq hv_initS (.seq isv_fL
    (.seq (move 8 2) (.seq (drain 9) (.seq hv_initS (.seq hv_takeN (.seq (hv_mvo 7 6)
    (.seq hv_permC (.seq (copyVia 6 7 10) (.seq isv_negT (.seq (drain 6) (.seq (drain 7)
    (.seq hv_initI isv_mainL)))))))))))))))

def isv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq tv_frL (.seq (move 10 2) isv_run))))

/-- The answer of the verifier on the rows `rest`, `n = |hr|` and the certificate `y`. -/
def isv_res (rows : List (List SatSym)) (n : ℕ) (y : Str) : Bool :=
  decide (n = 0) ||
    (isv_fF n n y (List.replicate n false) &&
      (hv_permOk (hv_tk n (y.drop (n * n))) (List.replicate n false) &&
        (!isv_eT rows n (hv_tk n (y.drop (n * n))) (hv_tk n (y.drop (n * n))) &&
          isv_mainF rows n (hv_tk (n * n) y) (n - 1) ((y.drop (n * n)).drop n)
            (hv_orV (hv_tk n (y.drop (n * n))) (List.replicate n false)))))

/-- The answer of the verifier on `(w, y)`. -/
def isv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | hr :: rest => isv_res rest hr.length y

/-- Cost of the run after parsing. -/
def isv_Trun (n Lm Ts : ℕ) : ℕ := (n + 1) * (isv_Tb n Lm Ts + 1) + 40 * (n * n) + 300 * n + 300

theorem isv_Trun_ge (n Lm Ts : ℕ) :
    n * (isv_Tb n Lm Ts + 1) + isv_Tb n Lm Ts + 40 * (n * n) + 300 * n + 300 ≤ isv_Trun n Lm Ts := by
  unfold isv_Trun; nlinarith

theorem isv_ex_run (rows : List (List SatSym)) (Kb y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe isv_run {hv_s0 y (enc rows) with P := Kb}.st
      (.halt (isv_res rows Kb.length y))
      (isv_Trun Kb.length (enc rows).length (hv_Tsc (2 * Kb.length) rows)) := by
  set n := Kb.length with hnK
  set s0 : hv_HS := {hv_s0 y (enc rows) with P := Kb}
  have h1 := isv_ex_nL Kb s0 rfl
  simp only [s0, List.append_nil] at h1
  set s1 : hv_HS := {s0 with P := [], N := List.replicate n true}
  have h2 := pv2_ex_chk0 n s1 rfl
  by_cases hn : n = 0
  · rw [if_pos hn] at h2
    refine (h1.seq_norm (ExecLe.seq_halt h2)).cast ?_ ?_
    · simp [isv_res, n, hn]
    · simp only [isv_Trun, isv_Tb]; rw [hn]; omega
  rw [if_neg hn] at h2
  have h3 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s1.st rfl
  simp only [hv_st4, hv_st5, hv_u5, s1, s0, List.append_nil] at h3
  set s3 : hv_HS := {s1 with I := List.replicate n true}
  have h4 := hv_ex_initS n s3 rfl rfl rfl
  simp only [s3, s1, s0, List.append_nil] at h4
  set s4 : hv_HS := {s3 with S := List.replicate n false}
  have h5 := isv_ex_fL n n s4 rfl rfl rfl rfl rfl rfl rfl rfl (by simp [s4])
  simp only [s4, s3, s1, s0, List.append_nil] at h5
  set F := hv_tk (n * n) y
  have hF : F.length = n * n := hv_length_tk _ _
  set R1 := y.drop (n * n)
  by_cases hf : isv_fF n n y (List.replicate n false) = true
  swap
  · rw [if_neg hf] at h5
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm
      (ExecLe.seq_halt h5))))).cast ?_ ?_
    · simp [isv_res, n, hn, hf]
    · have e1 : n * (30 * n + 31) = 30 * (n * n) + 31 * n := by ring
      have e2 := isv_Trun_ge n (enc rows).length (hv_Tsc (2 * n) rows)
      have hT : 80 * (n * n) + 600 * n + 40 * (enc rows).length + 6 * hv_Tsc (2 * n) rows + 600
          = isv_Tb n (enc rows).length (hv_Tsc (2 * n) rows) := rfl
      simp only [List.length_replicate, ← hnK] at e2 ⊢
      rw [e1]
      generalize n * (isv_Tb n (enc rows).length (hv_Tsc (2 * n) rows) + 1) = P at e2
      generalize isv_Tb n (enc rows).length (hv_Tsc (2 * n) rows) = T at e2 hT
      generalize isv_Trun n (enc rows).length (hv_Tsc (2 * n) rows) = U at e2 ⊢
      generalize n * n = q at e2 hT ⊢
      omega
  rw [if_pos hf] at h5
  set s5 : hv_HS := {s4 with I := [], R := R1, S := isv_fS n n y (List.replicate n false), Z := F.reverse}
  have h6 := exec_move (a := 8) (b := 2) (by decide) _ s5.st rfl
  simp only [hv_st8, hv_st2, hv_u8, hv_u2, List.reverse_reverse, s5, s4, s3, s1, s0,
    List.append_nil] at h6
  set s6 : hv_HS := {s5 with Z := [], P := F}
  have h7 := hv_ex_drain 9 s6.st
  simp only [hv_st9, hv_u9] at h7
  have h8 := hv_ex_initS n {s6 with S := []} rfl rfl rfl
  simp only [List.append_nil] at h8
  set s8 : hv_HS := {s6 with S := List.replicate n false}
  have h9 := hv_ex_takeN n s8 rfl rfl rfl rfl
  set B0 := hv_tk n R1
  have hB0 : B0.length = n := hv_length_tk _ _
  have h10 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s8 with R := R1.drop n, Y := B0}.st rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil] at h10
  set s10 : hv_HS := {s8 with R := R1.drop n, Y := [], X := B0 ++ s8.X}
  have h11 := hv_ex_permC s10 rfl rfl rfl (by simp [s10, s8, s6, s5, s4, s3, s1, s0, hB0])
  set S1 := hv_orV B0 (List.replicate n false)
  have h12 := hv_ex_copy (a := 6) (b := 7) (by decide) (by decide) (by decide)
    {s10 with S := hv_orV s10.X s10.S}.st rfl
  simp only [hv_st6, hv_st7, hv_u7] at h12
  set s12 : hv_HS := {s10 with S := hv_orV s10.X s10.S, Y := s10.X ++ s10.Y}
  have h13 := isv_ex_negT rows n s12 hsep
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [s12, s10, s8, s6, s5, s4, s3, s1, s0, hB0],
      by simp [s12, s10, s8, s6, s5, s4, s3, s1, s0, hB0]⟩
  have h14 := hv_ex_drain 6 s12.st
  simp only [hv_st6, hv_u6] at h14
  have h15 := hv_ex_drain 7 {s12 with X := []}.st
  simp only [hv_st7, hv_u7] at h15
  have h16 := hv_ex_initI n {s12 with X := [], Y := []} rfl rfl rfl
  set s16 : hv_HS := {s12 with X := [], Y := [], I := List.replicate (n - 1) true}
  have hi : isv_Inv rows n s16 := by
    constructor <;> simp [s16, s12, s10, s8, s6, s5, s4, s3, s1, s0, hB0, hv_length_orV, hF]
  have h17 := isv_ex_mainL rows n hsep (n - 1) s16 hi rfl
  simp only [s16, s12, s10, s8, s6, s5, s4, s3, s1, s0, List.append_nil] at h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ⊢
  rw [show (n - 1 + 1) = n by omega] at h17
  have e13 := isv_nchk h13 (fun _ => h14.seq_norm (h15.seq_norm (h16.seq_norm h17)))
  have e11 := dcv_chk h11 (fun _ => h12.seq_norm e13)
  have ep := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm ((ExecLe.of h6).seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm e11)))))))))
  refine ep.cast ?_ ?_
  · simp only [isv_res, hf, decide_eq_true_eq, hn, decide_false, Bool.false_or, Bool.true_and]
    cases hb1 : hv_permOk B0 (List.replicate n false) <;>
      cases hb2 : isv_eT rows n B0 B0 <;> simp [hb1, hb2, B0, R1, F, S1, n]
  · have e1 : n * (30 * n + 31) = 30 * (n * n) + 31 * n := by ring
    have e2 := isv_Trun_ge n (enc rows).length (hv_Tsc (2 * n) rows)
    have e3 : (isv_fS n n y (List.replicate n false)).length = n := isv_length_fS _ _ _ _ (by simp)
    simp only [List.length_replicate, List.length_reverse, hF, hB0, e3, isv_Tsh, ← hnK] at e2 ⊢
    have hT : 80 * (n * n) + 600 * n + 40 * (enc rows).length + 6 * hv_Tsc (2 * n) rows + 600
        = isv_Tb n (enc rows).length (hv_Tsc (2 * n) rows) := rfl
    rw [e1]
    clear e11 e13 ep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hi
    generalize n * (isv_Tb n (enc rows).length (hv_Tsc (2 * n) rows) + 1) = P at e2 ⊢
    generalize isv_Tb n (enc rows).length (hv_Tsc (2 * n) rows) = T at e2 hT
    generalize isv_Trun n (enc rows).length (hv_Tsc (2 * n) rows) = U at e2 ⊢
    generalize n * n = q at e2 hT ⊢
    generalize (enc rows).length = m at e2 hT ⊢
    generalize hv_Tsc (2 * n) rows = t at e2 hT ⊢
    omega


/-- Time bound of the verifier. -/
def isv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 3

theorem isv_bound (L W t n S r : ℕ) (h1 : n + S + (r + 1) = t) (h2 : t ≤ W) (h3 : 2 * W ≤ L) :
    3 * L + 4 + (4 * W + 6 + (2 * (2 * t) + 2 + (3 * n + 3 + (2 * n + 2 +
      ((n + 1) * (80 * (n * n) + 600 * n + 40 * (2 * (S + r)) +
        6 * (10 * S + r * (7 * (2 * n) + 20) + 2 * (2 * n) + 8) + 600 + 1) +
        40 * (n * n) + 300 * n + 300))))) ≤ isv_Tver L := by
  have hn : n ≤ L := by omega
  have hS : S ≤ L := by omega
  have hr : r ≤ L := by omega
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hrn : r * n ≤ L * L := Nat.mul_le_mul hr hn
  have hX : 80 * (n * n) + 600 * n + 40 * (2 * (S + r)) +
      6 * (10 * S + r * (7 * (2 * n) + 20) + 2 * (2 * n) + 8) + 600 + 1 ≤
      164 * (L * L) + 1000 * L + 700 := by nlinarith
  have hY := Nat.mul_le_mul (show n + 1 ≤ L + 1 by omega) hX
  unfold isv_Tver
  nlinarith

theorem isv_exec_ver (z : Str) :
    ExecLe isv_ver (init [z]).stk (.halt (isv_vres (dec z).1 (dec z).2)) (isv_Tver z.length) := by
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
      (hv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c (hv_s0 y (enc (clauses w))).st r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 1) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have hsep := sep_not_mem_clauses w
  unfold isv_vres isv_ver
  rcases hcw : clauses w with _ | ⟨hr, rest⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq tv_frL (.seq (move 10 2) isv_run))
        (hv_s0 y (enc [])).st (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)).cast
        rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    have : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    simp only [htl, isv_Tver]; omega
  · rw [hcw] at hsum hsep hpre hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hF := tv_ex_fr (enc rest) hr (hv_s0 y (enc (hr :: rest))) (hsep hr (by simp))
      (by simp [enc_cons])
    simp only [List.append_nil] at hF
    have hM2 := exec_move (a := 10) (b := 2) (by decide) _
      {hv_s0 y (enc (hr :: rest)) with M := enc rest, T := (sv_bits hr).reverse}.st rfl
    simp only [hv_u10, hv_u2, hv_st10, hv_st2, List.reverse_reverse, List.append_nil] at hM2
    have hR := isv_ex_run rest (sv_bits hr) y (fun r hr' => hsep r (by simp [hr']))
    have hKl : (sv_bits hr).length = hr.length := by simp [sv_bits]
    rw [hKl] at hR
    refine (hpre _ _ _ (hF.seq_norm ((ExecLe.of hM2).seq_norm hR))).cast rfl ?_
    have hen : (enc rest).length = 2 * ((rest.map List.length).sum + rest.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    rw [hv_Tsc_eq]
    simp only [isv_Trun, isv_Tb, htl, hen, sv_bits, List.length_map, List.length_reverse]
    exact isv_bound z.length w.length (trunc w).length hr.length (rest.map List.length).sum
      rest.length (by omega) hw (by omega)


theorem isv_Tver_le (n : ℕ) : isv_Tver n ≤ tb 13 n := by
  unfold isv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 13 = (n + 2) ^ 10 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.IsoTree
