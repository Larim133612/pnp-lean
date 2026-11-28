import Pnp.Karp.MaxLeaf
import Pnp.Karp.DegTreeVerD

/-!
# MAXIMUM LEAF SPANNING TREE ∈ NP: the verifier program

The verifier decides the bit code of an instance `w` (rows `kr :: M`, `K = |kr|`, `n = |M|`,
`Pnp/Karp/MaxLeaf.lean`) and a certificate `y`.  The certificate is read as a block `Lf` of `n`
bits (the claimed leaves), a block `B_0` of `n` bits (the root `σ₀`) and, for each
`i = 1, …, n - 1`, two blocks `A_i` (the vertex `σᵢ`) and `D_i` (its parent) of `n` bits.

It reuses the stack layout `hv_HS` and the commands of the HAMILTONIAN CYCLE verifier
(`Pnp/Karp/HamVer.lean`) and the hit check `dcv_hitC` of `Pnp/Karp/DegTreeVer.lean`.
Stack `2` (`P`) first holds `kr` (for the count check `K ≤ #Lf`), then `Lf`; stack `8` (`Z`)
is empty during the first step and `Lf` afterwards.

Per step (`mlv_body`): read `A` (parked in `Q`) and `D` (in `Y`), restore `A` to `X`; check that
`D` hits the seen vector `S` (the parent is earlier) and does not hit `Z` (a claimed leaf is
never the parent of `σᵢ`, `i ≥ 2`); check `X` against `S` and add it (`hv_permC`); check the
edge `X`–`Y` (`hv_edgeC`); set `Z := Lf`.  At the end (`mlv_fin`): if no step was run
(`n = 1`), `Lf` must be empty of `true` bits.
-/

namespace Pnp.Karp.MaxLeaf

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.SubsetSum Pnp.Karp.DegTree

/-! ## The count check `|P| ≤ #true(Y)` -/

def mlv_cb : Cmd := .pop 12 .brk .skip (.pop 2 .skip .skip .skip)
def mlv_cL : Cmd := .loop mlv_cb

theorem mlv_ex_cL : ∀ (X : Str) (s : hv_HS), s.XC = X →
    ExecLe mlv_cL s.st (.norm {s with XC := [], P := s.P.drop (X.count true)}.st)
      (4 * X.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by simp)
  | false :: X, s, h => by
    have ih := mlv_ex_cL X {s with XC := X} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := X) (by simp [h])
      ((ExecLe.skip _).cast (by simp) le_rfl)) ih).cast ?_ (by simp; omega)
    simp
  | true :: X, s, h => by
    have ih := mlv_ex_cL X {s with XC := X, P := s.P.tail} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := X) (by simp [h])
      (hv_pop3 ((ExecLe.skip _).cast (by simp) le_rfl))) ih).cast ?_ (by simp; omega)
    simp [List.drop_tail]

def mlv_cntC : Cmd := .seq (copyVia 7 12 10) (.seq mlv_cL (.pop 2 .skip (.halt false) (.halt false)))

theorem mlv_ex_cntC (s : hv_HS) (hXC : s.XC = []) (hT : s.T = []) :
    ExecLe mlv_cntC s.st (if s.P.length ≤ s.Y.count true then .norm {s with P := []}.st
      else .halt false) (9 * s.Y.length + 8) := by
  have h1 := hv_ex_copy (a := 7) (b := 12) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st12, hv_u12, hXC, List.append_nil] at h1
  have h2 := mlv_ex_cL s.Y {s with XC := s.Y} rfl
  simp only at h2
  by_cases hc : s.P.length ≤ s.Y.count true
  · rw [if_pos hc]
    have he : s.P.drop (s.Y.count true) = [] := List.drop_eq_nil_of_le hc
    rw [he] at h2
    refine (h1.seq_norm (h2.seq_norm (ExecLe.pop_nil (by simp) (ExecLe.skip _)))).cast ?_
      (by omega)
    congr 1; cases s; simp_all
  · rw [if_neg hc]
    obtain ⟨b, L, hbL⟩ : ∃ b L, s.P.drop (s.Y.count true) = b :: L := by
      rcases hd : s.P.drop (s.Y.count true) with _ | ⟨b, L⟩
      · exact absurd (List.drop_eq_nil_iff.1 hd) hc
      · exact ⟨b, L, rfl⟩
    rw [hbL] at h2
    have h3 : ExecLe (.pop 2 .skip (.halt false) (.halt false))
        {s with XC := [], P := b :: L}.st (.halt false) 2 :=
      ExecLe.pop_cons (b := b) (s := L) (by simp) (by cases b <;> exact ExecLe.halt false _)
    exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by omega)

/-! ## One step -/

def mlv_body : Cmd :=
  .seq hv_takeN (.seq (hv_mvo 7 3) (.seq hv_takeN (.seq (hv_mvo 7 6) (.seq dcv_permC8
    (.seq (hv_mvo 6 7) (.seq (hv_mvo 3 6) (.seq dcv_hitC (.seq hv_permC (.seq hv_edgeC
    (.seq (drain 6) (.seq (drain 7) (.seq (drain 8) (copyVia 2 8 10)))))))))))))

/-- The checks of one step (remaining certificate `R`, seen vector `S`, forbidden parents `Z`):
the parent block `D` is one-hot and misses `Z`, it hits `S`; the vertex block `A` is one-hot and
misses `S`; `A` and `D` are adjacent. -/
def mlv_ok (M : List (List SatSym)) (n : ℕ) (R S Z : Str) : Bool :=
  hv_permOk (hv_tk n (R.drop n)) Z && (dcv_hit (hv_tk n (R.drop n)) S &&
    (hv_permOk (hv_tk n R) S && hv_edgeB M (hv_tk n R) (hv_tk n (R.drop n))))

/-- The invariant of the main loop. -/
structure mlv_Inv (M : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hM : s.M = enc M
  hK : s.K = []
  hT : s.T = []
  hX : s.X = []
  hY : s.Y = []
  hXC : s.XC = []
  hF : s.F = []
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hS : s.S.length = n
  hP : s.P.length = n
  hZ : s.Z.length ≤ n

theorem mlv_if4 (b1 b2 b3 b4 : Bool) (r : Res) :
    (if b1 then (if b2 then (if b3 then (if b4 then r else .halt false)
      else .halt false) else .halt false) else .halt false) =
    (if (b1 && (b2 && (b3 && b4))) then r else .halt false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- Cost of the loop body. -/
def mlv_Tb (n Lm Ts : ℕ) : ℕ := 150 * n + 10 * Lm + 2 * Ts + 150

theorem mlv_ex_body (M : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ M, sep ∉ r)
    (s : hv_HS) (hi : mlv_Inv M n s) :
    ExecLe mlv_body s.st
      (if mlv_ok M n s.R s.S s.Z then
        .norm {s with R := (s.R.drop n).drop n, S := hv_orV (hv_tk n s.R) s.S, Z := s.P}.st
      else .halt false) (mlv_Tb n s.M.length (hv_Tsc n M)) := by
  obtain ⟨hN, hM, hK, hT, hX, hY, hXC, hF, hQ, hCC, hG, hH, hRF, hCT, hS, hP, hZ⟩ := hi
  cases s with
  | mk R0 M0 P0 Q0 N0 I0 X0 Y0 Z0 S0 T0 K0 XC0 F0 H0 RF0 CT0 CC0 G0 => ?_
  simp only at hN hM hK hT hX hY hXC hF hQ hCC hG hH hRF hCT hS hP hZ ⊢
  subst hN hM hK hT hX hY hXC hF hQ hCC hG hH hRF hCT
  set s : hv_HS := ⟨R0, enc M, P0, [], List.replicate n true, I0, [], [], Z0, S0, [], [], [], [],
    [], [], [], [], []⟩ with hs
  set R := s.R
  set A := hv_tk n R
  set R1 := R.drop n
  set D := hv_tk n R1
  have hA : A.length = n := hv_length_tk _ _
  have hD : D.length = n := hv_length_tk _ _
  -- 1. read A
  have h1 := hv_ex_takeN n s rfl rfl rfl rfl
  try simp only at h1
  -- 2. park A in Q
  have h2 := hv_ex_mvo (a := 7) (b := 3) (by decide) (by decide) (by decide)
    {s with R := R1, Y := A}.st rfl
  simp only [hv_u7, hv_st7, hv_u3, hv_st3] at h2
  -- 3. read D
  have h3 := hv_ex_takeN n {s with R := R1, Y := [], Q := A ++ s.Q} rfl rfl rfl rfl
  try simp only at h3
  -- 4. D to X
  have h4 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s with R := R1.drop n, Y := D, Q := A ++ s.Q}.st rfl
  simp only [hv_u6, hv_st6, hv_u7, hv_st7] at h4
  set s4 : hv_HS := {s with R := R1.drop n, Y := [], X := D ++ s.X, Q := A ++ s.Q}
  -- 5. D one-hot, missing Z
  have h5 := dcv_ex_permC8 s4 rfl rfl rfl (by simp [s4, s]; omega)
  -- 6. D to Y, A to X
  have h6 := hv_ex_mvo (a := 6) (b := 7) (by decide) (by decide) (by decide)
    {s4 with Z := hv_orV s4.X s4.Z}.st rfl
  simp only [hv_u6, hv_st6, hv_u7, hv_st7] at h6
  have h7 := hv_ex_mvo (a := 3) (b := 6) (by decide) (by decide) (by decide)
    {s4 with Z := hv_orV s4.X s4.Z, X := [], Y := s4.X ++ s4.Y}.st rfl
  simp only [hv_u6, hv_st6, hv_u3, hv_st3] at h7
  set s7 : hv_HS := {s with R := R1.drop n, X := A, Y := D, Z := hv_orV D Z0}
  -- 8. hit check
  have h8 := dcv_ex_hitC s7 rfl rfl rfl rfl
  -- 9. permutation check
  have h9 := hv_ex_permC s7 rfl rfl rfl (by simp [s7, s]; omega)
  -- 10. edge check
  have h10 := hv_ex_edgeC M n {s7 with S := hv_orV A S0} hsep rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [s7]; omega) (by simp [s7]; omega)
  simp only [s7] at h8 h9 h10
  -- 11. drains, Z := P
  have h11 := hv_ex_drain 6 {s7 with S := hv_orV A S0}.st
  simp only [hv_u6, hv_st6, s7] at h11
  have h12 := hv_ex_drain 7 {s7 with S := hv_orV A S0, X := []}.st
  simp only [hv_u7, hv_st7, s7] at h12
  have h13 := hv_ex_drain 8 {s7 with S := hv_orV A S0, X := [], Y := []}.st
  simp only [hv_u8, hv_st8, s7] at h13
  have h14 := hv_ex_copy (a := 2) (b := 8) (by decide) (by decide) (by decide)
    {s7 with S := hv_orV A S0, X := [], Y := [], Z := []}.st rfl
  simp only [hv_u8, hv_st8, hv_st2, s7, List.append_nil] at h14
  simp only [s4, hs, List.append_nil] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  have e10 := dcv_chk h10 (fun _ => h11.seq_norm (h12.seq_norm (h13.seq_norm h14)))
  have e9 := dcv_chk h9 (fun _ => e10)
  have e8 := dcv_chk h8 (fun _ => e9)
  have e5 := dcv_chk h5 (fun _ => h6.seq_norm (h7.seq_norm e8))
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm e5)))).cast ?_ ?_
  · rw [mlv_if4]; rfl
  · simp only [mlv_Tb, hA, hD, hS, hP, hv_length_orV] at *
    omega

/-! ## The main loop -/

def mlv_fzL : Cmd := .loop (.pop 2 .brk .skip (.halt false))
def mlv_fin : Cmd := .pop 8 (.seq mlv_fzL (.halt true)) (.halt true) (.halt true)
def mlv_mainL : Cmd := .loop (.pop 5 mlv_fin mlv_body mlv_body)

theorem mlv_ex_fzL : ∀ (P : Str) (s : hv_HS), s.P = P →
    ExecLe mlv_fzL s.st (if hv_anyT P then .halt false else .norm {s with P := []}.st)
      (2 * P.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by simp only [hv_anyT]; congr 1; cases s; simp_all) (by simp)
  | false :: P, s, h => by
    have ih := mlv_ex_fzL P {s with P := P} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := P) (by simp [h])
      ((ExecLe.skip _).cast (by simp) le_rfl)) ih).cast ?_ (by simp; omega)
    simp [hv_anyT]
  | true :: P, s, h => (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := P) (by simp [h])
      (ExecLe.halt false _))).cast (by simp [hv_anyT]) (by simp)

/-- The final check: if no step was run (`Z` empty), no claimed leaf. -/
def mlv_finB : Str → Str → Bool
  | [], P => !hv_anyT P
  | _ :: _, _ => true

theorem mlv_ex_fin (s : hv_HS) :
    ExecLe mlv_fin s.st (.halt (mlv_finB s.Z s.P)) (2 * s.P.length + 4) := by
  rcases hZ : s.Z with _ | ⟨b, Z'⟩
  · have h := mlv_ex_fzL s.P s rfl
    have hc : ExecLe (.seq mlv_fzL (.halt true)) s.st (.halt (mlv_finB [] s.P))
        (2 * s.P.length + 3) := by
      cases ha : hv_anyT s.P
      · rw [ha] at h
        simp only [Bool.false_eq_true, if_false] at h
        exact (h.seq_norm (ExecLe.halt true _)).cast (by simp [mlv_finB, ha]) (by omega)
      · rw [ha] at h
        simp only [if_true] at h
        exact (ExecLe.seq_halt h).cast (by simp [mlv_finB, ha]) (by omega)
    exact (ExecLe.pop_nil (by simpa using hZ) hc).cast rfl (by omega)
  · exact (ExecLe.pop_same (by simpa using hZ) (ExecLe.halt true _)).cast
      (by simp [mlv_finB]) (by omega)

/-- What the main loop computes (`k`: the remaining iterations). -/
def mlv_mainF (M : List (List SatSym)) (n : ℕ) (Lf : Str) : ℕ → Str → Str → Str → Bool
  | 0, _, _, Z => mlv_finB Z Lf
  | k + 1, R, S, Z => mlv_ok M n R S Z &&
      mlv_mainF M n Lf k ((R.drop n).drop n) (hv_orV (hv_tk n R) S) Lf

theorem mlv_ex_mainL (M : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ M, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), mlv_Inv M n s → s.I = List.replicate k true →
    ExecLe mlv_mainL s.st (.halt (mlv_mainF M n s.P k s.R s.S s.Z))
      ((k + 1) * (mlv_Tb n s.M.length (hv_Tsc n M) + 1) + 2 * n + 10)
  | 0, s, hi, hI => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) (mlv_ex_fin s))).cast
      rfl ?_
    have := hi.hP
    omega
  | k + 1, s, hi, hI => by
    have hb := mlv_ex_body M n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [mlv_mainF]
    by_cases hc : mlv_ok M n s.R s.S s.Z = true
    · rw [if_pos hc] at hb
      have hi' : mlv_Inv M n {s with I := List.replicate k true, R := (s.R.drop n).drop n, S := hv_orV (hv_tk n s.R) s.S, Z := s.P} := by
        obtain ⟨⟩ := hi
        constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := mlv_ex_mainL M n hsep k _ hi' rfl
      simp only at ih
      rw [hc, Bool.true_and]
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast rfl ?_
      simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      rw [Bool.eq_false_iff.mpr hc, Bool.false_and]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

/-! ## The whole verifier -/

def mlv_pre : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq hv_takeN (.seq mlv_cntC (.seq (hv_mvo 7 2)
    (.seq pv2_chk0 (.seq hv_initI (.seq hv_initS (.seq hv_takeN (.seq (hv_mvo 7 6)
    (.seq hv_permC (drain 6)))))))))))

def mlv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq tv_frL (.seq (move 10 2)
    (.seq mlv_pre mlv_mainL)))))

/-- The answer of the verifier on the graph `M`, `K = |kr|` and the certificate `y`. -/
def mlv_res (M : List (List SatSym)) (K : ℕ) (y : Str) : Bool :=
  decide (K ≤ (hv_tk M.length y).count true) &&
    (decide (M.length = 0) ||
      (hv_permOk (hv_tk M.length (y.drop M.length)) (List.replicate M.length false) &&
        mlv_mainF M M.length (hv_tk M.length y) (M.length - 1)
          ((y.drop M.length).drop M.length)
          (hv_orV (hv_tk M.length (y.drop M.length)) (List.replicate M.length false)) []))

/-- The answer of the verifier on `(w, y)`. -/
def mlv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: M => mlv_res M kr.length y

theorem mlv_ex_run (M : List (List SatSym)) (Kb y : Str) (hsep : ∀ r ∈ M, sep ∉ r) :
    ExecLe (.seq mlv_pre mlv_mainL) {hv_s0 y (enc M) with P := Kb}.st
      (.halt (mlv_res M Kb.length y))
      (10 * (enc M).length + 100 * M.length + 100 +
        M.length * (mlv_Tb M.length (enc M).length (hv_Tsc M.length M) + 1)) := by
  set n := M.length
  set s0 : hv_HS := {hv_s0 y (enc M) with P := Kb}
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s0] at h1
  have h2 := hv_ex_cntL (M.flatMap (· ++ [sep])) {s0 with Q := enc M} (by simp [enc])
  rw [hv_count_sep M hsep] at h2
  simp only [List.append_nil, s0] at h2
  set s2 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have hlen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  have h3 := hv_ex_takeN n s2 rfl rfl rfl rfl
  set Lf := hv_tk n y
  have hLf : Lf.length = n := hv_length_tk _ _
  have h4 := mlv_ex_cntC {s2 with R := y.drop n, Y := Lf} rfl rfl
  simp only at h4
  by_cases hc : Kb.length ≤ Lf.count true
  · rw [if_pos hc] at h4
    have h5 := hv_ex_mvo (a := 7) (b := 2) (by decide) (by decide) (by decide)
      {s2 with R := y.drop n, Y := Lf, P := []}.st rfl
    simp only [hv_st7, hv_st2, hv_u7, hv_u2, List.append_nil] at h5
    set s5 : hv_HS := {s2 with R := y.drop n, Y := [], P := Lf}
    have h6 := pv2_ex_chk0 n s5 rfl
    by_cases hn : n = 0
    · rw [if_pos hn] at h6
      refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
        (ExecLe.seq_halt h6))))))).cast ?_ ?_
      · simp only [mlv_res]; rw [decide_eq_true hc]; simp [n, hn]
      · simp [hLf]; omega
    · rw [if_neg hn] at h6
      have h7 := hv_ex_initI n s5 rfl rfl rfl
      have h8 := hv_ex_initS n {s5 with I := List.replicate (n - 1) true} rfl rfl rfl
      simp only at h8
      have h9 := hv_ex_takeN n
        {s5 with I := List.replicate (n - 1) true, S := List.replicate n false ++ []} rfl rfl rfl rfl
      simp only at h9
      have h10 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
        {s5 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := (y.drop n).drop n, Y := hv_tk n (y.drop n)}.st rfl
      simp only [hv_st7, hv_st6, hv_u7, hv_u6] at h10
      set s10 : hv_HS := {s5 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := (y.drop n).drop n, Y := [], X := hv_tk n (y.drop n) ++ []}
      have h11 := hv_ex_permC s10 rfl rfl rfl (by simp [s10, hv_length_tk])
      have h12 := hv_ex_drain 6 {s10 with S := hv_orV s10.X s10.S}.st
      simp only [hv_u6, hv_st6] at h12
      have hi : mlv_Inv M n {s10 with S := hv_orV s10.X s10.S, X := []} := by
        constructor <;> simp [s10, s5, s2, s0, hv_length_tk, hv_length_orV, hLf]
      have h13 := mlv_ex_mainL M n hsep (n - 1) _ hi rfl
      simp only [s10, s5, s2, s0, List.append_nil] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      rw [show (n - 1 + 1) = n by omega] at h13
      have e := dcv_chk h11 (fun _ => h12)
      have ep := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
        (h6.seq_norm (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm e)))))))))
      refine (dcv_chk ep (fun _ => h13)).cast ?_ ?_
      · simp only [mlv_res]; rw [decide_eq_true hc]
        cases hb : hv_permOk (hv_tk n (y.drop n)) (List.replicate n false) <;> simp [n, hn, Lf]
      · simp [hv_length_tk]
        omega
  · rw [if_neg hc] at h4
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4))))).cast ?_ ?_
    · simp only [mlv_res]; rw [decide_eq_false hc]; rfl
    · simp [hLf]; omega

/-- Time bound of the verifier. -/
def mlv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 3

theorem mlv_bound (L W t n S b : ℕ) (h1 : b + S + (n + 1) = t) (h2 : t ≤ W) (h3 : 2 * W ≤ L) :
    3 * L + 4 + (4 * W + 6 + (2 * (2 * t) + 2 + (3 * b + 3 + (2 * b + 2 +
      (10 * (2 * (S + n)) + 100 * n + 100 +
        n * (150 * n + 10 * (2 * (S + n)) +
          2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 150 + 1)))))) ≤ mlv_Tver L := by
  have hn : n ≤ L := by omega
  have hS : S ≤ L := by omega
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hX : 150 * n + 10 * (2 * (S + n)) +
      2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 150 + 1 ≤
      74 * (L * L) + 300 * L + 217 := by nlinarith
  have hY := Nat.mul_le_mul hn hX
  unfold mlv_Tver
  nlinarith

theorem mlv_exec_ver (z : Str) :
    ExecLe mlv_ver (init [z]).stk (.halt (mlv_vres (dec z).1 (dec z).2)) (mlv_Tver z.length) := by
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
  unfold mlv_vres mlv_ver
  rcases hcw : clauses w with _ | ⟨kr, M⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq tv_frL (.seq (move 10 2) (.seq mlv_pre mlv_mainL)))
        (hv_s0 y (enc [])).st (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)).cast
        rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    have : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    simp only [htl, mlv_Tver]; omega
  · rw [hcw] at hsum hsep hpre hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hF := tv_ex_fr (enc M) kr (hv_s0 y (enc (kr :: M))) (hsep kr (by simp))
      (by simp [enc_cons])
    simp only [List.append_nil] at hF
    have hM2 := exec_move (a := 10) (b := 2) (by decide) _
      {hv_s0 y (enc (kr :: M)) with M := enc M, T := (sv_bits kr).reverse}.st rfl
    simp only [hv_u10, hv_u2, hv_st10, hv_st2, List.reverse_reverse, List.append_nil] at hM2
    have hR := mlv_ex_run M (sv_bits kr) y (fun r hr => hsep r (by simp [hr]))
    have hKl : (sv_bits kr).length = kr.length := by simp [sv_bits]
    rw [hKl] at hR
    refine (hpre _ _ _ (hF.seq_norm ((ExecLe.of hM2).seq_norm hR))).cast rfl ?_
    have hen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    rw [hv_Tsc_eq]
    simp only [mlv_Tb, htl, hen, sv_bits, List.length_map, List.length_reverse]
    have hb := mlv_bound z.length w.length (trunc w).length M.length (M.map List.length).sum
      kr.length (by omega) hw (by omega)
    exact hb

theorem mlv_Tver_le (n : ℕ) : mlv_Tver n ≤ tb 13 n := by
  unfold mlv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 13 = (n + 2) ^ 10 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.MaxLeaf
