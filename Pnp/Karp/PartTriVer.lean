import Pnp.Karp.PartTri
import Pnp.Karp.HamVer

/-!
# PARTITION INTO TRIANGLES ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(`Pnp/Karp/PartTri.lean`) and a certificate `y`.  With `n = |clauses w|`, the certificate is
read, as for HAMILTONIAN CYCLE (`Pnp/Karp/HamVer.lean`), as `n` blocks of `n` bits; block `i`
should be the one-hot vector of the `i`-th vertex `σᵢ` of an ordering of the vertices, and the
triangles are the consecutive triples `σ₃ₜ, σ₃ₜ₊₁, σ₃ₜ₊₂`.

The stack layout is the record `hv_HS` of the HAMILTONIAN CYCLE verifier; the counter `I` holds
`n` (unary).  Program (`ptv_ver`):
1. parse (`phaseA`, `trimC 2`, `move 2 1`); count the rows (`hv_cntL`); `S := false^n`;
   `I := n` (`ptv_pre`);
2. `ptv_mainL`: while `I ≠ []`, pop three marks of `I` (reject if there are fewer) and check one
   triple (`ptv_tri`): read the blocks `a`, `b`, `c` and check, with the step `hv_body` of the
   HAMILTONIAN CYCLE verifier, that each has exactly one `true` bit at a fresh position and that
   the pairs `a b`, `b c`, `c a` are edges; accept when `I = []`.

`ptv_exec_ver`: the program halts with `ptv_res (dec z).1 (dec z).2` within `ptv_Tver |z|` steps.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PartTri

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham
  Pnp.Karp.Clique

/-! ## Semantics -/

/-- The union of the blocks `a`, `b`, `c` of a triple with the seen vector `S`. -/
def ptv_S3 (n : ℕ) (R S : Str) : Str :=
  hv_orV (hv_tk n ((R.drop n).drop n)) (hv_orV (hv_tk n (R.drop n)) (hv_orV (hv_tk n R) S))

/-- The checks of one triple. -/
def ptv_triOk (rows : List (List SatSym)) (n : ℕ) (R S : Str) : Bool :=
  (hv_permOk (hv_tk n R) S && hv_edgeB rows (hv_tk n R) (hv_tk n (R.drop n))) &&
  (hv_permOk (hv_tk n (R.drop n)) (hv_orV (hv_tk n R) S) &&
    hv_edgeB rows (hv_tk n (R.drop n)) (hv_tk n ((R.drop n).drop n))) &&
  (hv_permOk (hv_tk n ((R.drop n).drop n)) (hv_orV (hv_tk n (R.drop n)) (hv_orV (hv_tk n R) S)) &&
    hv_edgeB rows (hv_tk n ((R.drop n).drop n)) (hv_tk n R))

/-- What the main loop computes (`m`: the counter). -/
def ptv_mainF (rows : List (List SatSym)) (n : ℕ) : ℕ → Str → Str → Bool
  | 0, _, _ => true
  | 1, _, _ => false
  | 2, _, _ => false
  | m + 3, R, S => ptv_triOk rows n R S && ptv_mainF rows n m (((R.drop n).drop n).drop n)
      (ptv_S3 n R S)

/-- The answer of the verifier on `(w, y)`. -/
def ptv_res (w : List SatSym) (y : Str) : Bool :=
  ptv_mainF (clauses w) (clauses w).length (clauses w).length y
    (List.replicate (clauses w).length false)

theorem ptv_tk_app : ∀ (L rest : Str) (k : ℕ), L.length = k → hv_tk k (L ++ rest) = L
  | [], _, k, h => by subst h; rfl
  | b :: L, rest, k, h => by
    subst h; simp [hv_tk, ptv_tk_app L rest L.length rfl]

/-! ## One triple -/

/-- The invariant of the main loop (apart from `R`, `I`, `S`). -/
structure ptv_Inv (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hM : s.M = Clique.enc rows
  hK : s.K = []
  hT : s.T = []
  hY : s.Y = []
  hXC : s.XC = []
  hF : s.F = []
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hX : s.X = []
  hZ : s.Z = []
  hS : s.S.length = n

def ptv_tri : Cmd :=
  .seq hv_takeN (.seq (hv_mvo 7 6) (.seq (copyVia 6 8 10) (.seq hv_body (.seq hv_body
    (.seq (hv_mvo 8 0) (.seq hv_body (drain 6)))))))

/-- Cost of one triple. -/
def ptv_Ttri (n Lm Ts : ℕ) : ℕ := 3 * hv_Tb n Lm Ts + 40 * n + 40

theorem ptv_ex_tri (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : ptv_Inv rows n s) :
    ExecLe ptv_tri s.st
      (if ptv_triOk rows n s.R s.S then
        .norm {s with R := ((s.R.drop n).drop n).drop n, S := ptv_S3 n s.R s.S}.st
      else .halt false) (ptv_Ttri n s.M.length (hv_Tsc n rows)) := by
  set a := hv_tk n s.R with ha
  set R1 := s.R.drop n with hR1
  set b := hv_tk n R1 with hb
  set R2 := R1.drop n with hR2
  set c := hv_tk n R2 with hc
  set R3 := R2.drop n with hR3
  set S1 := hv_orV a s.S with hS1
  set S2 := hv_orV b S1 with hS2
  have hla : a.length = n := hv_length_tk _ _
  have hlb : b.length = n := hv_length_tk _ _
  have hlc : c.length = n := hv_length_tk _ _
  have h1 := hv_ex_takeN n s hi.hN hi.hK hi.hT hi.hY
  have h2 : ExecLe (hv_mvo 7 6) {s with R := R1, Y := a}.st (.norm {s with R := R1, X := a}.st)
      (4 * n + 4) := by
    refine (hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide) _
      (by simpa using hi.hT)).cast ?_ (by simp [hla])
    simp only [hv_u7, hv_st7, hv_st6, hv_u6]
    congr 1; have := hi.hX; have := hi.hY; cases s; simp_all
  have h3 : ExecLe (copyVia 6 8 10) {s with R := R1, X := a}.st
      (.norm {s with R := R1, X := a, Z := a}.st) (5 * n + 4) := by
    refine (hv_ex_copy (a := 6) (b := 8) (by decide) (by decide) (by decide) _
      (by simpa using hi.hT)).cast ?_ (by simp [hla])
    simp only [hv_u8, hv_st8, hv_st6]
    congr 1; have := hi.hZ; cases s; simp_all
  have hi3 : hv_Inv rows n {s with R := R1, X := a, Z := a} := by
    obtain ⟨⟩ := hi; constructor <;> simp_all
  have h4 := hv_ex_body rows n hsep _ hi3
  simp only at h4
  have hi4 : hv_Inv rows n {s with R := R2, X := b, Z := a, S := S1} := by
    obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_orV]
  have h5 := hv_ex_body rows n hsep _ hi4
  simp only at h5
  have h6 : ExecLe (hv_mvo 8 0) {s with R := R3, X := c, Z := a, S := S2}.st
      (.norm {s with R := a ++ R3, X := c, S := S2}.st) (4 * n + 4) := by
    refine (hv_ex_mvo (a := 8) (b := 0) (by decide) (by decide) (by decide) _
      (by simpa using hi.hT)).cast ?_ (by simp [hla])
    simp only [hv_u8, hv_st8, hv_st0, hv_u0]
    congr 1; have := hi.hZ; cases s; simp_all
  have hi6 : hv_Inv rows n {s with R := a ++ R3, X := c, S := S2} := by
    obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_orV]
  have h7 := hv_ex_body rows n hsep _ hi6
  simp only [ptv_tk_app a R3 n hla, List.drop_left' hla] at h7
  have h8 : ExecLe (drain 6) {s with R := R3, X := a, S := hv_orV c S2}.st
      (.norm {s with R := R3, S := ptv_S3 n s.R s.S}.st) (2 * n + 2) := by
    refine (hv_ex_drain 6 _).cast ?_ (by simp [hla])
    simp only [hv_u6]
    congr 1; have := hi.hX; cases s; simp_all [ptv_S3]
  have hT : 10 * n + 8 + (4 * n + 4 + (5 * n + 4 + (hv_Tb n s.M.length (hv_Tsc n rows) +
      (hv_Tb n s.M.length (hv_Tsc n rows) + (4 * n + 4 + (hv_Tb n s.M.length (hv_Tsc n rows) +
        (2 * n + 2))))))) ≤ ptv_Ttri n s.M.length (hv_Tsc n rows) := by
    unfold ptv_Ttri; omega
  have eok : ptv_triOk rows n s.R s.S = ((hv_permOk a s.S && hv_edgeB rows a b) &&
      (hv_permOk b S1 && hv_edgeB rows b c) && (hv_permOk c S2 && hv_edgeB rows c a)) := rfl
  unfold ptv_tri
  rw [eok]
  by_cases c1 : (hv_permOk a s.S && hv_edgeB rows a b) = true
  · rw [if_pos c1] at h4
    by_cases c2 : (hv_permOk b S1 && hv_edgeB rows b c) = true
    · rw [if_pos c2] at h5
      by_cases c3 : (hv_permOk c S2 && hv_edgeB rows c a) = true
      · rw [if_pos c3] at h7
        simp only [c1, c2, c3, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, if_true, Bool.false_eq_true, if_false]
        exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
          (h6.seq_norm (h7.seq_norm h8))))))).cast rfl hT
      · rw [if_neg c3] at h7
        simp only [c1, c2, Bool.eq_false_iff.mpr c3, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, if_true, Bool.false_eq_true, if_false]
        exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
          (h6.seq_norm (ExecLe.seq_halt h7))))))).cast (by simp) (by omega)
    · rw [if_neg c2] at h5
      simp only [c1, Bool.eq_false_iff.mpr c2, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, if_true, Bool.false_eq_true, if_false]
      exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (ExecLe.seq_halt h5))))).cast
        (by simp) (by omega)
  · rw [if_neg c1] at h4
    simp only [Bool.eq_false_iff.mpr c1, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, if_true, Bool.false_eq_true, if_false]
    exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).cast (by simp) (by omega)

/-! ## The main loop -/

def ptv_p : Cmd := .pop 5 (.halt false) .skip .skip

def ptv_T : Cmd := .seq ptv_p (.seq ptv_p ptv_tri)

def ptv_mainL : Cmd := .loop (.pop 5 (.halt true) ptv_T ptv_T)

theorem ptv_ex_mainL (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (m : ℕ) (s : hv_HS), ptv_Inv rows n s → s.I = List.replicate m true →
    ExecLe ptv_mainL s.st (.halt (ptv_mainF rows n m s.R s.S))
      ((m + 1) * (ptv_Ttri n s.M.length (hv_Tsc n rows) + 5))
  | 0, s, hi, hI => (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI)
      (ExecLe.halt true _))).cast (by simp [ptv_mainF]) (by nlinarith)
  | 1, s, hi, hI => by
    refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := []) (by simpa using hI)
      (ExecLe.seq_halt (ExecLe.pop_nil (by simp) (ExecLe.halt false _))))).cast
      (by simp [ptv_mainF]) (by nlinarith)
  | 2, s, hi, hI => by
    refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := [true]) (by simpa using hI)
      ((ExecLe.pop_cons (b := true) (s := []) (by simp)
        ((ExecLe.skip _).cast rfl le_rfl)).seq_norm
      (ExecLe.seq_halt (ExecLe.pop_nil (by simp) (ExecLe.halt false _)))))).cast
      (by simp [ptv_mainF]) (by nlinarith)
  | m + 3, s, hi, hI => by
    set s' : hv_HS := {s with I := List.replicate m true}
    have hi' : ptv_Inv rows n s' := by obtain ⟨⟩ := hi; constructor <;> assumption
    have ht := ptv_ex_tri rows n hsep s' hi'
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe ptv_tri s'.st r T →
        ExecLe (.pop 5 (.halt true) ptv_T ptv_T) s.st r (T + 5) := by
      intro r T h
      have e1 : update s.st 5 (List.replicate (m + 2) true) =
          {s with I := List.replicate (m + 2) true}.st := hv_u5 _ _
      have hp1 : ExecLe ptv_p {s with I := List.replicate (m + 2) true}.st
          (.norm {s with I := List.replicate (m + 1) true}.st) 2 :=
        (ExecLe.pop_cons (b := true) (s := List.replicate (m + 1) true)
          (by simp [List.replicate_succ]) ((ExecLe.skip _).cast (by simp) le_rfl))
      have hp2 : ExecLe ptv_p {s with I := List.replicate (m + 1) true}.st
          (.norm s'.st) 2 :=
        (ExecLe.pop_cons (b := true) (s := List.replicate m true)
          (by simp [List.replicate_succ]) ((ExecLe.skip _).cast (by simp [s']) le_rfl))
      have hT' : ExecLe ptv_T {s with I := List.replicate (m + 2) true}.st r (2 + (2 + T)) :=
        hp1.seq_norm (hp2.seq_norm h)
      refine (ExecLe.pop_cons (T := 2 + (2 + T)) (b := true) (s := List.replicate (m + 2) true)
        (by simp [hI, List.replicate_succ]) ?_).cast rfl (by omega)
      simp only [if_true, e1]
      exact hT'
    simp only [ptv_mainF]
    by_cases hc : ptv_triOk rows n s.R s.S = true
    · rw [if_pos hc] at ht
      have hi2 : ptv_Inv rows n {s' with R := ((s.R.drop n).drop n).drop n, S := ptv_S3 n s.R s.S} := by
        obtain ⟨⟩ := hi; constructor <;> simp_all [ptv_S3, hv_length_orV, hv_length_tk, s']
      have ih := ptv_ex_mainL rows n hsep m _ hi2 rfl
      rw [hc, Bool.true_and]
      refine (ExecLe.loop_norm (hpre _ _ ht) ih).cast rfl ?_
      simp only [s']; nlinarith
    · rw [if_neg hc] at ht
      rw [Bool.eq_false_iff.mpr hc, Bool.false_and]
      exact (ExecLe.loop_halt (hpre _ _ ht)).cast rfl (by simp only [s']; nlinarith)

/-! ## The whole verifier -/

def ptv_pre : Cmd := .seq (copyVia 1 3 10) (.seq hv_cntL (.seq hv_initS (copyVia 4 5 10)))

def ptv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq ptv_pre ptv_mainL)))

theorem ptv_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq ptv_pre ptv_mainL) (hv_s0 y (Clique.enc rows)).st
      (.halt (ptv_mainF rows rows.length rows.length y (List.replicate rows.length false)))
      (5 * (Clique.enc rows).length + 3 * (rows.flatMap (· ++ [sep])).length + 12 * rows.length
        + 20 + (rows.length + 1) * (ptv_Ttri rows.length (Clique.enc rows).length
          (hv_Tsc rows.length rows) + 5)) := by
  set n := rows.length
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 y (Clique.enc rows)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 y (Clique.enc rows) with
    Q := Clique.enc rows} (by simp [Clique.enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  set s2 : hv_HS := {hv_s0 y (Clique.enc rows) with Q := [], N := List.replicate n true}
  have h3 := hv_ex_initS n s2 rfl rfl rfl
  have h4 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s2 with S := List.replicate n false ++ s2.S}.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h4
  set s4 : hv_HS := {s2 with S := List.replicate n false ++ s2.S, I := s2.N ++ s2.I}
  have hi : ptv_Inv rows n s4 := by constructor <;> simp [s4, s2]
  have h5 := ptv_ex_mainL rows n hsep n s4 hi (by simp [s4, s2])
  simp only [s4, s2, List.append_nil] at h3 h4 h5
  refine (ExecLe.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))) h5).cast rfl ?_
  simp
  omega

/-- Time bound of the verifier. -/
def ptv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 3

theorem ptv_exec_ver (z : Str) :
    ExecLe ptv_ver (init [z]).stk (.halt (ptv_res (dec z).1 (dec z).2)) (ptv_Tver z.length) := by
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
      (hv_s0 y (Clique.enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, Clique.enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hR := ptv_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (Clique.enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [Clique.enc, trunc, length_flatMap_ic]
  have htr : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := by
    simp only [trunc]
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [hv_Tsc_eq]
  simp only [ptv_Ttri, hv_Tb, htl, hen, htr]
  set L := z.length
  set n := (clauses w).length
  set t := (trunc w).length
  set S := ((clauses w).map List.length).sum
  have hn : n ≤ L := by omega
  have ht : t ≤ L := by omega
  have hS : S ≤ L := by omega
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hX : 3 * (80 * n + 10 * (2 * t) + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80) +
      40 * n + 40 + 5 ≤ 42 * (L * L) + 600 * L + 400 := by nlinarith
  have hY := Nat.mul_le_mul (show n + 1 ≤ L + 1 by omega) hX
  unfold ptv_Tver
  nlinarith

theorem ptv_Tver_le (n : ℕ) : ptv_Tver n ≤ tb 13 n := by
  unfold ptv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 13 = (n + 2) ^ 10 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.PartTri
