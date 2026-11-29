import Pnp.Karp.RPPVerB
import Pnp.Karp.HamCompVerB

/-!
# RURAL POSTMAN ∈ NP: the verifier, part C (the whole program)

`rv_ver`: parse (`phaseA`, `trimC 2`, `move 2 1`), read the first row `br` as the unary budget
(`hcx_kL` of `Pnp/Karp/HamCompVerA.lean`, then `move 2 5`), count the remaining rows (`n`),
rewrite the diagonal (`rv_diag`), read `B_0` into `X` and its copy `Z`, and run the main loop
`rv_mainL`.  `rv_exec_ver`: it halts with `rv_vres (dec z).1 (dec z).2` within `rv_Tver |z|`
steps.
-/

namespace Pnp.Karp.RPP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.HamComp

def rv_pre : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq rv_diag (.seq hv_takeN (.seq (copyVia 7 8 10)
    (hv_mvo 7 6)))))

def rv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq hcx_kL (.seq (move 2 5)
    (.seq rv_pre rv_mainL)))))

/-- The answer of the verifier on the matrix rows `M`, budget `B` and certificate `y`. -/
def rv_res (M : List (List SatSym)) (B : ℕ) (y : Str) : Bool :=
  rv_mainF M.length (hv_tk M.length y) B (y.drop M.length) (hv_tk M.length y) []
    (rv_dgF M.length [true] M)

/-- The answer of the verifier on `(w, y)`. -/
def rv_vres (w : List SatSym) (y : Str) : Bool :=
  rv_res (clauses w).tail ((clauses w).headD []).length y

theorem rv_ex_run (rows : List (List SatSym)) (y : Str) (Lr B : ℕ) (hy : y.length ≤ Lr)
    (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq (move 2 5) (.seq rv_pre rv_mainL)) (hcx_s0 y (enc rows) B).st
      (.halt (rv_res rows B y))
      (2 * B + 2 + 5 * (enc rows).length + 4 + (3 * (enc rows).length + 2) +
        (rows.length * (2 * (enc rows).length + 19 * (rows.length + 1) +
          hv_Tsc (rows.length + 1) rows + 31) + 9 * rows.length + 20) +
        (10 * rows.length + 8) + (5 * rows.length + 4) + (4 * rows.length + 4) +
        (B * (rv_Tb rows.length (enc rows).length (hv_Tsc rows.length rows) + 3) + 2 * Lr +
          rv_Tb rows.length (enc rows).length (hv_Tsc rows.length rows) +
          5 * (enc rows).length + 46 * rows.length + hv_Tsc rows.length rows + 53)) := by
  set n := rows.length
  set e := (enc rows).length
  have h0 := exec_move (a := 2) (b := 5) (by decide) _ (hcx_s0 y (enc rows) B).st rfl
  simp only [hv_u2, hv_u5, hv_st2, hv_st5, List.append_nil, List.reverse_replicate] at h0
  set s0 : hv_HS := ⟨y, enc rows, [], [], [], List.replicate B true, [], [], [], [], [], [], [],
    [], [], [], [], [], []⟩
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s0] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {s0 with Q := enc rows} (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil, s0] at h2
  have hlen : e = 2 * ((rows.map List.length).sum + rows.length) := by
    simp only [e, enc, length_flatMap_ic]; rw [sum_length_le]
  have hfl : (rows.flatMap (· ++ [sep])).length = (rows.map List.length).sum + rows.length :=
    (sum_length_le rows).symm
  set s2 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h3 := rv_ex_diag n e (hv_Tsc (n + 1) rows) s2 rows hsep rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
  set W0 := rv_dgF n [true] rows
  have h4 := hv_ex_takeN n {s2 with M := enc W0} rfl rfl rfl rfl
  simp only at h4
  have h5 := hv_ex_copy (a := 7) (b := 8) (by decide) (by decide) (by decide)
    {s2 with M := enc W0, R := y.drop n, Y := hv_tk n y}.st rfl
  simp only [hv_st7, hv_st8, hv_u8] at h5
  have h6 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s2 with M := enc W0, R := y.drop n, Y := hv_tk n y, Z := hv_tk n y ++ []}.st rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6] at h6
  set s7 : hv_HS := {s2 with M := enc W0, R := y.drop n, Y := [], Z := hv_tk n y ++ [],
                             X := hv_tk n y ++ []}
  have hi : rv_Inv n s7 := by constructor <;> simp [s7, s2, s0, hv_length_tk]
  have h7 := rv_ex_mainL n e (hv_Tsc n rows) Lr B s7 W0 hi (rv_dgF_sep _ _ _ hsep) rfl
    (rv_dgF_len _ _ _) (rv_dgF_Tsc _ _ _ _) rfl (by simp [s7]; omega)
    (by simp [s7, hv_length_tk])
  refine ((ExecLe.of h0).seq_norm (ExecLe.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm
    (h4.seq_norm (h5.seq_norm h6))))) h7)).cast (by simp [rv_res, s7, s2, s0, n, W0]) ?_
  simp [hv_length_tk, s0, s2]
  omega

/-- Time bound of the verifier. -/
def rv_Tver (L : ℕ) : ℕ := 3000 * (L + 2) ^ 3

theorem rv_bound (L n B e S Lr : ℕ) (hn : n ≤ L) (hB : B ≤ L) (he : e ≤ 2 * L) (hS : S ≤ L)
    (hLr : Lr ≤ L) :
    (3 * L + 4) + (4 * L + 6) + (2 * (2 * L) + 2) + (3 * (2 * L) + 3) +
      (2 * B + 2 + 5 * e + 4 + (3 * e + 2) +
        (n * (2 * e + 19 * (n + 1) + (10 * S + n * (7 * (n + 1) + 20) + 2 * (n + 1) + 8) + 31) +
          9 * n + 20) + (10 * n + 8) + (5 * n + 4) + (4 * n + 4) +
        (B * (rv_Tb n e (10 * S + n * (7 * n + 20) + 2 * n + 8) + 3) + 2 * Lr +
          rv_Tb n e (10 * S + n * (7 * n + 20) + 2 * n + 8) +
          5 * e + 46 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 53)) ≤ rv_Tver L := by
  unfold rv_Tb rv_Tver
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hT1 : n * (7 * (n + 1) + 20) ≤ 7 * (L * L) + 27 * L := by nlinarith
  have hT2 : n * (7 * n + 20) ≤ 7 * (L * L) + 20 * L := by nlinarith
  have hX : 80 * n + 4 * e + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 100 + 3 ≤
      14 * (L * L) + 152 * L + 119 := by nlinarith
  have hY := Nat.mul_le_mul hB hX
  have hD : 2 * e + 19 * (n + 1) + (10 * S + n * (7 * (n + 1) + 20) + 2 * (n + 1) + 8) + 31 ≤
      7 * (L * L) + 62 * L + 60 := by nlinarith
  have hZ := Nat.mul_le_mul hn hD
  nlinarith

theorem rv_exec_ver (z : Str) :
    ExecLe rv_ver (init [z]).stk (.halt (rv_vres (dec z).1 (dec z).2)) (rv_Tver z.length) := by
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
  have hsep := sep_not_mem_clauses w
  have hsep' : ∀ r ∈ (clauses w).tail, sep ∉ r :=
    fun r hr => hsep r (List.mem_of_mem_tail hr)
  have hK := hcx_ex_kL_rows y (clauses w) hsep
  have hR := rv_ex_run (clauses w).tail y z.length ((clauses w).headD []).length (by omega)
    hsep'
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  set M := (clauses w).tail
  have hsumM : (M.map List.length).sum + M.length ≤ (trunc w).length := by
    rw [← hsum]
    rcases hc : clauses w with _ | ⟨r, M'⟩
    · simp [M, hc]
    · simp [M, hc]; omega
  have hB : ((clauses w).headD []).length ≤ (trunc w).length := by
    rw [← hsum]
    rcases hc : clauses w with _ | ⟨r, M'⟩
    · simp
    · simp; omega
  have henM : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hK.seq_norm hR)))).cast rfl ?_
  simp only [hv_Tsc_eq, htl, hen]
  have hb := rv_bound z.length M.length ((clauses w).headD []).length (enc M).length
    (M.map List.length).sum z.length (by omega) (by omega) (by omega) (by omega) le_rfl
  omega

theorem rv_Tver_le (n : ℕ) : rv_Tver n ≤ tb 15 n := by
  unfold rv_Tver tb
  have h8 : 2 ^ 12 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
  have e : (n + 2) ^ 15 = (n + 2) ^ 12 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 3000 ≤ (n + 2) ^ 12 := le_trans (by norm_num) h8
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.RPP
