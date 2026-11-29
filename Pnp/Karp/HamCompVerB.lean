import Pnp.Karp.HamCompVerA

/-!
# HAMILTONIAN COMPLETION ∈ NP: the verifier, part B (the whole program)

`hcx_ver`: parse (`phaseA`, `trimC 2`, `move 2 1`), read the first row `kr` as the unary budget
(`hcx_kL`), then run the HAMILTONIAN CYCLE preamble `hv_pre` and the budgeted main loop
`hcx_mainL` on the remaining rows.  `hcx_exec_ver`: it halts with `hcx_vres (dec z).1 (dec z).2`
within `hcx_Tver |z|` steps.
-/

namespace Pnp.Karp.HamComp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

def hcx_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq hcx_kL (.seq hv_pre hcx_mainL))))

/-- The answer of the verifier on the matrix rows `M`, budget `B` and certificate `y`. -/
def hcx_res (M : List (List SatSym)) (B : ℕ) (y : Str) : Bool :=
  decide (3 ≤ M.length) &&
    hcx_mainF M M.length (hv_tk M.length y) (M.length - 1) (y.drop M.length) (hv_tk M.length y)
      (List.replicate M.length false) B

/-- The answer of the verifier on `(w, y)`. -/
def hcx_vres (w : List SatSym) (y : Str) : Bool :=
  hcx_res (clauses w).tail ((clauses w).headD []).length y

/-- The state after reading the budget. -/
abbrev hcx_s0 (y M : Str) (B : ℕ) : hv_HS := ⟨y, M, List.replicate B true, [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], []⟩

theorem hcx_ex_kL_rows (y : Str) (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe hcx_kL (hv_s0 y (enc rows)).st
      (.norm (hcx_s0 y (enc rows.tail) (rows.headD []).length).st)
      (3 * (enc rows).length + 3) := by
  rcases rows with _ | ⟨r, M⟩
  · exact (hcx_ex_kL_nil _ (by simp [enc])).cast rfl (by omega)
  · have h := hcx_ex_kL r (enc M) (hv_s0 y (enc (r :: M))) (hsep r (by simp))
      (by simp [enc])
    have hl : 2 * r.length ≤ (enc (r :: M)).length := by
      have e := length_flatMap_ic ((r :: M).flatMap (· ++ [sep]))
      rw [enc, e]; simp
    exact h.cast (by simp) (by omega)

theorem hcx_ex_run (rows : List (List SatSym)) (y : Str) (Lr B : ℕ) (hy : y.length ≤ Lr)
    (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq hv_pre hcx_mainL) (hcx_s0 y (enc rows) B).st
      (.halt (hcx_res rows B y))
      (10 * (enc rows).length + 60 * rows.length + 3 * Lr + 70 +
        rows.length * (hv_Tb rows.length (enc rows).length (hv_Tsc rows.length rows) + 1)) := by
  set n := rows.length
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hcx_s0 y (enc rows) B).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hcx_s0 y (enc rows) B with Q := enc rows}
    (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  set s2 : hv_HS := {hcx_s0 y (enc rows) B with Q := [], N := List.replicate n true}
  have h3 := hv_ex_chk3 n s2 rfl rfl rfl
  have hlen : (enc rows).length = 2 * ((rows.map List.length).sum + rows.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  by_cases hn : 3 ≤ n
  · rw [if_pos hn] at h3
    have h4 := hv_ex_initI n s2 rfl rfl rfl
    have h5 := hv_ex_initS n {s2 with I := List.replicate (n - 1) true} rfl rfl rfl
    simp only at h5
    have h6 := hv_ex_takeN n
      {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ []} rfl rfl rfl rfl
    simp only at h6
    have h7 := hv_ex_copy (a := 7) (b := 8) (by decide) (by decide) (by decide)
      {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := hv_tk n y}.st rfl
    simp only [hv_st7, hv_st8, hv_u8] at h7
    have h8 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
      {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := hv_tk n y, Z := hv_tk n y ++ []}.st rfl
    simp only [hv_st7, hv_st6, hv_u7, hv_u6] at h8
    set s9 : hv_HS := {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := [], Z := hv_tk n y ++ [], X := hv_tk n y ++ []}
    have hi : hv_Inv rows n s9 := by
      constructor <;> simp [s9, s2, hv_length_tk]
    have h9 := hcx_ex_mainL rows n Lr hsep (n - 1) s9 B hi (by simp [s9, s2]) rfl
      (by simp [s9, s2]; omega) (by simp [s9, hv_length_tk])
    simp only [s9, s2, List.append_nil] at h3 h4 h5 h6 h7 h8 h9
    rw [show (n - 1 + 1) = n by omega] at h9
    refine (ExecLe.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (h6.seq_norm (h7.seq_norm h8))))))) h9).cast (by simp [hn, hcx_res, n]) ?_
    simp [hv_length_tk]
    omega
  · rw [if_neg hn] at h3
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3)))).cast
      (by simp [hn, hcx_res, n]) ?_
    simp []
    omega

/-- Time bound of the verifier. -/
def hcx_Tver (L : ℕ) : ℕ := 250 * (L + 2) ^ 3

theorem hcx_bound (L n e S : ℕ) (hn : n ≤ L) (he : e ≤ 2 * L) (hS : S ≤ L) :
    (3 * L + 4) + (4 * L + 6) + (2 * (2 * L) + 2) + (3 * (2 * L) + 3) + (10 * e + 60 * n +
      3 * L + 70 + n * (80 * n + 10 * e + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80 + 1)) ≤
    hcx_Tver L := by
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hX : 80 * n + 10 * e + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80 + 1 ≤
      14 * (L * L) + 164 * L + 97 := by nlinarith
  have hY := Nat.mul_le_mul hn hX
  unfold hcx_Tver
  nlinarith

theorem hcx_exec_ver (z : Str) :
    ExecLe hcx_ver (init [z]).stk (.halt (hcx_vres (dec z).1 (dec z).2)) (hcx_Tver z.length) := by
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
  have hR := hcx_ex_run (clauses w).tail y z.length ((clauses w).headD []).length (by omega)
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
  have henM : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hK.seq_norm hR)))).cast rfl ?_
  rw [hv_Tsc_eq]
  simp only [hv_Tb, htl, hen]
  have hb := hcx_bound z.length M.length (enc M).length (M.map List.length).sum
    (by omega) (by omega) (by omega)
  omega

theorem hcx_Tver_le (n : ℕ) : hcx_Tver n ≤ tb 11 n := by
  unfold hcx_Tver tb
  have h8 : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 11 = (n + 2) ^ 8 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 250 ≤ (n + 2) ^ 8 := le_trans (by norm_num) h8
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.HamComp
