import Pnp.Karp.RPPProgB

/-!
# The RURAL POSTMAN reduction program: HAMILTONIAN CYCLE ≤ₚ RURAL POSTMAN

`rp_redCmd`, on the bit string `x` on stack `0`, prints `rp_T w` (`w = dec2 x`,
`Pnp/Karp/RPPProgA.lean`) on stack `0`: it parses `x` as in `Pnp/Karp/TspProg.lean`, counts the
rows, prints the budget row (`rp_budC`), a `sep`, and the `2N` matrix rows (`rp_outL`,
`Pnp/Karp/RPPProgB.lean`).  The run is bounded by `1000 (|x| + 2)^4 ≤ tb 15 |x|`, and since
`RPPLang (rp_T w) ↔ RPPLang (RPPI w)` (`rp_T_iff`), `uham_le_rpp_of` follows from
`FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.RPP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem rp_out_eq (w : List SatSym) :
    [] ++ rp_bud (clauses w).length ++ [sep] ++ rp_rows (clauses w) 0 (clauses w).length =
      rp_T w := by
  rw [rp_T, List.flatMap_cons, List.flatMap_assoc, rp_rows, List.range_eq_range']
  simp

/-- Everything after parsing: the budget row, then the matrix rows. -/
def rp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq (copyVia 4 5 10) (.seq (.push 6 true)
    (.seq rp_budC (.seq (dp_em [sep]) rp_outL)))))

theorem rp_ex_main (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe rp_main (hv_s0 [] (enc rows)).st (.norm s.st)
      (18 * (enc rows).length + 21 * rows.length + 53 +
        rows.length * (rp_Pr rows rows.length + 1)) ∧
      s.R = rv ([] ++ rp_bud rows.length ++ [sep] ++ rp_rows rows 0 rows.length) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc rows)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 [] (enc rows) with Q := enc rows}
    (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  set s2 : hv_HS := {hv_s0 [] (enc rows) with Q := [], N := List.replicate rows.length true}
  have h3 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s2.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h3
  have h4 := ExecLe.push 6 true {s2 with I := s2.N ++ s2.I}.st
  rw [hv_u6] at h4
  have hb := rp_ex_budC rows.length {s2 with I := s2.N ++ s2.I, X := true :: s2.X} []
    rfl rfl rfl (by simp [s2])
  have h4' := dp_ex_em [sep] ([] ++ rp_bud rows.length)
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X, R := rv ([] ++ rp_bud rows.length)} rfl
  have h5 := rp_ex_outL rows hsep rows.length 0
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X, R := rv ([] ++ rp_bud rows.length ++ [sep])}
    ([] ++ rp_bud rows.length ++ [sep])
    (by omega) (by simp [s2]) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (hb.seq_norm
    (h4'.seq_norm h5)))))
  refine ⟨_, hall.cast rfl ?_, by simp⟩
  have hl : (rows.flatMap (· ++ [sep])).length ≤ (enc rows).length := by
    simp only [enc, length_flatMap_ic]; omega
  have hsl := sum_length_le rows
  simp [s2]
  omega

theorem rp_bnd (n t S A : ℕ) (hn : n ≤ A) (ht : t ≤ A) (hS : S ≤ A) (hA : 2 ≤ A) :
    2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24) + 7 + 2 ≤
      400 * (A * A) := by
  nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul hn hA, Nat.mul_le_mul ht hA,
    Nat.mul_le_mul hS hA]

/-- The reduction program. -/
def rp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) rp_main))

/-- The time bound. -/
def rp_Tred (L : ℕ) : ℕ := 1000 * (L + 2) ^ 4

theorem rp_exec_redCmd (x : Str) : ∃ σ', ExecLe rp_redCmd (init [x]).stk (.norm σ')
    (rp_Tred x.length) ∧ σ' 0 = ((rp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ₁ := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ₁ (by simp [σ₁, he 4 (by decide)])
  set σ₂ := update σ₁ 4 (((trunc w).flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 4 []) 1 ((σ₂ 4).reverse ++ σ₂ 1) =
      (hv_s0 [] (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 4 by omega]
  rw [hσ] at p3
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  obtain ⟨s, p4, hs⟩ := rp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    set n := (clauses w).length
    set t := (trunc w).length
    set S := ((clauses w).map List.length).sum
    set A := x.length + 2
    have hn : n ≤ A := by omega
    have ht : t ≤ A := by omega
    have hS : S ≤ A := by omega
    have hA : 2 ≤ A := by omega
    have hD : dp_P (clauses w) n + 2 ≤ 400 * (A * A) := by
      simp only [dp_P, hv_Tsc_eq, hen]
      exact rp_bnd n t S A hn ht hS hA
    have hPr : rp_Pr (clauses w) n + 1 ≤ 900 * (A * A * A) := by
      simp only [rp_Pr, rp_Ph]
      have := Nat.mul_le_mul hn hD
      nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA hA) hA, Nat.mul_le_mul hA hA]
    have hT : n * (rp_Pr (clauses w) n + 1) ≤ 900 * (A * (A * A * A)) := calc
      _ ≤ A * (900 * (A * A * A)) := Nat.mul_le_mul hn hPr
      _ = 900 * (A * (A * A * A)) := by ring
    have e : A ^ 4 = A * (A * A * A) := by ring
    have h3 : 8 ≤ A * A * A := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA hA) hA]
    have h4 : 8 * A ≤ A * (A * A * A) := by nlinarith
    simp only [rp_Tred]
    rw [show x.length + 2 = A from rfl, e]
    simp only [htl, hen]
    omega
  · rw [hv_st0, hs, rp_out_eq]; rfl

theorem rp_Tred_le (n : ℕ) : rp_Tred n ≤ tb 15 n := by
  unfold rp_Tred tb
  have h11 : 2 ^ 11 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have e : (n + 2) ^ 15 = (n + 2) ^ 11 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 11 := le_trans (by norm_num) h11
  exact Nat.mul_le_mul_right _ this

/-- **HAMILTONIAN CYCLE ≤ₚ RURAL POSTMAN** (official polynomial-time many-one reducibility),
given the correctness of the reduction instance `RPPI`. -/
theorem uham_le_rpp_of (h : ∀ w, UHamLang w ↔ RPPLang (RPPI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang RPPLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    rp_redCmd 0 15 (fun x => rp_T (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := rp_exec_redCmd x
      exact ⟨σ', h1.mono (rp_Tred_le _), h2⟩)
    rp_T (fun t => (congrArg rp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨rp_T, hc, fun w => (h w).trans (rp_T_iff w).symm⟩

end Pnp.Karp.RPP
