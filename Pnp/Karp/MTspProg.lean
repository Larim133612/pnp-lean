import Pnp.Karp.MTspProgA
import Pnp.Karp.QAPProg

/-!
# The metric TSP reduction program: HAMILTONIAN CYCLE ≤ₚ TSP with the triangle inequality

`mtp_redCmd`, on the bit string `x` on stack `0`, prints `mtspI w` (`w = dec2 x`,
`Pnp/Karp/MTsp.lean`) on stack `0`.  It is the TSP program `tp_redCmd`
(`Pnp/Karp/TspProg.lean`) with two changes:

1. the budget row is `zero^N` (`N` the number of rows, counter `K`, `qp_emK` of
   `Pnp/Karp/QAPProg.lean`) instead of the empty row;
2. the entry chunks are `[pos]` / `[pos, pos]` (`Pnp/Karp/MTspProgA.lean`).

`mtp_exec_redCmd` bounds the run by `2010 (|x| + 2)^4 ≤ tb 15 |x|`.
-/

namespace Pnp.Karp.MTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Tsp

theorem mtp_out_eq (w : List SatSym) :
    List.replicate (clauses w).length zero ++ [sep] ++
      mtp_rows (clauses w) 0 (clauses w).length = mtspI w := by
  rw [mtspI, List.flatMap_cons, List.flatMap_map, List.range_eq_range', mtp_rows]
  congr 2; funext u
  simp only [mtp_rowL, mRow, mtp_sym_e, List.range_eq_range']

/-- Everything after parsing: the budget row `zero^N`, then the matrix rows. -/
def mtp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq (copyVia 4 5 10) (.seq (.push 6 true)
    (.seq (copyVia 4 11 10) (.seq (QAP.qp_emK [zero]) (.seq (dp_em [sep]) mtp_outL))))))

theorem mtp_ex_main (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe mtp_main (hv_s0 [] (enc rows)).st (.norm s.st)
      (18 * (enc rows).length + 19 * rows.length + 40 +
        rows.length * (mtp_Pr rows rows.length + 1)) ∧
      s.R = rv (List.replicate rows.length zero ++ [sep] ++ mtp_rows rows 0 rows.length) := by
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
  have hk := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    ({s2 with I := s2.N ++ s2.I, X := true :: s2.X} : hv_HS).st rfl
  simp only [hv_st4, hv_st11, hv_u11] at hk
  have he := QAP.qp_ex_emK [zero] rows.length
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X, K := s2.N ++ s2.K} []
    (by simp [s2]) (by simp [s2])
  rw [QAP.qp_flat] at he
  have h4' := dp_ex_em [sep] ([] ++ List.replicate rows.length zero)
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X, K := [],
             R := rv ([] ++ List.replicate rows.length zero)} rfl
  have h5 := mtp_ex_outL rows hsep rows.length 0
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X, K := [],
             R := rv ([] ++ List.replicate rows.length zero ++ [sep])}
    ([] ++ List.replicate rows.length zero ++ [sep])
    (by omega) (by simp [s2]) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (hk.seq_norm
    (he.seq_norm (h4'.seq_norm h5))))))
  refine ⟨_, hall.cast rfl ?_, by simp⟩
  have hl : (rows.flatMap (· ++ [sep])).length ≤ (enc rows).length := by
    simp only [enc, length_flatMap_ic]; omega
  have hsl := sum_length_le rows
  simp [s2]
  omega

theorem mtp_bound (L n t S : ℕ) (hn : n ≤ L) (ht : t ≤ L) (hS : S ≤ L) :
    (2 * L + 3) + (4 * L + 6) + (2 * (2 * t) + 2) + (18 * (2 * t) + 19 * n + 40 +
      n * (n * (2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24) + 7
        + 2 + 1) + 7 * n + 20 + 1)) ≤ 2010 * (L + 2) ^ 4 := by
  set A := L + 2
  have hn' : n ≤ A := by omega
  have ht' : t ≤ A := by omega
  have hS' : S ≤ A := by omega
  have hA : 2 ≤ A := by omega
  have hP : 2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24) + 7
      + 2 + 1 ≤ 400 * (A * A) := by nlinarith [Nat.mul_le_mul hn' hn']
  have hR : n * (2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24) + 7
      + 2 + 1) + 7 * n + 20 + 1 ≤ 420 * (A * A * A) := by
    have := Nat.mul_le_mul hn' hP
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA hA) hA]
  have hT : _ ≤ 420 * (A * (A * A * A)) := calc
    _ ≤ A * (420 * (A * A * A)) := Nat.mul_le_mul hn' hR
    _ = 420 * (A * (A * A * A)) := by ring
  have e : A ^ 4 = A * (A * A * A) := by ring
  rw [e]
  have h3 : 8 ≤ A * A * A := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA hA) hA]
  have h4 : 8 * A ≤ A * (A * A * A) := by nlinarith
  have h5 : 16 ≤ A * (A * A * A) := by nlinarith
  omega

/-- The reduction program. -/
def mtp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) mtp_main))

/-- The time bound. -/
def mtp_Tred (L : ℕ) : ℕ := 2010 * (L + 2) ^ 4

theorem mtp_exec_redCmd (x : Str) : ∃ σ', ExecLe mtp_redCmd (init [x]).stk (.norm σ')
    (mtp_Tred x.length) ∧ σ' 0 = ((mtspI (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := mtp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    simp only [mtp_Pr, mtp_P, dp_P, hv_Tsc_eq, htl, hen, mtp_Tred]
    have := mtp_bound x.length (clauses w).length (trunc w).length
      ((clauses w).map List.length).sum (by omega) (by omega) (by omega)
    omega
  · rw [hv_st0, hs, mtp_out_eq]; rfl

theorem mtp_Tred_le (n : ℕ) : mtp_Tred n ≤ tb 15 n := by
  unfold mtp_Tred tb
  have h11 : 2 ^ 11 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have e : (n + 2) ^ 15 = (n + 2) ^ 11 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 2010 ≤ (n + 2) ^ 11 := le_trans (by norm_num) h11
  exact Nat.mul_le_mul_right _ this

/-! ## The reduction -/

/-- **HAMILTONIAN CYCLE ≤ₚ TSP with the triangle inequality** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `mtspI`. -/
theorem uham_le_mtsp_of (h : ∀ w, Pnp.Karp.Ham.UHamLang w ↔ MTSPLang (mtspI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) Pnp.Karp.Ham.UHamLang MTSPLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mtp_redCmd 0 15 (fun x => mtspI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := mtp_exec_redCmd x
      exact ⟨σ', h1.mono (mtp_Tred_le _), h2⟩)
    mtspI (fun t => (congrArg mtspI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨mtspI, hc, h⟩

end Pnp.Karp.MTsp
