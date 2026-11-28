import Pnp.Karp.FlowShopProgA

/-!
# The unary flow-shop reduction program and SAT ≤ₚ unary FLOW-SHOP SCHEDULING

`fsp_redCmd`, on the bit string `x` on stack `0`, prints `fsT u` (`u = dec2 x`,
`Pnp/Karp/FlowShop.lean`) on stack `0`.  With `rows = clauses u`, `B` the length of the last
row, `k` the number of the other rows, `m = k / 3`, `D = (2 m + 1) B`:

1. `srp_pre` (from `SeqRDProg`): stack `1` holds the code of the rows;
2. `fsp_mid`: count the rows, `B` on stack `5`, `m` on stack `8`, `D` on stack `6`,
   `2 B` on stack `7`;
3. `fsp_itL` prints the item jobs; then `sep`, `m` blocks `B sep 2B sep 2B sep` (`fsp_sL`),
   `B sep sep` and `D sep`: this is the separator part `C_0, …, C_m` and the deadline row.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.FlowShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.ThreeDM Pnp.Karp.SeqRD

def fsp_mid : Cmd :=
  .seq (copyVia 1 9 3) (.seq srp_cntL (.seq (copyVia 9 1 3) (.seq (copyVia 2 5 3)
    (.seq (drain 2) (.seq srp_div (.seq (copyVia 8 4 3) (.seq (copyVia 8 4 3)
    (.seq (.push 4 false) (.seq srp_mul (.seq (copyVia 5 7 3) (copyVia 5 7 3)))))))))))

def fsp_fin : Cmd :=
  .seq (copyVia 5 0 3) (.seq (pushList 0 (rv [sep, sep])) (.seq (copyVia 6 0 3)
    (pushList 0 (rv [sep]))))

/-- The reduction program. -/
def fsp_redCmd : Cmd :=
  .seq srp_pre (.seq fsp_mid (.seq fsp_itL (.seq (pushList 0 (rv [sep])) (.seq fsp_sL fsp_fin))))

theorem fsp_out_eq (w : List SatSym) :
    fsp_itO (clauses w) ++ [sep] ++
      (List.replicate ((clauses w).dropLast.length / 3) (fsp_blk ((clauses w).getLastD []).length)).flatten
      ++ uRow ((clauses w).getLastD []).length ++ [sep, sep] ++
      uRow ((2 * ((clauses w).dropLast.length / 3) + 1) * ((clauses w).getLastD []).length) ++ [sep] =
      fsT w := by
  have hs := fsp_sep_eq ((clauses w).getLastD []).length ((clauses w).dropLast.length / 3)
    ((clauses w).dropLast.length / 3) le_rfl
  simp only [if_true] at hs
  simp only [fsT, List.flatMap_append, hs, fsp_itO]
  simp [uRow]

set_option maxHeartbeats 2000000 in
theorem fsp_exec_redCmd (x : Str) : ∃ σ', ExecLe fsp_redCmd (init [x]).stk (.norm σ')
    (1000 * (x.length + 2) ^ 3) ∧ σ' 0 = ((fsT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set n := x.length
  have hwx : w.length ≤ n := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have hrows : ∀ r ∈ clauses w, sep ∉ r ∧ r.length ≤ n := fun r hr =>
    ⟨sep_not_mem_clauses w r hr, by
      have := tpp_len_le (clauses w) r hr
      have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
      omega⟩
  have hcl : (clauses w).length ≤ n := by
    have := tpp_cnt_le (clauses w)
    have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
    omega
  have hcode : (fpup_code (clauses w)).length ≤ 2 * n := by
    have := srp_len_code w; omega
  set rows := clauses w with hrw
  set code := fpup_code rows
  set B := (rows.getLastD []).length
  set k := rows.dropLast.length
  set m := k / 3
  set D := (2 * m + 1) * B
  have hB : B ≤ n := by
    rcases rows.eq_nil_or_concat with h | ⟨L, c, h⟩
    · simp [B, h]
    · have := (hrows c (by rw [h]; simp)).2
      simpa [B, h, List.getLastD_eq_getLast?] using this
  have hk : k ≤ n := by
    have : k ≤ rows.length := by simp [k]
    omega
  have hm : m ≤ n := le_trans (Nat.div_le_self _ _) hk
  have hD : D ≤ (2 * n + 1) * n := Nat.mul_le_mul (by omega) hB
  -- the phases
  have q0 := srp_ex_pre x
  have q1 := srp_ex_cp [] code [] [] [] [] [] [] [] (a := 1) (b := 9) (by decide) (by decide)
    (by decide)
  simp only [srp_u9, srp_st1, srp_st9, List.append_nil] at q1
  have q2 := srp_ex_cntL n [] [] [] [] [] code rows [] hrows
  simp only [List.append_nil] at q2
  have q3 := srp_ex_cp [] [] (rv (uRow B)) (List.replicate k false) [] [] [] [] code
    (a := 9) (b := 1) (by decide) (by decide) (by decide)
  simp only [srp_u1, srp_st1, srp_st9, List.append_nil] at q3
  have q4 := srp_ex_cp [] code (rv (uRow B)) (List.replicate k false) [] [] [] [] code
    (a := 2) (b := 5) (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st2, srp_st5, List.append_nil] at q4
  have q5 := srp_ex_dr2 [] code (rv (uRow B)) (List.replicate k false) (rv (uRow B)) [] [] []
    code
  have q6 := srp_ex_div [] code [] (rv (uRow B)) [] [] code k []
  simp only [List.append_nil] at q6
  have q7 := srp_ex_cp [] code [] [] (rv (uRow B)) [] [] (List.replicate m false) code
    (a := 8) (b := 4) (by decide) (by decide) (by decide)
  simp only [srp_u4, srp_st8, srp_st4, List.append_nil] at q7
  have q8 := srp_ex_cp [] code [] (List.replicate m false) (rv (uRow B)) [] []
    (List.replicate m false) code (a := 8) (b := 4) (by decide) (by decide) (by decide)
  simp only [srp_u4, srp_st8, srp_st4, ← List.replicate_add] at q8
  have q9 := (ExecLe.push 4 false (srp_st [] code [] (List.replicate (m + m) false)
    (rv (uRow B)) [] [] (List.replicate m false) code)).cast
    (by rw [srp_u4, srp_st4, ← List.replicate_succ, show m + m + 1 = 2 * m + 1 by omega])
    le_rfl
  have q10 := srp_ex_mul [] code [] (rv (uRow B)) [] (List.replicate m false) code (2 * m + 1) []
  simp only [List.append_nil, fpup_rv_uRow_mul] at q10
  have q11 := srp_ex_cp [] code [] [] (rv (uRow B)) (rv (uRow D)) [] (List.replicate m false)
    code (a := 5) (b := 7) (by decide) (by decide) (by decide)
  simp only [srp_u7, srp_st5, srp_st7, List.append_nil] at q11
  have q12 := (srp_ex_cp [] code [] [] (rv (uRow B)) (rv (uRow D)) (rv (uRow B))
    (List.replicate m false) code (a := 5) (b := 7) (by decide) (by decide) (by decide)).cast
    (by rw [srp_u7, srp_st5, srp_st7, ← fpup_rv_uRow_add, show B + B = 2 * B by omega]) le_rfl
  have q13 := fsp_ex_itL n [] (rv (uRow B)) (rv (uRow D)) (rv (uRow (2 * B)))
    (List.replicate m false) code rows [] hrows
  simp only [rv_nil, List.nil_append] at q13
  have q14 := srp_ex_em [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow D)) (rv (uRow (2 * B)))
    (List.replicate m false) code (fsp_itO rows) [sep]
  have q15 := fsp_ex_sL B [] (rv (uRow B)) [] (rv (uRow D)) code m (fsp_itO rows ++ [sep])
  set E := fsp_itO rows ++ [sep] ++ (List.replicate m (fsp_blk B)).flatten
  have q16 := srp_ex_cp (rv E) [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow D))
    (rv (uRow (2 * B))) [] code (a := 5) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st5, srp_st0, ← rv_append] at q16
  have q17 := srp_ex_em [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow D))
    (rv (uRow (2 * B))) [] code (E ++ uRow B) [sep, sep]
  have q18 := srp_ex_cp (rv (E ++ uRow B ++ [sep, sep])) [] (rv (uRow B)) [] (rv (uRow B))
    (rv (uRow D)) (rv (uRow (2 * B))) [] code (a := 6) (b := 0) (by decide) (by decide)
    (by decide)
  simp only [srp_u0, srp_st6, srp_st0, ← rv_append] at q18
  have q19 := srp_ex_em [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow D))
    (rv (uRow (2 * B))) [] code (E ++ uRow B ++ [sep, sep] ++ uRow D) [sep]
  have hall := q0.seq_norm ((q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm
    (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm (q11.seq_norm
    q12))))))))))).seq_norm (q13.seq_norm (q14.seq_norm (q15.seq_norm
    (q16.seq_norm (q17.seq_norm (q18.seq_norm q19)))))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [srp_st1, srp_st2, srp_st4, srp_st5, srp_st6, srp_st7, srp_st8, srp_st9,
      fpup_len_rv_uRow, List.length_replicate, List.length_cons, List.length_nil,
      List.length_reverse, length_flatMap_ic, rv, uRow, List.length_replicate]
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (rows.length + 1) * (30 * n + 40) ≤ (n + 1) * (30 * n + 40) :=
      Nat.mul_le_mul_right _ (by omega)
    have e3 : m * (60 * B + 31) ≤ n * (60 * n + 31) := Nat.mul_le_mul hm (by omega)
    have e4 : (2 * m + 1) * (5 * (2 * B) + 5) ≤ (2 * n + 1) * (5 * (2 * n) + 5) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · rw [srp_st0, ← fsp_out_eq w]
    rfl

/-- **`fsT` is polynomial-time computable.** -/
theorem fsT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    fsT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    fsp_redCmd 0 13 (fun x => fsT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := fsp_exec_redCmd x
      exact ⟨σ', h1.mono (srp_T_le _), h2⟩)
    fsT (fun t => (congrArg fsT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ unary three-machine FLOW-SHOP SCHEDULING** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `FSI`. -/
theorem sat_le_fs_of (h : ∀ w, SATLang w ↔ FSLang (FSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang FSLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := tpup_F_computable
  obtain ⟨hf⟩ := fsT_computable
  refine ⟨fsT ∘ (tpup_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, tpup_F_DMI]
  exact h w

end Pnp.Karp.FlowShop
