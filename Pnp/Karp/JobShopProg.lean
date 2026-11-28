import Pnp.Karp.JobShopProgA

/-!
# The unary job-shop reduction program and SAT ≤ₚ unary JOB-SHOP SCHEDULING (2 processors)

`jsp_redCmd`, on the bit string `x` on stack `0`, prints `jsT u` (`u = dec2 x`,
`Pnp/Karp/JobShop.lean`) on stack `0`.  With `rows = clauses u`, `B` the length of the last
row, `k` the number of the other rows, `m = k / 3`, `D = m (B + 1) - 1`:

1. `srp_pre` (from `SeqRDProg`): stack `1` holds the code of the rows;
2. `jsp_mid`: count the rows, `B + 1` on stack `5`, `m` on stack `8`, `D` on stack `6`
   (`srp_mul`, `srp_p2 6`), then `B` on stack `5` (`srp_p2 5`);
3. `jsp_itL` prints the item tasks, `jsp_J` the job `J₀`, and the deadline row `D sep`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.JobShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.ThreeDM Pnp.Karp.SeqRD
  Pnp.Karp.FlowShop

def jsp_mid : Cmd :=
  .seq (copyVia 1 9 3) (.seq srp_cntL (.seq (copyVia 9 1 3) (.seq (copyVia 2 5 3)
    (.seq (pushList 5 (rv [pos])) (.seq (drain 2) (.seq srp_div (.seq (copyVia 8 4 3)
    (.seq srp_mul (.seq (srp_p2 6) (srp_p2 5))))))))))

def jsp_fin : Cmd := .seq (copyVia 6 0 3) (pushList 0 (rv [sep]))

/-- The reduction program. -/
def jsp_redCmd : Cmd := .seq srp_pre (.seq jsp_mid (.seq jsp_itL (.seq jsp_J jsp_fin)))

theorem jsp_out_eq (w : List SatSym) :
    jsp_itO (clauses w) ++
      jsp_J0 ((clauses w).getLastD []).length ((clauses w).dropLast.length / 3) ++
      uRow (((clauses w).dropLast.length / 3) * (((clauses w).getLastD []).length + 1) - 1) ++
      [sep] = jsT w := by
  simp only [jsT, List.flatMap_append, jsp_J0_eq, jsp_itO]
  simp

set_option maxHeartbeats 2000000 in
theorem jsp_exec_redCmd (x : Str) : ∃ σ', ExecLe jsp_redCmd (init [x]).stk (.norm σ')
    (1000 * (x.length + 2) ^ 3) ∧ σ' 0 = ((jsT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  set P := B + 1
  set D := m * P - 1
  have hB : B ≤ n := by
    rcases rows.eq_nil_or_concat with h | ⟨L, c, h⟩
    · simp [B, h]
    · have := (hrows c (by rw [h]; simp)).2
      simpa [B, h, List.getLastD_eq_getLast?] using this
  have hk : k ≤ n := by
    have : k ≤ rows.length := by simp [k]
    omega
  have hm : m ≤ n := le_trans (Nat.div_le_self _ _) hk
  have hP : P ≤ n + 1 := by omega
  have hmP : m * P ≤ n * (n + 1) := Nat.mul_le_mul hm hP
  have hD : D ≤ n * (n + 1) := le_trans (Nat.sub_le _ _) hmP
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
  have q5 := (ExecLe.of (exec_pushList 5 (rv [pos])
    (srp_st [] code (rv (uRow B)) (List.replicate k false) (rv (uRow B)) [] [] [] code))).cast
    (by rw [srp_u5, srp_st5, ← fpup_rv_uRow_succ]) le_rfl
  have q6 := srp_ex_dr2 [] code (rv (uRow B)) (List.replicate k false) (rv (uRow P)) [] [] []
    code
  have q7 := srp_ex_div [] code [] (rv (uRow P)) [] [] code k []
  simp only [List.append_nil] at q7
  have q8 := srp_ex_cp [] code [] [] (rv (uRow P)) [] [] (List.replicate m false) code
    (a := 8) (b := 4) (by decide) (by decide) (by decide)
  simp only [srp_u4, srp_st8, srp_st4, List.append_nil] at q8
  have q9 := srp_ex_mul [] code [] (rv (uRow P)) [] (List.replicate m false) code m []
  simp only [List.append_nil, fpup_rv_uRow_mul] at q9
  have q10 := srp_ex_p2_uRow 6 (srp_st [] code [] [] (rv (uRow P)) (rv (uRow (m * P))) []
    (List.replicate m false) code) (m * P) rfl
  rw [srp_u6] at q10
  have q11 := srp_ex_p2_uRow 5 (srp_st [] code [] [] (rv (uRow P)) (rv (uRow D)) []
    (List.replicate m false) code) P rfl
  rw [srp_u5, show P - 1 = B by omega] at q11
  have q12 := jsp_ex_itL n [] (rv (uRow B)) (rv (uRow D)) [] (List.replicate m false) code
    rows [] hrows
  simp only [rv_nil, List.nil_append] at q12
  have q13 := jsp_ex_J B m (jsp_itO rows) [] (rv (uRow B)) [] (rv (uRow D)) [] code
  set E := jsp_itO rows ++ jsp_J0 B m
  have q14 := srp_ex_cp (rv E) [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow D)) [] [] code
    (a := 6) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st6, srp_st0, ← rv_append] at q14
  have q15 := srp_ex_em [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow D)) [] [] code
    (E ++ uRow D) [sep]
  have hall := q0.seq_norm ((q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm
    (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm q11)))))))))).seq_norm
    (q12.seq_norm (q13.seq_norm (q14.seq_norm q15))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [srp_st1, srp_st2, srp_st4, srp_st5, srp_st6, srp_st8, srp_st9, fpup_len_rv_uRow,
      List.length_replicate, List.length_cons, List.length_nil, List.length_reverse,
      length_flatMap_ic, rv, uRow, List.length_replicate]
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (rows.length + 1) * (30 * n + 40) ≤ (n + 1) * (30 * n + 40) :=
      Nat.mul_le_mul_right _ (by omega)
    have e3 : m * (10 * B + 31) ≤ n * (10 * n + 31) := Nat.mul_le_mul hm (by omega)
    have e4 : m * (5 * (2 * P) + 5) ≤ n * (5 * (2 * (n + 1)) + 5) :=
      Nat.mul_le_mul hm (by omega)
    nlinarith
  · rw [srp_st0, ← jsp_out_eq w]
    rfl

/-- **`jsT` is polynomial-time computable.** -/
theorem jsT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    jsT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    jsp_redCmd 0 13 (fun x => jsT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := jsp_exec_redCmd x
      exact ⟨σ', h1.mono (srp_T_le _), h2⟩)
    jsT (fun t => (congrArg jsT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ unary two-processor JOB-SHOP SCHEDULING** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `JSI`. -/
theorem sat_le_js_of (h : ∀ w, SATLang w ↔ JSLang (JSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang JSLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := tpup_F_computable
  obtain ⟨hf⟩ := jsT_computable
  refine ⟨jsT ∘ (tpup_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, tpup_F_DMI]
  exact h w

end Pnp.Karp.JobShop
