import Pnp.Karp.WTardProgA

/-!
# The unary weighted-tardiness reduction program and SAT ≤ₚ unary WEIGHTED TARDINESS

`wtp_redCmd`, on the bit string `x` on stack `0`, prints `wtT u` (`u = dec2 x`,
`Pnp/Karp/WTard.lean`) on stack `0`.  With `rows = clauses u`, `B` the length of the last row,
`k` the number of the other rows, `m = k / 3`, `X = m B`, `P = B + 1`:

1. `srp_pre`: stack `1` holds the code of the rows;
2. `wtp_mid`: count the rows (`m` on stack `8`), `X` on stack `6`, then
   `Y = X (m + X - 1) = (m B)² + m (m - 1) B` on stack `6`;
3. `wtp_post`: `wtp_sqL` adds `Σ a²` (`K = Y + Σ a²` on stack `6`), `wtp_itL` prints the item
   tasks, `wtp_sL` the `m - 1` separators, and finally `uRow K` is printed.

`wtT_computable` (time bound `tb 24`) follows from `FunBridge.computable_of_cmd_code`;
`sat_le_wt_of` composes it with the unary 3-PARTITION reduction `tpup_F ∘ DMI`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.WTard

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.NumTS
  Pnp.Karp.ThreeDM Pnp.Karp.MinSumSq Pnp.Karp.WCT

def wtp_mid : Cmd :=
  .seq (copyVia 1 9 3) (.seq srp_cntL (.seq (copyVia 9 1 3)
  (.seq (copyVia 2 5 3) (.seq (drain 2) (.seq srp_div (.seq (copyVia 8 4 3) (.seq srp_mul
  (.seq (drain 5) (.seq (copyVia 6 2 3) (.seq msp_half
  (.seq (copyVia 6 5 3) (.seq (copyVia 8 7 3) (.seq (fpup_unL 7 5) (.seq (srp_p2 5)
  (.seq (drain 6) (.seq srp_mul (drain 5)))))))))))))))))

def wtp_post : Cmd :=
  .seq wtp_sqL (.seq (copyVia 9 1 3) (.seq (drain 2) (.seq wtp_itL
  (.seq (copyVia 2 5 3) (.seq (pushList 5 (rv [pos])) (.seq (drain 2) (.seq (copyVia 5 7 3)
  (.seq srp_p1 (.seq wtp_sL (.seq (copyVia 6 0 3) (pushList 0 (rv [sep]))))))))))))

/-- The reduction program. -/
def wtp_redCmd : Cmd := .seq srp_pre (.seq wtp_mid wtp_post)

theorem wtp_K_eq (rows : List (List SatSym)) (B : ℕ) :
    wcp_Q rows + rows.dropLast.length / 3 * B *
        (rows.dropLast.length / 3 + rows.dropLast.length / 3 * B - 1) =
      wtK rows.dropLast B := by
  unfold wtK
  have e : wcp_Q rows = (rows.dropLast.map fun r => r.length ^ 2).sum := by
    simp only [wcp_Q, sq]
  rw [e]
  rcases Nat.eq_zero_or_pos (rows.dropLast.length / 3) with h | h
  · rw [h]; simp
  · obtain ⟨m, hm⟩ : ∃ m, rows.dropLast.length / 3 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm, show m + 1 + (m + 1) * B - 1 = m + (m + 1) * B by omega,
      show m + 1 - 1 = m by omega]
    ring

theorem wtp_out_eq (w : List SatSym) :
    wtp_itO (clauses w) ++
      wtp_sO (wcp_Q (clauses w) + (clauses w).dropLast.length / 3 *
          ((clauses w).getLastD []).length * ((clauses w).dropLast.length / 3 +
          (clauses w).dropLast.length / 3 * ((clauses w).getLastD []).length - 1))
        (((clauses w).getLastD []).length + 1) 0 ((clauses w).dropLast.length / 3 - 1) ++
      (uRow (wcp_Q (clauses w) + (clauses w).dropLast.length / 3 *
          ((clauses w).getLastD []).length * ((clauses w).dropLast.length / 3 +
          (clauses w).dropLast.length / 3 * ((clauses w).getLastD []).length - 1)) ++ [sep]) =
      wtT w := by
  rw [wtp_K_eq, wtp_sO_eq]
  simp [wtT, wtp_itO, List.flatMap_append]

theorem wtp_len_code (w : List SatSym) :
    (fpup_code (clauses w)).length = 2 * (trunc w).length := by
  unfold fpup_code trunc; exact length_flatMap_ic _

set_option maxHeartbeats 4000000 in
theorem wtp_exec_redCmd (x : Str) : ∃ σ', ExecLe wtp_redCmd (init [x]).stk (.norm σ')
    (100000 * (x.length + 2) ^ 6) ∧ σ' 0 = ((wtT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
    have := wtp_len_code w; omega
  set rows := clauses w with hrw
  set code := fpup_code rows
  set B := (rows.getLastD []).length
  set k := rows.dropLast.length
  set m := k / 3
  set X := m * B
  set R := m + X - 1
  set Y := X * R
  set Q := wcp_Q rows
  set K := Q + Y
  set P := B + 1
  have hB : B ≤ n := by
    rcases rows.eq_nil_or_concat with h | ⟨L, c, h⟩
    · simp [B, h]
    · have := (hrows c (by rw [h]; simp)).2
      simpa [B, h, List.getLastD_eq_getLast?] using this
  have hk : k ≤ n := by
    have : k ≤ rows.length := by simp [k]
    omega
  have hm : m ≤ n := le_trans (Nat.div_le_self _ _) hk
  have hX : X ≤ n * n := Nat.mul_le_mul hm hB
  have hR : R ≤ n + n * n := by omega
  have hY : Y ≤ n * n * (n + n * n) := Nat.mul_le_mul hX hR
  have hQ : Q ≤ n * (n * n) :=
    (wcp_Q_le n rows (fun r hr => (hrows r hr).2)).trans (Nat.mul_le_mul_right _ hcl)
  have hK : K ≤ n * (n * n) + n * n * (n + n * n) := by omega
  have hP : P ≤ n + 1 := by omega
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
  have q8 := srp_ex_mul [] code [] (rv (uRow B)) [] (List.replicate m false) code m []
  simp only [List.append_nil, fpup_rv_uRow_mul] at q8
  have q9 := msp_ex_dr5 [] code [] [] (rv (uRow B)) (rv (uRow X)) [] (List.replicate m false)
    code
  have q10 := srp_ex_cp [] code [] [] [] (rv (uRow X)) [] (List.replicate m false) code
    (a := 6) (b := 2) (by decide) (by decide) (by decide)
  simp only [srp_u2, srp_st6, srp_st2, List.append_nil] at q10
  have q11 := msp_ex_half [] code [] (rv (uRow X)) [] (List.replicate m false) code X []
  simp only [List.append_nil] at q11
  have q12 := srp_ex_cp [] code [] (List.replicate X false) [] (rv (uRow X)) []
    (List.replicate m false) code (a := 6) (b := 5) (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st6, srp_st5, List.append_nil] at q12
  have q13 := srp_ex_cp [] code [] (List.replicate X false) (rv (uRow X)) (rv (uRow X)) []
    (List.replicate m false) code (a := 8) (b := 7) (by decide) (by decide) (by decide)
  simp only [srp_u7, srp_st8, srp_st7, List.append_nil] at q13
  have q14 := fpup_ex_unL (a := 7) (d := 5) (by decide) _
    (srp_st [] code [] (List.replicate X false) (rv (uRow X)) (rv (uRow X))
      (List.replicate m false) (List.replicate m false) code) rfl
  simp only [srp_u7, srp_u5, srp_st5, srp_st7, List.length_replicate,
    ← fpup_rv_uRow_add] at q14
  have q15 := srp_ex_p2_uRow 5 (srp_st [] code [] (List.replicate X false) (rv (uRow (m + X)))
    (rv (uRow X)) [] (List.replicate m false) code) (m + X) rfl
  rw [srp_u5] at q15
  have q16 := msp_ex_dr6 [] code [] (List.replicate X false) (rv (uRow R)) (rv (uRow X)) []
    (List.replicate m false) code
  have q17 := srp_ex_mul [] code [] (rv (uRow R)) [] (List.replicate m false) code X []
  simp only [List.append_nil, fpup_rv_uRow_mul] at q17
  have q18 := msp_ex_dr5 [] code [] [] (rv (uRow R)) (rv (uRow Y)) [] (List.replicate m false)
    code
  have r1 := wtp_ex_sqL n [] [] (List.replicate m false) code rows Y hrows
  have r2 := srp_ex_cp [] [] (rv (uRow B)) [] [] (rv (uRow K)) [] (List.replicate m false) code
    (a := 9) (b := 1) (by decide) (by decide) (by decide)
  simp only [srp_u1, srp_st1, srp_st9, List.append_nil] at r2
  have r3 := srp_ex_dr2 [] code (rv (uRow B)) [] [] (rv (uRow K)) [] (List.replicate m false)
    code
  have r4 := wtp_ex_itL n [] [] (rv (uRow K)) [] (List.replicate m false) code rows [] hrows
  simp only [rv_nil, List.nil_append] at r4
  set E1 := wtp_itO rows
  have r5 := srp_ex_cp (rv E1) [] (rv (uRow B)) [] [] (rv (uRow K)) [] (List.replicate m false)
    code (a := 2) (b := 5) (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st2, srp_st5, List.append_nil] at r5
  have r6 := (ExecLe.of (exec_pushList 5 (rv [pos])
    (srp_st (rv E1) [] (rv (uRow B)) [] (rv (uRow B)) (rv (uRow K)) []
      (List.replicate m false) code))).cast
    (by rw [srp_u5, srp_st5, ← fpup_rv_uRow_succ]) le_rfl
  have r7 := srp_ex_dr2 (rv E1) [] (rv (uRow B)) [] (rv (uRow P)) (rv (uRow K)) []
    (List.replicate m false) code
  have r8 := srp_ex_cp (rv E1) [] [] [] (rv (uRow P)) (rv (uRow K)) [] (List.replicate m false)
    code (a := 5) (b := 7) (by decide) (by decide) (by decide)
  simp only [srp_u7, srp_st5, srp_st7, List.append_nil] at r8
  have r9 := srp_ex_p1 (rv E1) [] [] [] (rv (uRow P)) (rv (uRow K)) (rv (uRow P)) code m
  have r10 := wtp_ex_sL K P ((n + 1) * (n + 1)) [] [] [] code (m - 1) 0 E1 (by
      have : 0 + (m - 1) + 1 ≤ n + 1 := by omega
      exact Nat.mul_le_mul this hP)
  simp only [Nat.zero_add, Nat.one_mul] at r10
  set E2 := E1 ++ wtp_sO K P 0 (m - 1)
  have r11 := srp_ex_cp (rv E2) [] [] [] (rv (uRow P)) (rv (uRow K))
    (rv (uRow ((m - 1 + 1) * P))) [] code (a := 6) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st6, srp_st0, ← rv_append] at r11
  have r12 := srp_ex_em [] [] [] (rv (uRow P)) (rv (uRow K)) (rv (uRow ((m - 1 + 1) * P))) []
    code (E2 ++ uRow K) [sep]
  have hall := q0.seq_norm ((q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm
    (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm (q11.seq_norm
    (q12.seq_norm (q13.seq_norm (q14.seq_norm (q15.seq_norm (q16.seq_norm (q17.seq_norm
    q18))))))))))))))))).seq_norm (r1.seq_norm (r2.seq_norm (r3.seq_norm (r4.seq_norm
    (r5.seq_norm (r6.seq_norm (r7.seq_norm (r8.seq_norm (r9.seq_norm (r10.seq_norm
    (r11.seq_norm r12))))))))))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [srp_st1, srp_st2, srp_st4, srp_st5, srp_st6, srp_st8, srp_st9, fpup_len_rv_uRow,
      List.length_replicate, List.length_cons, List.length_nil, List.length_reverse,
      length_flatMap_ic, rv, uRow, List.length_replicate]
    rw [show x.length = n from rfl]
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (rows.length + 1) * (10 * n * n + 40 * n + 30) ≤
        (n + 1) * (10 * n * n + 40 * n + 30) := Nat.mul_le_mul_right _ (by omega)
    have e3 : (rows.length + 1) * (50 * n + 40) ≤ (n + 1) * (50 * n + 40) :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : m * (5 * (2 * B) + 5) ≤ n * (10 * n + 5) := Nat.mul_le_mul hm (by omega)
    have e5 : X * (5 * (2 * R) + 5) ≤ n * n * (10 * (n + n * n) + 5) :=
      Nat.mul_le_mul hX (by omega)
    have e6 : (m - 1) * (10 * K + 30 * ((n + 1) * (n + 1)) + 50) ≤
        n * (10 * (n * (n * n) + n * n * (n + n * n)) + 30 * ((n + 1) * (n + 1)) + 50) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hXn : X ≤ n * n := hX
    have hKn : K ≤ n * (n * n) + n * n * (n + n * n) := hK
    have p2 := Nat.zero_le (n * n)
    have p3 := Nat.zero_le (n * n * n)
    have p4 := Nat.zero_le (n * n * n * n)
    have p5 := Nat.zero_le (n * n * n * n * n)
    have p6 := Nat.zero_le (n * n * n * n * n * n)
    nlinarith
  · rw [srp_st0, ← wtp_out_eq w]
    show rv (E1 ++ wtp_sO K P 0 (m - 1) ++ uRow K ++ [sep]) = _
    simp only [List.append_assoc]
    rfl

theorem wtp_T_le (n : ℕ) : 100000 * (n + 2) ^ 6 ≤ tb 24 n := by
  unfold tb
  have hm : 2 ^ 18 ≤ (n + 2) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have e : (n + 2) ^ 24 = (n + 2) ^ 18 * (n + 2) ^ 6 := by ring
  rw [e]
  have : 100000 ≤ (n + 2) ^ 18 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`wtT` is polynomial-time computable.** -/
theorem wtT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    wtT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    wtp_redCmd 0 24 (fun x => wtT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := wtp_exec_redCmd x
      exact ⟨σ', h1.mono (wtp_T_le _), h2⟩)
    wtT (fun t => (congrArg wtT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ unary SEQUENCING TO MINIMIZE WEIGHTED TARDINESS** (official polynomial-time
many-one reducibility), via `wtT ∘ tpup_F ∘ DMI`, given the correctness of the reduction
instance `WTI`. -/
theorem sat_le_wt_of (h : ∀ w, SATLang w ↔ WTLang (WTI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang WTLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := tpup_F_computable
  obtain ⟨hf⟩ := wtT_computable
  refine ⟨wtT ∘ (tpup_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, tpup_F_DMI]
  exact h w

end Pnp.Karp.WTard
