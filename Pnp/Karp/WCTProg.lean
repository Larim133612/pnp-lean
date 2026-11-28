import Pnp.Karp.WCTProgA
import Pnp.Karp.MinSumSqProg

/-!
# The unary WEIGHTED COMPLETION TIME reduction program and SAT ≤ₚ unary WCT

`wcp_redCmd`, on the bit string `x` on stack `0`, prints `wctT u` (`u = dec2 x`,
`Pnp/Karp/WCT.lean`) on stack `0`.  With `rows = clauses u`, `B` the length of the last row,
`k` the number of the other rows, `m = k / 3`:

1. `srp_pre`: stack `1` holds the code of the rows;
2. `wcp_mid`: as `msp_mid` (M69): `m` on stack `8`, `m · (B · B)` on stack `6`; then stack `5`
   is emptied;
3. `wcp_rowL` prints every item row twice and adds its square to stack `6`;
4. `wcp_post` prints `uRow m` and `uRow ((m B² + Σ a²) / 2)` (`wcp_hv`).

`wctT_computable` (time bound `tb 18`) follows from `FunBridge.computable_of_cmd_code`;
`sat_le_wct_of` composes it with the unary 3-PARTITION reduction `tpup_F ∘ DMI`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.WCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.NumTS
  Pnp.Karp.ThreeDM Pnp.Karp.MinSumSq

def wcp_mid : Cmd := .seq msp_mid (drain 5)

def wcp_post : Cmd :=
  .seq (fpup_unL 8 0) (.seq (pushList 0 (rv [sep])) (.seq wcp_hv (pushList 0 (rv [sep]))))

/-- The reduction program. -/
def wcp_redCmd : Cmd := .seq srp_pre (.seq wcp_mid (.seq wcp_rowL wcp_post))

theorem wcp_out_eq (w : List SatSym) :
    wcp_O (clauses w) ++ (uRow ((clauses w).dropLast.length / 3) ++ [sep]) ++
      (uRow ((wcp_Q (clauses w) + (clauses w).dropLast.length / 3 *
        (((clauses w).getLastD []).length * ((clauses w).getLastD []).length)) / 2) ++ [sep]) =
      wctT w := by
  have e : wcp_Q (clauses w) + (clauses w).dropLast.length / 3 *
        (((clauses w).getLastD []).length * ((clauses w).getLastD []).length) =
      (clauses w).dropLast.length / 3 * ((clauses w).getLastD []).length ^ 2 +
        ((clauses w).dropLast.map fun r => r.length ^ 2).sum := by
    simp only [wcp_Q, sq]; ring
  rw [e]
  simp [wctT, wcp_O, List.flatMap_append]

set_option maxHeartbeats 4000000 in
theorem wcp_exec_redCmd (x : Str) : ∃ σ', ExecLe wcp_redCmd (init [x]).stk (.norm σ')
    (10000 * (x.length + 2) ^ 4) ∧ σ' 0 = ((wctT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have hB : B ≤ n := by
    rcases rows.eq_nil_or_concat with h | ⟨L, c, h⟩
    · simp [B, h]
    · have := (hrows c (by rw [h]; simp)).2
      simpa [B, h, List.getLastD_eq_getLast?] using this
  have hk : k ≤ n := by
    have : k ≤ rows.length := by simp [k]
    omega
  have hm : m ≤ n := le_trans (Nat.div_le_self _ _) hk
  have hBB : B * B ≤ n * n := Nat.mul_le_mul hB hB
  have hmBB : m * (B * B) ≤ n * (n * n) := Nat.mul_le_mul hm hBB
  set Q := wcp_Q rows
  have hQ : Q ≤ n * (n * n) :=
    (wcp_Q_le n rows (fun r hr => (hrows r hr).2)).trans (Nat.mul_le_mul_right _ hcl)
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
  have q5 := srp_ex_div [] code (rv (uRow B)) (rv (uRow B)) [] [] code k []
  simp only [List.append_nil] at q5
  have q6 := msp_ex_half [] code (rv (uRow B)) [] [] (List.replicate m false) code B []
  simp only [List.append_nil] at q6
  have q7 := srp_ex_mul [] code [] (rv (uRow B)) [] (List.replicate m false) code B []
  simp only [List.append_nil, fpup_rv_uRow_mul] at q7
  have q8 := msp_ex_dr5 [] code [] [] (rv (uRow B)) (rv (uRow (B * B))) []
    (List.replicate m false) code
  have q9 := srp_ex_cp [] code [] [] [] (rv (uRow (B * B))) [] (List.replicate m false) code
    (a := 6) (b := 5) (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st6, srp_st5, List.append_nil] at q9
  have q10 := msp_ex_dr6 [] code [] [] (rv (uRow (B * B))) (rv (uRow (B * B))) []
    (List.replicate m false) code
  have q11 := srp_ex_cp [] code [] [] (rv (uRow (B * B))) [] [] (List.replicate m false) code
    (a := 8) (b := 4) (by decide) (by decide) (by decide)
  simp only [srp_u4, srp_st8, srp_st4, List.append_nil] at q11
  have q12 := srp_ex_mul [] code [] (rv (uRow (B * B))) [] (List.replicate m false) code m []
  simp only [List.append_nil, fpup_rv_uRow_mul] at q12
  have q12' := msp_ex_dr5 [] code [] [] (rv (uRow (B * B))) (rv (uRow (m * (B * B)))) []
    (List.replicate m false) code
  have q13 := wcp_ex_rowL n [] (List.replicate m false) code rows [] (m * (B * B)) hrows
  simp only [rv_nil, List.nil_append] at q13
  set E1 := wcp_O rows
  have q14 := fpup_ex_unL (a := 8) (d := 0) (by decide) _
    (srp_st (rv E1) [] (rv (uRow B)) [] [] (rv (uRow (Q + m * (B * B)))) []
      (List.replicate m false) code) rfl
  simp only [srp_u8, srp_u0, srp_st8, srp_st0, List.length_replicate] at q14
  rw [show rv (uRow m) ++ rv E1 = rv (E1 ++ uRow m) by rw [rv_append]] at q14
  have q15 := srp_ex_em [] (rv (uRow B)) [] [] (rv (uRow (Q + m * (B * B)))) [] [] code
    (E1 ++ uRow m) [sep]
  have q16 := wcp_ex_hv [] (rv (uRow B)) [] [] [] [] code (Q + m * (B * B))
    (E1 ++ uRow m ++ [sep])
  have q17 := srp_ex_em [] (rv (uRow B)) [] [] [] [] [] code
    (E1 ++ uRow m ++ [sep] ++ uRow ((Q + m * (B * B)) / 2)) [sep]
  have hall := q0.seq_norm (((q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm
    (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm (q11.seq_norm
    q12))))))))))).seq_norm q12').seq_norm (q13.seq_norm (q14.seq_norm (q15.seq_norm
    (q16.seq_norm q17)))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [srp_st1, srp_st2, srp_st4, srp_st5, srp_st6, srp_st8, srp_st9, fpup_len_rv_uRow,
      List.length_replicate, List.length_cons, List.length_nil, List.length_reverse,
      length_flatMap_ic, rv, uRow, List.length_replicate]
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (rows.length + 1) * (10 * n * n + 60 * n + 50) ≤
        (n + 1) * (10 * n * n + 60 * n + 50) :=
      Nat.mul_le_mul_right _ (by omega)
    have e3 : B * (5 * (2 * B) + 5) ≤ n * (5 * (2 * n) + 5) :=
      Nat.mul_le_mul hB (by omega)
    have e4 : m * (5 * (2 * (B * B)) + 5) ≤ n * (5 * (2 * (n * n)) + 5) :=
      Nat.mul_le_mul hm (by omega)
    have e5 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have e6 : n * (n * n) ≤ (n + 2) ^ 3 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (show n ≤ n + 2 by omega) (show n ≤ n + 2 by omega))
        (show n ≤ n + 2 by omega)
      nlinarith
    nlinarith
  · rw [srp_st0, ← wcp_out_eq w]
    simp only [List.append_assoc]
    rfl

theorem wcp_T_le (n : ℕ) : 10000 * (n + 2) ^ 4 ≤ tb 18 n := by
  unfold tb
  have hm : 2 ^ 14 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  have e : (n + 2) ^ 18 = (n + 2) ^ 14 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 10000 ≤ (n + 2) ^ 14 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`wctT` is polynomial-time computable.** -/
theorem wctT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    wctT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    wcp_redCmd 0 18 (fun x => wctT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := wcp_exec_redCmd x
      exact ⟨σ', h1.mono (wcp_T_le _), h2⟩)
    wctT (fun t => (congrArg wctT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ unary SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME** (official polynomial-time
many-one reducibility), via `wctT ∘ tpup_F ∘ DMI`, given the correctness of the reduction
instance `WCTI`. -/
theorem sat_le_wct_of (h : ∀ w, SATLang w ↔ WCTLang (WCTI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang WCTLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := tpup_F_computable
  obtain ⟨hf⟩ := wctT_computable
  refine ⟨wctT ∘ (tpup_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, tpup_F_DMI]
  exact h w

end Pnp.Karp.WCT
