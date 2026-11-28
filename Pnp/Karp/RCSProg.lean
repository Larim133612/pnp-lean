import Pnp.Karp.RCS
import Pnp.Karp.MinSumSqProg

/-!
# The unary RESOURCE CONSTRAINED SCHEDULING reduction program and SAT ≤ₚ unary RCS

`rcp_redCmd`, on the bit string `x` on stack `0`, prints `rcsT u` (`u = dec2 x`,
`Pnp/Karp/RCS.lean`) on stack `0`.  With `rows = clauses u`, `B` the length of the last row,
`k` the number of the other rows, `m = k / 3`:

1. `srp_pre`: stack `1` holds the code of the rows;
2. `rcp_mid`: copy the input to stack `9`, count the rows (`srp_cntL`), restore the input,
   `m` on stack `8` (`srp_div`), empty the row buffer;
3. `msp_rowL` (M69) prints the items, leaving the last row `uRow B` in the buffer (stack `2`);
   `rcp_post` prints `uRow 3`, `uRow B` (copied from the buffer) and `uRow m`.

`rcsT_computable` (time bound `tb 18`) follows from `FunBridge.computable_of_cmd_code`;
`sat_le_rcs_of` composes it with the unary 3-PARTITION reduction `tpup_F ∘ DMI`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.RCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.NumTS
  Pnp.Karp.ThreeDM Pnp.Karp.MinSumSq

def rcp_mid : Cmd :=
  .seq (copyVia 1 9 3) (.seq srp_cntL (.seq (copyVia 9 1 3) (.seq srp_div (drain 2))))

def rcp_post : Cmd :=
  .seq (pushList 0 (rv (uRow 3 ++ [sep]))) (.seq (copyVia 2 0 3)
    (.seq (pushList 0 (rv [sep])) (.seq (fpup_unL 8 0) (pushList 0 (rv [sep])))))

/-- The reduction program. -/
def rcp_redCmd : Cmd := .seq srp_pre (.seq rcp_mid (.seq msp_rowL rcp_post))

theorem rcp_out_eq (w : List SatSym) :
    msp_O (clauses w) ++ (uRow 3 ++ [sep]) ++ uRow ((clauses w).getLastD []).length ++ [sep] ++
      uRow ((clauses w).dropLast.length / 3) ++ [sep] = rcsT w := by
  simp [rcsT, msp_O, List.flatMap_append]

set_option maxHeartbeats 4000000 in
theorem rcp_exec_redCmd (x : Str) : ∃ σ', ExecLe rcp_redCmd (init [x]).stk (.norm σ')
    (10000 * (x.length + 2) ^ 4) ∧ σ' 0 = ((rcsT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have q4 := srp_ex_div [] code (rv (uRow B)) [] [] [] code k []
  simp only [List.append_nil] at q4
  have q5 := srp_ex_dr2 [] code (rv (uRow B)) [] [] [] [] (List.replicate m false) code
  have q6 := msp_ex_rowL n [] [] [] [] (List.replicate m false) code rows [] hrows
  simp only [rv_nil, List.nil_append] at q6
  set E1 := msp_O rows
  have q7 := srp_ex_em [] (rv (uRow B)) [] [] [] [] (List.replicate m false) code E1
    (uRow 3 ++ [sep])
  have q8 := srp_ex_cp (rv (E1 ++ (uRow 3 ++ [sep]))) [] (rv (uRow B)) [] [] [] []
    (List.replicate m false) code (a := 2) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at q8
  have q9 := srp_ex_em [] (rv (uRow B)) [] [] [] [] (List.replicate m false) code
    (E1 ++ (uRow 3 ++ [sep]) ++ uRow B) [sep]
  have q10 := fpup_ex_unL (a := 8) (d := 0) (by decide) _
    (srp_st (rv (E1 ++ (uRow 3 ++ [sep]) ++ uRow B ++ [sep])) [] (rv (uRow B)) [] [] [] []
      (List.replicate m false) code) rfl
  simp only [srp_u8, srp_u0, srp_st8, srp_st0, List.length_replicate] at q10
  rw [show rv (uRow m) ++ rv (E1 ++ (uRow 3 ++ [sep]) ++ uRow B ++ [sep]) =
    rv (E1 ++ (uRow 3 ++ [sep]) ++ uRow B ++ [sep] ++ uRow m) from (rv_append _ _).symm] at q10
  have q11 := srp_ex_em [] (rv (uRow B)) [] [] [] [] [] code
    (E1 ++ (uRow 3 ++ [sep]) ++ uRow B ++ [sep] ++ uRow m) [sep]
  have hall := q0.seq_norm ((q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))).seq_norm
    (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm q11))))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [srp_st1, srp_st2, srp_st4, srp_st5, srp_st6, srp_st8, srp_st9, fpup_len_rv_uRow,
      List.length_replicate, List.length_cons, List.length_nil, List.length_reverse,
      length_flatMap_ic, rv, uRow, List.length_replicate, List.length_append]
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (rows.length + 1) * (30 * n + 40) ≤ (n + 1) * (30 * n + 40) :=
      Nat.mul_le_mul_right _ (by omega)
    have e5 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  · rw [srp_st0, ← rcp_out_eq w]
    simp only [List.append_assoc]
    rfl

theorem rcp_T_le (n : ℕ) : 10000 * (n + 2) ^ 4 ≤ tb 18 n := by
  unfold tb
  have hm : 2 ^ 14 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  have e : (n + 2) ^ 18 = (n + 2) ^ 14 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 10000 ≤ (n + 2) ^ 14 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`rcsT` is polynomial-time computable.** -/
theorem rcsT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    rcsT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    rcp_redCmd 0 18 (fun x => rcsT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := rcp_exec_redCmd x
      exact ⟨σ', h1.mono (rcp_T_le _), h2⟩)
    rcsT (fun t => (congrArg rcsT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ unary RESOURCE CONSTRAINED SCHEDULING** (official polynomial-time many-one
reducibility), via `rcsT ∘ tpup_F ∘ DMI`, given the correctness of the reduction instance
`RCSI`. -/
theorem sat_le_rcs_of (h : ∀ w, SATLang w ↔ RCSLang (RCSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang RCSLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := tpup_F_computable
  obtain ⟨hf⟩ := rcsT_computable
  refine ⟨rcsT ∘ (tpup_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, tpup_F_DMI]
  exact h w

end Pnp.Karp.RCS
