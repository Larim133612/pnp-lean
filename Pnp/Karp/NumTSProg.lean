import Pnp.Karp.NumTSProgA
import Pnp.Karp.NumDMProg

/-!
# The unary NUMERICAL MATCHING WITH TARGET SUMS reduction program and
unary NUMERICAL 3DM ≤ₚ unary NUMERICAL MATCHING WITH TARGET SUMS

`ntp_redCmd`, on the bit string `x` on stack `0`, prints `nmtT u` (`u = dec2 x`,
`Pnp/Karp/NumTS.lean`) on stack `0`.  With `rows = clauses u`, `N = |u|`, `B` the length of the
last row:

1. `ntp_pre`: `parseLoop`, `marks 4 8 3`, `trimC 4`, `move 4 1` (stack `1` holds the code of
   the rows), `fpup_half 8 9`, `fpup_unL 9 10` (`rv (uRow N)`), moved to stack `6`;
2. `ntp_mid`: copy the input to stack `9`, read all rows (`srp_cntL`, the last row `B` stays
   in the buffer), restore the input, `rv (uRow (B + N))` on stack `5`;
3. `ntp_rowL` (`Pnp/Karp/NumTSProgA.lean`) prints the transformed rows.

`nmtT_computable` (time bound `tb 12`) follows from `FunBridge.computable_of_cmd_code`;
`ndm_le_nmt_of` composes it with the unary NUMERICAL 3DM reduction `ndp_F ∘ DMI`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.NumTS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.ThreeDM
  Pnp.Karp.NumDM

/-- The preparation phase. -/
def ntp_pre : Cmd :=
  .seq parseLoop (.seq (marks 4 8 3) (.seq (trimC 4) (.seq (move 4 1) (.seq (fpup_half 8 9)
    (.seq (fpup_unL 9 10) (.seq (copyVia 10 6 3) (drain 10)))))))

def ntp_mid : Cmd :=
  .seq (copyVia 1 9 3) (.seq srp_cntL (.seq (copyVia 9 1 3) (.seq (copyVia 6 5 3)
    (.seq (copyVia 2 5 3) (drain 2)))))

/-- The reduction program. -/
def ntp_redCmd : Cmd := .seq ntp_pre (.seq ntp_mid ntp_rowL)

set_option maxHeartbeats 1000000 in
theorem ntp_ex_pre (x : Str) :
    ExecLe ntp_pre (init [x]).stk
      (.norm (srp_st [] (fpup_code (clauses (FunBridge.dec2 x))) [] [] []
        (rv (uRow (FunBridge.dec2 x).length)) [] [] []))
      (400 * x.length + 200) := by
  set w := FunBridge.dec2 x
  set N := w.length
  have hwx : N ≤ x.length := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := ExecLe.of (exec_marks (a := 4) (d := 8) (t := 3) (by decide) (by decide)
    (by decide) σ1 (by simp [σ1, he]))
  set σ2 := update σ1 8 (List.replicate (σ1 4).length true ++ σ1 8)
  have p3 := exec_trimC_word 4 w σ2 (by simp [σ2, σ1, he])
  set σ3 := update σ2 4 (((trunc w).flatMap ic).reverse)
  have p4 := ExecLe.of (exec_move (a := 4) (b := 1) (by decide) _ σ3 rfl)
  set σ4 := update (update σ3 4 []) 1 ((σ3 4).reverse ++ σ3 1)
  have l1 : (σ1 4).length = 2 * N := by
    simp only [σ1, update_self, List.length_append, List.length_reverse, length_flatMap_ic,
      he 4 (by decide), List.length_nil, Nat.add_zero]; rfl
  have h18 : σ1 8 = [] := by simp [σ1, he]
  have p5 := fpup_ex_half (a := 8) (d := 9) (by decide) true N σ4
    (by simp [σ4, σ3, σ2, l1, h18])
  set σ5 := update (update σ4 8 []) 9 (List.replicate N false ++ σ4 9)
  have p6 := fpup_ex_unL (a := 9) (d := 10) (by decide) _ σ5 rfl
  set σ6 := update (update σ5 9 []) 10 (rv (uRow (σ5 9).length) ++ σ5 10)
  have h6 : σ6 10 = rv (uRow N) := by simp [σ6, σ5, σ4, σ3, σ2, σ1, he]
  have h63 : σ6 3 = [] := by simp [σ6, σ5, σ4, σ3, σ2, σ1, he]
  have p7 := ExecLe.of (exec_copyVia (a := 10) (b := 6) (t := 3) (by decide) (by decide)
    (by decide) σ6 h63)
  set σ7 := update σ6 6 (σ6 10 ++ σ6 6)
  have p8 := ExecLe.of (exec_drain 10 _ σ7 rfl)
  have h66 : σ6 6 = [] := by simp [σ6, σ5, σ4, σ3, σ2, σ1, he]
  have v6 : σ7 6 = rv (uRow N) := by simp only [σ7, update_self, h6, h66, List.append_nil]
  have hfin : update σ7 10 [] =
      srp_st [] (fpup_code (clauses w)) [] [] [] (rv (uRow N)) [] [] [] := by
    funext j
    by_cases j6 : j = 6
    · subst j6; rw [update_of_ne (by decide), v6]; rfl
    by_cases hj : j < 11
    · interval_cases j <;> first | (exfalso; omega) |
        simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, he, srp_st, h6, fpup_code, trunc]
    · simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, srp_st, update_apply,
        he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega,
        show j ≠ 8 by omega, show j ≠ 9 by omega, show j ≠ 10 by omega]
  rw [hfin] at p8
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm (p5.seq_norm (p6.seq_norm
    (p7.seq_norm p8))))))).mono ?_
  have l3 : (σ3 4).length = 2 * (trunc w).length := by
    simp only [σ3, update_self, List.length_reverse, length_flatMap_ic]
  have l5 : (σ5 9).length = N := by simp [σ5, σ4, σ3, σ2, σ1, he]
  have l6 : (σ6 10).length = 2 * N := by rw [h6, fpup_len_rv_uRow]
  have l7 : (σ7 10).length = 2 * N := by
    simp only [σ7, update_of_ne (show (10:ℕ) ≠ 6 by decide)]; exact l6
  rw [l1, l3, l5, l6, l7]
  omega

theorem ntp_out_eq (w : List SatSym) :
    ntp_O (((clauses w).getLastD []).length + w.length) w.length (clauses w) = nmtT w := by
  rw [ntp_O_eq _ _ _ 0 rfl]; rfl

set_option maxHeartbeats 2000000 in
theorem ntp_exec_redCmd (x : Str) : ∃ σ', ExecLe ntp_redCmd (init [x]).stk (.norm σ')
    (1000 * (x.length + 2) ^ 2) ∧ σ' 0 = ((nmtT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set n := x.length
  set N := w.length
  have hwx : N ≤ n := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have hrows : ∀ r ∈ clauses w, sep ∉ r ∧ r.length ≤ n := fun r hr =>
    ⟨sep_not_mem_clauses w r hr, by
      have := tpp_len_le (clauses w) r hr
      have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
      omega⟩
  have hrows2 : ∀ r ∈ clauses w, sep ∉ r ∧ r.length ≤ 2 * n := fun r hr =>
    ⟨(hrows r hr).1, by have := (hrows r hr).2; omega⟩
  have hcl : (clauses w).length ≤ n := by
    have := tpp_cnt_le (clauses w)
    have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
    omega
  have hcode : (fpup_code (clauses w)).length ≤ 2 * n := by
    have : (fpup_code (clauses w)).length = 2 * (trunc w).length := by
      unfold fpup_code trunc; exact length_flatMap_ic _
    omega
  set rows := clauses w with hrw
  set code := fpup_code rows
  set B := (rows.getLastD []).length
  set k := rows.dropLast.length
  have hB : B ≤ n := by
    rcases rows.eq_nil_or_concat with h | ⟨L, c, h⟩
    · simp [B, h]
    · have := (hrows c (by rw [h]; simp)).2
      simpa [B, h, List.getLastD_eq_getLast?] using this
  have hk : k ≤ n := by
    have : k ≤ rows.length := by simp [k]
    omega
  have q0 := ntp_ex_pre x
  have q1 := srp_ex_cp [] code [] [] [] (rv (uRow N)) [] [] [] (a := 1) (b := 9) (by decide)
    (by decide) (by decide)
  simp only [srp_u9, srp_st1, srp_st9, List.append_nil] at q1
  have q2 := srp_ex_cntL n [] [] (rv (uRow N)) [] [] code rows [] hrows
  simp only [List.append_nil] at q2
  have q3 := srp_ex_cp [] [] (rv (uRow B)) (List.replicate k false) [] (rv (uRow N)) [] [] code
    (a := 9) (b := 1) (by decide) (by decide) (by decide)
  simp only [srp_u1, srp_st1, srp_st9, List.append_nil] at q3
  have q4 := srp_ex_cp [] code (rv (uRow B)) (List.replicate k false) [] (rv (uRow N)) [] []
    code (a := 6) (b := 5) (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st6, srp_st5, List.append_nil] at q4
  have q5 := srp_ex_cp [] code (rv (uRow B)) (List.replicate k false) (rv (uRow N))
    (rv (uRow N)) [] [] code (a := 2) (b := 5) (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st2, srp_st5, ← fpup_rv_uRow_add] at q5
  have q6 := srp_ex_dr2 [] code (rv (uRow B)) (List.replicate k false) (rv (uRow (B + N)))
    (rv (uRow N)) [] [] code
  have q7 := ntp_ex_rowL (B + N) N (2 * n) (by omega) (by omega) (List.replicate k false) []
    code rows [] hrows2
  simp only [rv_nil, List.nil_append] at q7
  have hall := q0.seq_norm ((q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm
    (q5.seq_norm q6))))).seq_norm q7)
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [srp_st1, srp_st2, srp_st6, srp_st9, fpup_len_rv_uRow]
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (rows.length + 1) * (100 * (2 * n) + 100) ≤ (n + 1) * (100 * (2 * n) + 100) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · rw [srp_st0, ← ntp_out_eq w]
    rfl

theorem ntp_T_le (n : ℕ) : 1000 * (n + 2) ^ 2 ≤ tb 12 n := by
  unfold tb
  have hm : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 12 = (n + 2) ^ 10 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`nmtT` is polynomial-time computable.** -/
theorem nmtT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    nmtT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    ntp_redCmd 0 12 (fun x => nmtT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := ntp_exec_redCmd x
      exact ⟨σ', h1.mono (ntp_T_le _), h2⟩)
    nmtT (fun t => (congrArg nmtT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ unary NUMERICAL MATCHING WITH TARGET SUMS** (official polynomial-time many-one
reducibility), via `nmtT ∘ ndp_F ∘ DMI`, given the correctness of the two reductions. -/
theorem ndm_le_nmt_of (h : ∀ w, NDMLang (NDI w) ↔ NMTLang (NMTI w))
    (hs : ∀ w, SATLang w ↔ NDMLang (NDI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang NMTLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := ndp_F_computable
  obtain ⟨hf⟩ := nmtT_computable
  refine ⟨nmtT ∘ (ndp_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ndp_F_DMI]
  exact (hs w).trans (h w)

end Pnp.Karp.NumTS
