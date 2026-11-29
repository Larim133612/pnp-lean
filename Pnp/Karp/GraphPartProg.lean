import Pnp.Karp.GraphPartProgC
import Pnp.Karp.CliqueRed

/-!
# The GRAPH PARTITIONING reduction program and SAT ≤ₚ GRAPH PARTITIONING

`gpp_redCmd`, on the bit string `x` on stack `0`, prints `gpp_T u` (`u = dec2 x`) on stack `0`
(state `gst`, `Pnp/Karp/GraphPartProgA.lean`).  `gpp_T` is `gpT` with the bound row `Bv`
replaced by `uRow |Bv|`; on the 3-PARTITION instances `TPUI w` (whose rows are all unary) the two
agree (`gpp_T_TPUI`).  With `rows = clauses u`, `B` the length of the last row and `N` the total
length of the others:

1. `srp_pre`: stack `1` holds the code of the rows; `gpp_phB`: save it on stack `8`, sum the
   row lengths (`gpp_sumL`: counter `N` on stack `4`, `rv (uRow B)` in the buffer), restore it;
2. `gpp_phC`: print `uRow B`; `N - B` (`gpp_sub`), `(N - B) N` (`gpp_mul`), its half (`gpp_h`),
   printed in unary; `uRow N`; the `N` weight rows `[pos]` (`gpp_rep`);
3. `gpp_phD`: the complete-graph pairs `pairsE 0 N` (`gpp_pe`, `Pnp/Karp/GraphPartProgB.lean`);
4. `gpp_itL`: the pairs inside every group, `grpE 0 I` (`Pnp/Karp/GraphPartProgC.lean`).

`gpp_T_computable` (time `O(|x|⁴)`, bound `tb 12`) follows from
`FunBridge.computable_of_cmd_code`; `sat_le_gp_of` composes it with the unary 3-PARTITION
reduction `tpup_F ∘ DMI`, exactly as `BinPackU.sat_le_bpu_of`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.Partition Pnp.Karp.SeqRD
  Pnp.Karp.ThreeDM

/-- `gpT` with the bound row replaced by its unary form. -/
def gpp_T (x : List SatSym) : List SatSym :=
  (gpRows (clauses x).dropLast (uRow ((clauses x).getLastD []).length)).flatMap (· ++ [sep])

theorem gpp_T_gen (L : List (List SatSym)) (b : ℕ) (hL : ∀ c ∈ L, sep ∉ c) :
    gpp_T ((L ++ [uRow b]).flatMap (· ++ [sep])) = gpT ((L ++ [uRow b]).flatMap (· ++ [sep])) := by
  have hc : clauses ((L ++ [uRow b]).flatMap (· ++ [sep])) = L ++ [uRow b] := by
    refine clauses_flatMap _ (fun c hc => ?_)
    rcases List.mem_append.1 hc with h | h
    · exact hL c h
    · rw [List.mem_singleton.1 h]; simp [uRow]
  unfold gpp_T gpT
  rw [hc, List.getLastD_concat, List.getLast?_concat]
  simp [uRow]

theorem gpp_T_TPUI (w : List SatSym) : gpp_T (TPUI w) = gpT (TPUI w) := by
  unfold TPUI TPUW
  refine gpp_T_gen _ _ (fun c hc => ?_)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
  simp [uRow]

/-! ## The program -/

def gpp_phB : Cmd := .seq (copyVia 1 8 3) (.seq gpp_sumL (copyVia 8 1 3))

def gpp_phC : Cmd :=
  .seq (copyVia 2 0 3) (.seq (pushList 0 (rv [sep])) (.seq (copyVia 4 5 3) (.seq (gpp_sub 2 5)
    (.seq (gpp_mul 5 4 6) (.seq (gpp_h 6 7) (.seq (fpup_unL 7 0) (.seq (pushList 0 (rv [sep]))
    (.seq (copyVia 4 7 3) (.seq (fpup_unL 7 0) (.seq (pushList 0 (rv [sep]))
    (.seq (copyVia 4 7 3) (gpp_rep 7 [pos, sep]))))))))))))

def gpp_phD : Cmd := .seq (copyVia 4 10 3) (.seq gpp_pe (drain 9))

/-- The reduction program. -/
def gpp_redCmd : Cmd := .seq srp_pre (.seq gpp_phB (.seq gpp_phC (.seq gpp_phD gpp_itL)))

theorem gpp_flat_rep (b : Bool) (m : ℕ) : ∀ k : ℕ,
    (List.replicate k (List.replicate m b)).flatten = List.replicate (k * m) b
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, gpp_flat_rep b m k, List.replicate_append_replicate]
    congr 1; ring

theorem gpp_rep_pos : ∀ N : ℕ,
    (List.replicate N [pos, sep]).flatten = (List.replicate N [pos]).flatMap (· ++ [sep])
  | 0 => rfl
  | N + 1 => by
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatMap_cons,
      gpp_rep_pos N]; rfl

theorem gpp_sum_le : ∀ rows : List (List SatSym),
    (rows.dropLast.map List.length).sum ≤ (rows.flatMap (· ++ [sep])).length
  | [] => by simp
  | [r] => by simp
  | r :: r' :: rs => by
    have ih := gpp_sum_le (r' :: rs)
    simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append] at ih ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem gpp_st_pre (code : Str) :
    srp_st [] code [] [] [] [] [] [] [] = gst [] code [] [] [] [] [] [] [] [] [] [] := by
  funext j
  by_cases hj : j = 1
  · subst hj; rfl
  · simp [srp_st, gst, hj]

theorem gpp_out_eq (w : List SatSym) (N B : ℕ) (hN : N = ((clauses w).dropLast.map List.length).sum)
    (hB : B = ((clauses w).getLastD []).length) :
    uRow B ++ [sep] ++ uRow ((N - B) * N / 2) ++ [sep] ++ uRow N ++ [sep] ++
      (List.replicate N [pos, sep]).flatten ++ gpp_peO 0 N ++ gpp_grO 0 (clauses w).dropLast =
      gpp_T w := by
  rw [gpp_peO_eq, gpp_grO_eq, gpp_rep_pos, Nat.mul_comm (N - B) N]
  subst hN hB
  simp [gpp_T, gpRows, List.flatMap_append, uRow]

set_option maxHeartbeats 4000000 in
theorem gpp_exec_redCmd (x : Str) : ∃ σ', ExecLe gpp_redCmd (init [x]).stk (.norm σ')
    (100000 * (x.length + 2) ^ 4) ∧ σ' 0 = ((gpp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have hNn : ((clauses w).dropLast.map List.length).sum ≤ n := by
    have := gpp_sum_le (clauses w)
    have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
    omega
  set rows := clauses w with hrw
  set code := fpup_code rows
  set B := (rows.getLastD []).length with hBdef
  set N := (rows.dropLast.map List.length).sum with hNdef
  have hB : B ≤ n := by
    rcases rows.eq_nil_or_concat with h | ⟨L, c, h⟩
    · simp [B, h]
    · have := (hrows c (by rw [h]; simp)).2
      simpa [B, h, List.getLastD_eq_getLast?] using this
  -- the phases
  have q0 := srp_ex_pre x
  rw [gpp_st_pre] at q0
  have q1 := gpp_ex_cp code [] [] [] [] [] [] [] [] [] [] (a := 1) (d := 8) (by decide)
    (by decide) (by decide) []
  simp only [gst_u8, gst1, gst8, List.append_nil] at q1
  have q2 := gpp_ex_sumL n [] [] [] [] code [] [] [] [] rows 0 hrows
  simp only [List.replicate_zero, Nat.add_zero] at q2
  have q3 := gpp_ex_cp [] (rv (uRow B)) (List.replicate N false) [] [] [] code [] [] [] []
    (a := 8) (d := 1) (by decide) (by decide) (by decide) []
  simp only [gst_u1, gst1, gst8, List.append_nil] at q3
  have q4 := gpp_ex_cp code (rv (uRow B)) (List.replicate N false) [] [] [] code [] [] [] []
    (a := 2) (d := 0) (by decide) (by decide) (by decide) []
  simp only [gst_u0, gst2, gst0, List.append_nil] at q4
  have q5 := gpp_ex_em code (rv (uRow B)) (List.replicate N false) [] [] [] code [] [] [] []
    (uRow B) [sep]
  have q6 := gpp_ex_cp code (rv (uRow B)) (List.replicate N false) [] [] [] code [] [] [] []
    (a := 4) (d := 5) (by decide) (by decide) (by decide) (rv (uRow B ++ [sep]))
  simp only [gst_u5, gst4, gst5, List.append_nil] at q6
  have q7 := gpp_ex_sub (a := 2) (d := 5) (by decide) _ N
    (gst (rv (uRow B ++ [sep])) code (rv (uRow B)) (List.replicate N false)
      (List.replicate N false) [] [] code [] [] [] []) rfl rfl
  simp only [gst_u2, gst_u5, gst2, fpup_len_rv_uRow,
    Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)] at q7
  have q8 := gpp_ex_mul (a := 5) (s := 4) (d := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _
    (gst (rv (uRow B ++ [sep])) code [] (List.replicate N false)
      (List.replicate (N - B) false) [] [] code [] [] [] []) rfl rfl
  simp only [gst_u5, gst_u6, gst4, gst5, gst6, List.length_replicate, List.append_nil,
    gpp_flat_rep] at q8
  have q9 := gpp_ex_h (a := 6) (d := 7) (by decide) _
    (gst (rv (uRow B ++ [sep])) code [] (List.replicate N false) []
      (List.replicate ((N - B) * N) false) [] code [] [] [] []) rfl
  simp only [gst_u6, gst_u7, gst6, gst7, List.length_replicate, List.append_nil] at q9
  have q10 := fpup_ex_unL (a := 7) (d := 0) (by decide) _
    (gst (rv (uRow B ++ [sep])) code [] (List.replicate N false) [] []
      (List.replicate ((N - B) * N / 2) false) code [] [] [] []) rfl
  simp only [gst_u7, gst_u0, gst0, gst7, List.length_replicate, ← rv_append] at q10
  have q11 := gpp_ex_em code [] (List.replicate N false) [] [] [] code [] [] [] []
    (uRow B ++ [sep] ++ uRow ((N - B) * N / 2)) [sep]
  have q12 := gpp_ex_cp code [] (List.replicate N false) [] [] [] code [] [] [] []
    (a := 4) (d := 7) (by decide) (by decide) (by decide)
    (rv (uRow B ++ [sep] ++ uRow ((N - B) * N / 2) ++ [sep]))
  simp only [gst_u7, gst4, gst7, List.append_nil] at q12
  have q13 := fpup_ex_unL (a := 7) (d := 0) (by decide) _
    (gst (rv (uRow B ++ [sep] ++ uRow ((N - B) * N / 2) ++ [sep])) code []
      (List.replicate N false) [] [] (List.replicate N false) code [] [] [] []) rfl
  simp only [gst_u7, gst_u0, gst0, gst7, List.length_replicate, ← rv_append] at q13
  have q14 := gpp_ex_em code [] (List.replicate N false) [] [] [] code [] [] [] []
    (uRow B ++ [sep] ++ uRow ((N - B) * N / 2) ++ [sep] ++ uRow N) [sep]
  set E1 := uRow B ++ [sep] ++ uRow ((N - B) * N / 2) ++ [sep] ++ uRow N ++ [sep]
  have q15 := gpp_ex_cp code [] (List.replicate N false) [] [] [] code [] [] [] []
    (a := 4) (d := 7) (by decide) (by decide) (by decide) (rv E1)
  simp only [gst_u7, gst4, gst7, List.append_nil] at q15
  have q16 := gpp_ex_rep (a := 7) (by decide) [pos, sep] _
    (gst (rv E1) code [] (List.replicate N false) [] [] (List.replicate N false) code [] [] []
      []) E1 rfl rfl
  simp only [gst_u7, gst_u0, gst7, List.length_replicate] at q16
  set E2 := E1 ++ (List.replicate N [pos, sep]).flatten
  have q17 := gpp_ex_cp code [] (List.replicate N false) [] [] [] code [] [] [] []
    (a := 4) (d := 10) (by decide) (by decide) (by decide) (rv E2)
  simp only [gst_u10, gst4, gst10, List.append_nil] at q17
  have q18 := gpp_ex_pe code [] (List.replicate N false) [] [] [] code n N 0 E2 (by omega)
  simp only [show rv (uRow 0) = [] from rfl, Nat.zero_add] at q18
  have q19 := (ExecLe.of (exec_drain 9 _ (gst (rv (E2 ++ gpp_peO 0 N)) code []
    (List.replicate N false) [] [] [] code (rv (uRow N)) [] [] []) rfl))
  simp only [gst_u9] at q19
  have q20 := gpp_ex_itL n (List.replicate N false) [] [] [] code rows 0 (E2 ++ gpp_peO 0 N)
    hrows (by omega)
  simp only [show rv (uRow 0) = [] from rfl, Nat.zero_add] at q20
  have hall := q0.seq_norm ((q1.seq_norm (q2.seq_norm q3)).seq_norm
    ((q4.seq_norm (q5.seq_norm (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm
      (q10.seq_norm (q11.seq_norm (q12.seq_norm (q13.seq_norm (q14.seq_norm (q15.seq_norm
      q16)))))))))))).seq_norm ((q17.seq_norm (q18.seq_norm q19)).seq_norm q20)))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [gst1, gst2, gst4, gst8, gst9, gst10, fpup_len_rv_uRow, List.length_replicate,
      List.length_cons, List.length_nil, List.append_nil, gpp_Tit]
    have hK : N - B ≤ n := by omega
    have hJ : (N - B) * N / 2 ≤ n * n :=
      le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul hK hNn)
    have e1 : (rows.length + 1) * (10 * n + 20) ≤ (n + 1) * (10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (N - B) * (5 * N + 5) ≤ n * (5 * n + 5) := Nat.mul_le_mul hK (by omega)
    have e3 : (N - B) * N ≤ n * n := Nat.mul_le_mul hK hNn
    have e4 : N * ((n + 1) * (20 * n + 50) + 30 * n + 40) ≤
        n * ((n + 1) * (20 * n + 50) + 30 * n + 40) := Nat.mul_le_mul_right _ hNn
    have e5 : (rows.length + 1) * (n * ((n + 1) * (20 * n + 50) + 30 * n + 40) + 10 * n + 20) ≤
        (n + 1) * (n * ((n + 1) * (20 * n + 50) + 30 * n + 40) + 10 * n + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have e6 : N * (2 * 2 + 2) ≤ n * 6 := by omega
    have e7 : (n + 1) * (n * ((n + 1) * (20 * n + 50) + 30 * n + 40) + 10 * n + 20) +
        (n + 1) * (10 * n + 20) + n * (5 * n + 5) + 5 * (n * n) +
        n * ((n + 1) * (20 * n + 50) + 30 * n + 40) + 200 * n + 200 ≤
        100000 * (n + 2) ^ 4 := by nlinarith [Nat.zero_le n, sq_nonneg n]
    omega
  · simp only [gst0]
    rw [← gpp_out_eq w N B hNdef hBdef]
    simp only [E2, E1, rv, List.append_assoc]
    rfl

theorem gpp_T_le (n : ℕ) : 100000 * (n + 2) ^ 4 ≤ tb 22 n := by
  unfold tb
  have hm : 2 ^ 18 ≤ (n + 2) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have e : (n + 2) ^ 22 = (n + 2) ^ 18 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 100000 ≤ (n + 2) ^ 18 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`gpp_T` is polynomial-time computable.** -/
theorem gpp_T_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    gpp_T) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    gpp_redCmd 0 22 (fun x => gpp_T (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := gpp_exec_redCmd x
      exact ⟨σ', h1.mono (gpp_T_le _), h2⟩)
    gpp_T (fun t => (congrArg gpp_T (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ GRAPH PARTITIONING** (official polynomial-time many-one reducibility), via
`gpp_T ∘ tpup_F ∘ DMI` (`= gpT ∘ TPUI = GPI` on formulas), given the correctness of the
reduction instance `GPI`. -/
theorem sat_le_gp_of (h : ∀ w, SATLang w ↔ GPLang (GPI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang GPLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := tpup_F_computable
  obtain ⟨hf⟩ := gpp_T_computable
  refine ⟨gpp_T ∘ (tpup_F ∘ DMI), Pnp.TM2Comp.comp (Pnp.TM2Comp.comp hd ht) hf, fun w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, tpup_F_DMI, gpp_T_TPUI]
  exact h w

end Pnp.Karp.GraphPart
