import Pnp.Karp.PathPartProgB
import Pnp.Karp.ThreeDMProg

/-!
# The PARTITION INTO PATHS OF LENGTH 2 reduction program and SAT ≤ₚ PARTITION INTO P₃

`ppp_redCmd`, on the bit string `x` on stack `0`, prints `ppT u` (`u = dec2 x`) on stack `0`.
With `rows = clauses u`, `N = |rows.headD []|`, `rs = rows.tail`:

1. `srp_pre`: stack `1` holds the code of the rows;
2. `fpup_rdRow`, `copyVia 2 4 3`, `drain 2`: `rv (uRow N)` on stack `4`;
3. `ptp_un [sep]` prints the `N` empty element rows;
4. `ppp_rowL` prints the gadget of every row of `rs` (`Pnp/Karp/PathPartProgB.lean`).

`ppT_computable` (time bound `tb 16`) follows from `FunBridge.computable_of_cmd_code`;
`sat_le_pp_of` composes it with the X3C reduction program (`mg_computable 3`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PathPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.ThreeDM
  Pnp.Karp.PartTri

/-- The reduction program. -/
def ppp_redCmd : Cmd :=
  .seq srp_pre (.seq fpup_rdRow (.seq (copyVia 2 4 3) (.seq (drain 2) (.seq (copyVia 4 8 3)
    (.seq (ptp_un [sep]) ppp_rowL)))))

theorem ppp_rep_nil : ∀ N : ℕ,
    (List.replicate N ([] : List SatSym)).flatMap (· ++ [sep]) = (List.replicate N [sep]).flatten
  | 0 => rfl
  | N + 1 => by simp [List.replicate_succ, ppp_rep_nil N]

theorem ppp_G_eq (N : ℕ) : ∀ (rs : List (List SatSym)) (i : ℕ),
    ((List.range rs.length).flatMap (fun j => PathPart.gad N (i + j) (rs.getD j []))).flatMap
      (· ++ [sep]) = ppp_G N i rs
  | [], i => rfl
  | r :: rs, i => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_append]
    simp only [ppp_G, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    rw [← ppp_G_eq N rs (i + 1)]
    congr 3
    funext j
    rw [show i + j.succ = i + 1 + j by omega]

theorem ppp_PPW (N : ℕ) (rs : List (List SatSym)) :
    PPW N rs = (List.replicate N [sep]).flatten ++ ppp_G N 0 rs := by
  rw [PPW, ppRows, List.flatMap_append, ppp_rep_nil, ← ppp_G_eq N rs 0]
  simp only [Nat.zero_add]

theorem ppp_ppT (w : List SatSym) :
    ppT w = PPW ((clauses w).headD []).length (clauses w).tail := by
  unfold ppT
  cases clauses w with
  | nil => simp [PPW, ppRows]
  | cons u rs => rfl

theorem ppp_ex_hd (rows : List (List SatSym)) (h : ∀ r ∈ rows, sep ∉ r) :
    ExecLe fpup_rdRow (srp_st [] (fpup_code rows) [] [] [] [] [] [] [])
      (.norm (srp_st [] (fpup_code rows.tail) (rv (uRow (rows.headD []).length)) [] [] [] [] [] []))
      (6 * (rows.headD []).length + 4) := by
  cases rows with
  | nil =>
    exact (fpup_ex_rdRow_nil _ rfl).cast (by simp [uRow]) (by simp)
  | cons u rs =>
    have h1 := fpup_ex_rdRow u (fpup_code rs) (srp_st [] (fpup_code (u :: rs)) [] [] [] [] [] [] [])
      (h u List.mem_cons_self) (by rw [fpup_code_cons]; rfl)
    rw [srp_u1, srp_u2] at h1
    exact h1.cast (by simp) le_rfl

set_option maxHeartbeats 1000000 in
theorem ppp_exec_redCmd (x : Str) : ∃ σ', ExecLe ppp_redCmd (init [x]).stk (.norm σ')
    (10000 * (x.length + 2) ^ 2) ∧ σ' 0 = ((ppT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  set rows := clauses w with hrw
  set N := (rows.headD []).length
  set rs := rows.tail
  have hN : N ≤ n := by
    cases hr : rows with
    | nil => simp [N, hr]
    | cons u t =>
      have := (hrows u (by rw [hr]; exact List.mem_cons_self)).2
      simpa [N, hr] using this
  have hrs : ∀ r ∈ rs, sep ∉ r ∧ r.length ≤ n := fun r hr => hrows r (List.mem_of_mem_tail hr)
  have hrsl : rs.length ≤ n := by simp [rs]; omega
  have q0 := srp_ex_pre x
  have q1 := ppp_ex_hd rows (fun r hr => (hrows r hr).1)
  have q2 := srp_ex_cp [] (fpup_code rs) (rv (uRow N)) [] [] [] [] [] [] (a := 2) (b := 4)
    (by decide) (by decide) (by decide)
  simp only [srp_u4, srp_st2, srp_st4, List.append_nil] at q2
  have q3 := srp_ex_dr2 [] (fpup_code rs) (rv (uRow N)) (rv (uRow N)) [] [] [] [] []
  have q4 := srp_ex_cp [] (fpup_code rs) [] (rv (uRow N)) [] [] [] [] [] (a := 4) (b := 8)
    (by decide) (by decide) (by decide)
  simp only [srp_u8, srp_st4, srp_st8, List.append_nil] at q4
  have q5 := ptp_ex_un [sep] (fpup_code rs) [] (rv (uRow N)) [] [] [] [] N []
  rw [rv_nil] at q5
  have q6 := ppp_ex_rowL N n hN rs 0 ((List.replicate N [sep]).flatten) hrs (by omega)
  have e0 : rv (uRow (9 * 0)) = [] := by simp [uRow]
  rw [e0] at q6
  have hall := q0.seq_norm (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm
    (q5.seq_norm q6)))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]
    have e1 : (rs.length + 1) * (5000 * n + 500) ≤ (n + 1) * (5000 * n + 500) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · rw [srp_st0, ppp_ppT, ← hrw, ppp_PPW]
    rfl

theorem ppp_T_le (n : ℕ) : 10000 * (n + 2) ^ 2 ≤ tb 16 n := by
  unfold tb
  have hm : 2 ^ 14 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  have e : (n + 2) ^ 16 = (n + 2) ^ 14 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 10000 ≤ (n + 2) ^ 14 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`ppT` is polynomial-time computable.** -/
theorem ppT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    ppT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    ppp_redCmd 0 16 (fun x => ppT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := ppp_exec_redCmd x
      exact ⟨σ', h1.mono (ppp_T_le _), h2⟩)
    ppT (fun t => (congrArg ppT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ PARTITION INTO PATHS OF LENGTH 2** (official polynomial-time many-one
reducibility), via
`ppT ∘ X3I`, given the correctness of the reduction instance `PPI`. -/
theorem sat_le_pp_of (h : ∀ w, SATLang w ↔ PPLang (PPI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang PPLang := by
  obtain ⟨hx⟩ := mg_computable 3 (by norm_num) X3I mg_X3I
  obtain ⟨hp⟩ := ppT_computable
  exact ⟨ppT ∘ X3I, Pnp.TM2Comp.comp hx hp, fun w => h w⟩

end Pnp.Karp.PathPart
