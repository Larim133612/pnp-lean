import Pnp.Karp.TestColl
import Pnp.Karp.ThreeDMProg

/-!
# The MINIMUM TEST COLLECTION reduction program and SAT ≤ₚ MINIMUM TEST COLLECTION

`tcp_redCmd` is the 3DM reduction program `mg_redCmd` (`Pnp/Karp/ThreeDMProg.lean`) with the
header phase `mg_hdC` replaced by `tcp_hdC`, which prints the four rows
`zero^(3q+3)`, `zero^(q+2)`, `tA q`, `tB q` (each followed by `sep`); the runs `pos^q` are
printed by a counter loop (`sg_rep`, counter register `15`, which is free at that point).
It prints `TCI w` (`tcp_exec_redCmd`) within `(n + 2)^22` steps, giving `sat_le_tc_of`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.TestColl

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM

/-! ## The header phase -/

/-- Print `v 14` symbols `pos` (counter `15`). -/
def tcp_posC : Cmd := sg_rep 14 15 (emL [pos])

/-- The header phase. -/
def tcp_hdC : Cmd :=
  .seq (mg_zsL [14, 14, 14]) (.seq (emL [zero, zero, zero, sep]) (.seq (mg_zsL [14])
  (.seq (emL [zero, zero, sep]) (.seq tcp_posC (.seq (mg_zsL [14, 14]) (.seq (emL [pos, sep])
  (.seq (mg_zsL [14]) (.seq tcp_posC (.seq (mg_zsL [14]) (emL [zero, pos, sep]))))))))))

/-- The printed header. -/
def tcp_hdP (q : ℕ) : List SatSym :=
  (List.replicate (3 * q + 3) zero :: List.replicate (q + 2) zero :: tA q :: tB q :: []).flatMap
    (· ++ [sep])

/-- Time of the header phase. -/
def tcp_tH (U : ℕ) : ℕ := 10 * (9 * U + 6) + 40

theorem tcp_em_pos {v : ℕ → ℕ} {U : ℕ} (h15 : v 15 = 0) (h11 : v 11 = 0) (h14 : v 14 ≤ U) :
    sg_Em tcp_posC v (List.replicate (v 14) pos) (9 * U + 6) :=
  (sg_em_rep (r := 14) (c := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h15 h11 (fun n => sg_em_emL [pos] (update v 15 n))).cast
    (by simp [List.flatten_replicate_singleton]) (by simp; omega)

theorem tcp_em_hd {v : ℕ → ℕ} {N m U : ℕ} (hG : mg_G v N m) (hU : 2 * (N * m) ≤ U)
    (h15 : v 15 = 0) : sg_Em tcp_hdC v (tcp_hdP (2 * (N * m))) (tcp_tH U) := by
  obtain ⟨-, -, -, -, h14, -, h7, h11, -⟩ := hG
  have hz : ∀ l : List ℕ, (∀ r ∈ l, r = 14) →
      sg_Em (mg_zsL l) v (List.replicate (mg_sum v l) zero) (l.length * (9 * U + 6) + 1) :=
    fun l hl => mg_em_zsL U h7 h11 l (fun r hr => by
      rw [hl r hr]; exact ⟨by norm_num, by norm_num, by norm_num, by omega⟩)
  have z3 := hz [14, 14, 14] (by simp)
  have z1 := hz [14] (by simp)
  have z2 := hz [14, 14] (by simp)
  have pp := tcp_em_pos h15 h11 (U := U) (by omega)
  have e1 := sg_em_emL [zero, zero, zero, sep] v
  have e2 := sg_em_emL [zero, zero, sep] v
  have e3 := sg_em_emL [pos, sep] v
  have e4 := sg_em_emL [zero, pos, sep] v
  refine (z3.seq (e1.seq (z1.seq (e2.seq (pp.seq (z2.seq (e3.seq (z1.seq (pp.seq
    (z1.seq e4)))))))))).cast ?_ ?_
  · simp only [mg_sum_cons, mg_sum_nil, h14, tcp_hdP, tA, tB, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    have r3 : List.replicate (3 * (2 * (N * m)) + 3) zero =
        List.replicate (2 * (N * m) + (2 * (N * m) + (2 * (N * m) + 0))) zero ++
          [zero, zero, zero] := by
      rw [List.replicate_add]; congr 1; ring_nf
    have r2 : List.replicate (2 * (N * m) + 2) zero =
        List.replicate (2 * (N * m) + 0) zero ++ [zero, zero] := by
      rw [List.replicate_add]; rfl
    have r4 : List.replicate (2 * (2 * (N * m))) zero =
        List.replicate (2 * (N * m) + (2 * (N * m) + 0)) zero := by congr 1; ring
    rw [r3, r2, r4]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
  · simp [tcp_tH]; omega

/-! ## The whole program -/

/-- **The test collection instance as printed by the program.** -/
theorem tcp_TCI_eq (w : List SatSym) : TCI w =
    tcp_hdP (qB w) ++ mg_ringP (qB w) (NV w) (mC w) ++
      mg_clP (qB w) (NV w * mC w) (mC w) (clauses w) ++ mg_garP (qB w) (NV w * mC w) (mC w) := by
  have h := mg_out_eq 1 w
  simp only [mg_out, List.flatMap_cons, List.append_assoc] at h
  simp only [TCI, tcp_hdP, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  rw [List.append_cancel_left (List.append_cancel_left h)]

/-- The reduction program: `mg_redCmd` with the header phase `tcp_hdC`. -/
def tcp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) (.seq (.push 5 true)
  (.seq sg_cntLoop (.seq mg_setC (.seq tcp_hdC
    (.seq mg_ringC (.seq mg_clC mg_garC)))))))))

/-- Time bound of the program. -/
def tcp_Tred (n : ℕ) : ℕ := mg_Tred n + tcp_tH (mg_U n)

set_option maxHeartbeats 1600000 in
/-- The program prints `TCI` of the decoded input. -/
theorem tcp_exec_redCmd (x : Str) : ∃ σ', ExecLe tcp_redCmd
    (init [x]).stk (.norm σ') (tcp_Tred x.length) ∧
    σ' 1 = ((TCI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set m := mC w
  set N := NV w
  set V := x.length + 1 with hVd
  set U := mg_U x.length with hUd
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hmw : m ≤ w.length := length_clauses_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hN : N = L.length + 1 := rfl
  have hNV : N ≤ V := by omega
  have hmV : m ≤ V := by omega
  have hU : 2 * (N * m) + N + m ≤ U := by
    have h1 : N * m ≤ V * V := Nat.mul_le_mul hNV hmV
    have h2 : V ≤ V * V := Nat.le_mul_of_pos_left V (by omega)
    rw [hUd, mg_U, ← hVd]; omega
  have hcnt : (L.flatMap Clique.hg).length = m := by
    simp only [L, hg_trunc, List.length_replicate]; rfl
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) =
      Clique.st2 W [] [] (rv []) fun _ => 0 := by
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, W, L]
    split_ifs <;> simp_all
  rw [e3] at p3
  -- counting
  have q1 := ex_copyW (W := W) (O := []) (rv []) (fun _ : ℕ => (0 : ℕ)) rfl
  have q2 := ex_push_reg (W := W) (O := []) (Q := W) (r := 5) (by norm_num) (rv [])
    (fun _ : ℕ => (0 : ℕ))
  obtain ⟨v1, c1, c2, c3, q3⟩ := sg_ex_cnt W [] L []
    (update (fun _ : ℕ => (0 : ℕ)) 5 ((fun _ : ℕ => (0 : ℕ)) 5 + 1))
  have v1_5 : v1 5 = N := by rw [c2]; simp [hN]; omega
  have v1_9 : v1 9 = m := by rw [c3, hcnt]; simp
  have v1_o : ∀ r, r ≠ 5 → r ≠ 9 → v1 r = 0 := fun r a b => by rw [c1 r a b]; simp [a]
  -- the phases
  obtain ⟨v2, hG2, f2, q4⟩ := mg_ex_set N m U hU W [] [] [] v1 v1_5 v1_9 v1_o
  have q5 := tcp_em_hd hG2 (U := U) (by omega)
    (by rw [f2 15 (by omega) (by omega) (by omega) (by omega), v1_o 15 (by omega) (by omega)])
    W [] [] []
  set E1 := [] ++ tcp_hdP (2 * (N * m))
  obtain ⟨v3, f3, q6⟩ := mg_ex_ring N m U hU W [] [] E1 v2 hG2 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [f2 r (by omega) (by omega) (by omega) (by omega), v1_o r (by omega) (by omega)])
  set E2 := E1 ++ mg_ringP (2 * (N * m)) N m
  have hG3 : mg_G v3 N m := mg_G_out [15, 16, 17, 18, 19, 20] hG2 f3 (by decide)
  obtain ⟨v4, f4, q7⟩ := mg_ex_cl N m U hU W [] (clauses w)
    (fun c hc => by
      refine ⟨sep_not_mem_clauses w c hc, ?_⟩
      have := Ham.hg_len_le_flatMap hc
      simp only [N, NV, trunc] at this ⊢; omega)
    rfl rfl (by rw [hW, hN]; omega) E2 v3 hG3 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [f3 r (by simp; omega), f2 r (by omega) (by omega) (by omega) (by omega),
      v1_o r (by omega) (by omega)])
  set E3 := E2 ++ mg_clP (2 * (N * m)) (N * m) m (clauses w)
  have hG4 : mg_G v4 N m := mg_G_out [21, 22, 23, 24, 33] hG3 f4 (by decide)
  obtain ⟨v5, q8⟩ := mg_ex_gar N m U hU W [] [] E3 v4 hG4 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [f4 r (by simp; omega), f3 r (by simp; omega),
      f2 r (by omega) (by omega) (by omega) (by omega), v1_o r (by omega) (by omega)])
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm (q2.seq_norm
    (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm (q7.seq_norm q8)))))))))).cast rfl ?_, ?_⟩
  · have tσ : (σ2 4).length = W.length := by simp [σ2, W]
    rw [tσ, hW]
    unfold tcp_Tred mg_Tred
    rw [← hUd, ← hVd]
    omega
  · simp only [st2_1, rv, E3, E2, E1]
    rw [tcp_TCI_eq w, show qB w = 2 * (N * m) by unfold qB; ring]
    simp only [List.append_assoc, List.nil_append]
    rfl

/-- The polynomial time bound. -/
theorem tcp_Tred_le (n : ℕ) : tcp_Tred n ≤ tb 22 n := by
  unfold tcp_Tred tcp_tH mg_Tred mg_U tb
  set V := n + 1
  set P := n + 2
  have e : 100 * V + 100 + mg_tS (4 * (V * V)) + 3 * (9 * (4 * (V * V)) + 6) + 4 +
      mg_tR (4 * (V * V)) + mg_tC (4 * (V * V)) + mg_tG (4 * (V * V)) +
      (10 * (9 * (4 * (V * V)) + 6) + 40) =
      42368 * V ^ 6 + 14720 * V ^ 4 + 2276 * V ^ 2 + 100 * V + 382 := by
    unfold mg_tS mg_tR mg_tRO mg_tC mg_tCO mg_tSy mg_tG mg_tGO mg_rowT mg_ohT; ring
  rw [e]
  have hVP : V ≤ P := by omega
  have h1 : 1 ≤ P := by omega
  have k6 : V ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left hVP 6
  have k4 : V ^ 4 ≤ P ^ 6 :=
    le_trans (Nat.pow_le_pow_left hVP 4) (Nat.pow_le_pow_right h1 (by norm_num))
  have k2 : V ^ 2 ≤ P ^ 6 :=
    le_trans (Nat.pow_le_pow_left hVP 2) (Nat.pow_le_pow_right h1 (by norm_num))
  have k1 : V ≤ P ^ 6 := le_trans hVP (by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 6 := Nat.pow_le_pow_right h1 (by norm_num))
  have k0 : 1 ≤ P ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ 16 ≤ P ^ 16 := Nat.pow_le_pow_left (by omega) 16
  have h3 : 2 ^ 16 * P ^ 6 ≤ P ^ 16 * P ^ 6 := Nat.mul_le_mul h2 le_rfl
  have e2 : P ^ 22 = P ^ 16 * P ^ 6 := by ring
  rw [e2]
  norm_num at h3
  generalize P ^ 16 * P ^ 6 = A at *
  generalize P ^ 6 = B at *
  generalize V ^ 6 = a6 at *
  generalize V ^ 4 = a4 at *
  generalize V ^ 2 = a2 at *
  clear_value V P
  omega

/-! ## The reduction -/

theorem tcp_computable :
    Nonempty (Turing.TM2ComputableInPolyTime (Millennium.fin_encoding_string SatSym).encode
      (Millennium.fin_encoding_string SatSym).encode TCI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    tcp_redCmd 1 22 (fun x => TCI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := tcp_exec_redCmd x
      exact ⟨σ', h1.mono (tcp_Tred_le _), h2⟩)
    TCI (fun t => (congrArg TCI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ MINIMUM TEST COLLECTION** (official polynomial-time many-one reducibility), given
the correctness of the reduction instance `TCI`. -/
theorem sat_le_tc_of (h : ∀ w, SATLang w ↔ TCLang (TCI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang TCLang := by
  obtain ⟨hc⟩ := tcp_computable
  exact ⟨TCI, hc, h⟩

end Pnp.Karp.TestColl
