import Pnp.Karp.TwoFlowProgG

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program: SAT ≤ₚ TWO-COMMODITY FLOW

`tcp_redCmd`, on the bit string `x` on stack `0` (`w = dec2 x`):

1. `parseLoop`, `trimC 4`, `move 4 2`: stack `2` holds the code `W` of `trunc w`;
2. `tcp_cnt`: `L = |trunc w| + 1 = NV w`, `M = mC w`; `tcp_TN`: `T = 2M + 1`, `N = nT w`;
3. `tcp_hd` (header rows), `tcp_LA` (chain vertices), `tcp_prow` (`t₁`), `tcp_rowC` (`s₂`),
   `tcp_prow` (`t₂`), `tcp_LE` (clause vertices), `tcp_LF` (lane vertices).

Parts: registers and loops (`TwoFlowProgA`), the row printer and the clause reader
(`TwoFlowProgB`), the rows (`TwoFlowProgC`, `TwoFlowProgD`), the arcs by vertex kind
(`TwoFlowProgE`), `tcp_tcI_eq`: the printed word is `tcI w` (`TwoFlowProgF`), counting and the
header (`TwoFlowProgG`).  `tcp_exec` bounds the run by `tb 24 |x|`, and `sat_le_tc_of` follows
from `FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- The main phase. -/
def tcp_main : Cmd :=
  .seq (copyVia 2 4 11) (.seq (.push 5 true) (.seq tcp_cnt (.seq tcp_TN (.seq tcp_hd
  (.seq (copyVia 5 18 11) (.seq (copyVia 6 18 11) (.seq (tcp_pushN 18 4) (.seq (copyVia 5 14 11)
  (.seq tcp_LA (.seq tcp_prow (.seq tcp_rowC (.seq tcp_prow (.seq tcp_LE
  (.seq (copyVia 5 13 11) (.seq (copyVia 6 13 11) (.seq (tcp_pushN 13 5) (.seq (copyVia 5 17 11)
  (.seq (tcp_pushN 17 4) (.seq (.push 16 true) (.seq (copyVia 5 14 11) tcp_LF))))))))))))))))))))

/-- The reduction program. -/
def tcp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) tcp_main))

/-- The bound of the main phase. -/
def tcp_BT (V : ℕ) : ℕ :=
  10 * V + 10 + (V * (20 * V + 20) + 40 * V + 40) + (40 * V + 60) + (30 * V + 30) +
    (V * (tcp_BR V + 30 * V + 30) + 2) + tcp_BR V + tcp_BC V + tcp_BR V +
    (V * (tcp_BR V + 10 * V + 10) + 5 * V + 6) + (40 * V + 40) + (V * (2 * tcp_BL V + 2) + 2)

set_option maxHeartbeats 1000000 in
theorem tcp_ex_main (w : List SatSym) (V : ℕ) (hV : nT w + 10 ≤ V)
    (hW : (tcp_code (clauses w)).length ≤ V) : ∃ s' E,
    ExecLe tcp_main (tcp_S (tcp_code (clauses w)) [] [] [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (tcp_S (tcp_code (clauses w)) [] [] E s')) (tcp_BT V) ∧ E = tcI w := by
  set cs := clauses w
  set W := tcp_code cs
  set L := NV w
  set M := mC w
  have hWL : W = (trunc w).flatMap ic := rfl
  have hM : M = cs.length := rfl
  have hcnt : ((trunc w).flatMap hg).length = M := by
    simp only [hg_trunc, List.length_replicate]; rfl
  have hL : L = (trunc w).length + 1 := rfl
  have hN : nT w = tcp_N L M := tcp_nT w
  have hNe : tcp_N L M = L + 3 + M + L * (2 * (2 * M + 1)) := rfl
  have hL1 : 1 ≤ L := by omega
  have hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V := fun c hc =>
    ⟨sep_not_mem_clauses w c hc, by
      have := hg_len_le_flatMap hc
      have e : (trunc w).length = (cs.flatMap (· ++ [sep])).length := rfl
      have : W.length = 2 * (trunc w).length := by rw [hWL, length_flatMap_ic]
      omega⟩
  have hLM : L * (2 * (2 * M + 1)) + L + 3 + M + 10 ≤ V := by omega
  -- phase 1: counting
  have q2 := tcp_ex_cnt W [] (trunc w) [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rw [hcnt, ← hWL] at q2
  simp only [Nat.zero_add, show 1 + (trunc w).length = L by omega] at q2
  have q3 := tcp_ex_TN V W [] [] L M (by omega) (by omega)
  set s1 : tcp_R := ⟨L, M, tcp_N L M, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2 * M + 1, 0⟩
  have q4 := tcp_ex_hd V W [] [] s1 rfl (by simp [s1]; omega) (by simp [s1]; omega)
  refine ⟨_, _, (((tcp_copyW W [] [] [] _ rfl)).seq_norm
    (((tcp_push W [] W [] _ tcp_ok5)).seq_norm
    ((q2).seq_norm
    ((q3).seq_norm
    ((q4).seq_norm
    (((tcp_copy W [] [] _ s1 tcp_ok5 tcp_ok18 (by norm_num))).seq_norm
    (((tcp_copy W [] [] _ _ tcp_ok6 tcp_ok18 (by norm_num))).seq_norm
    (((tcp_ex_pushN tcp_ok18 W [] [] _ 4 _)).seq_norm
    (((tcp_copy W [] [] _ _ tcp_ok5 tcp_ok14 (by norm_num))).seq_norm
    (((tcp_ex_LA V W [] _ _ (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1])
      (by simp [s1]) (by simp [s1]; omega) (by simp [s1]; omega))).seq_norm
    (((tcp_ex_prow V W [] [] _ _ (by simp [s1]) (by simp [s1]) (by simp [s1]; omega)
      (by simp [s1]) (by simp [s1]))).seq_norm
    (((tcp_ex_rowC V cs [] _ _ hcs (by simp [s1]; exact hM) (by simp [s1]; omega) (by simp [s1]; omega)
      (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1])
      hW)).seq_norm
    (((tcp_ex_prow V W [] [] _ _ (by simp [s1]) (by simp [s1]) (by simp [s1]; omega)
      (by simp [s1]) (by simp [s1]))).seq_norm
    (((tcp_ex_LE V W [] _ _ (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1])
      (by simp [s1]) (by simp [s1]; omega) (by simp [s1]; omega) (by simp [s1]; omega))).seq_norm
    (((tcp_copy W [] [] _ _ tcp_ok5 tcp_ok13 (by norm_num))).seq_norm
    (((tcp_copy W [] [] _ _ tcp_ok6 tcp_ok13 (by norm_num))).seq_norm
    (((tcp_ex_pushN tcp_ok13 W [] [] _ 5 _)).seq_norm
    (((tcp_copy W [] [] _ _ tcp_ok5 tcp_ok17 (by norm_num))).seq_norm
    (((tcp_ex_pushN tcp_ok17 W [] [] _ 4 _)).seq_norm
    (((tcp_push W [] [] _ _ tcp_ok16)).seq_norm
    (((tcp_copy W [] [] _ _ tcp_ok5 tcp_ok14 (by norm_num))).seq_norm
    (tcp_ex_LF V cs [] _ _ hcs (by simp [s1]; exact hM) (by simp [s1]; omega) (by simp [s1])
      (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1])
      (by simp [s1]) (by simp [s1]) (by simp [s1]; omega) (by simp [s1]; omega)
      (by simp [s1]; omega) (by simp [s1]) (by simp [s1]; omega) hW)))))))))))))))))))))).cast rfl ?_, ?_⟩
  · clear q2 q3 q4
    simp only [s1, tcp_set18, tcp_set14, tcp_set13, tcp_set17, tcp_set16, tcp_rg5, tcp_rg6,
      tcp_rg18, tcp_rg13, tcp_rg17, tcp_rg16, tcp_rg14, Nat.zero_add]
    have h1 : L * (tcp_BR V + 30 * V + 30) ≤ V * (tcp_BR V + 30 * V + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : W.length = 2 * (trunc w).length := by rw [hWL, length_flatMap_ic]
    unfold tcp_BT
    clear hcs hN hNe hcnt
    generalize tcp_BR V = A at *
    generalize tcp_BC V = B at *
    generalize tcp_BL V = C at *
    generalize V * (20 * V + 20) = D at *
    generalize V * (A + 10 * V + 10) = D2 at *
    generalize V * (2 * C + 2) = D3 at *
    generalize L * (A + 30 * V + 30) = D4 at *
    generalize V * (A + 30 * V + 30) = D5 at *
    clear_value L M W cs
    have hLV : L ≤ V := by omega
    have hMV : M ≤ V := by omega
    generalize (trunc w).length = tl at *
    generalize W.length = Wl at *
    clear * - h1 h2 hW hLV hMV
    linarith
  · clear q2 q3 q4
    simp only [s1, tcp_set18, tcp_set14, tcp_set13, tcp_set17, tcp_set16, tcp_rg5, tcp_rg6,
      tcp_rg18, tcp_rg13, tcp_rg17, tcp_rg16, tcp_rg14, Nat.zero_add]
    rw [tcp_tcI_eq]; unfold tcp_out; rw [← hM]
    simp only [List.nil_append, List.append_assoc]
    rfl

theorem tcp_rg_zero : (fun _ : ℕ => (0 : ℕ)) = tcp_rg ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  funext r; simp only [tcp_rg, ite_self]

theorem tcp_BT_le (V : ℕ) (hV : 2 ≤ V) : tcp_BT V ≤ 1000 * V ^ 3 := by
  unfold tcp_BT tcp_BC tcp_BL tcp_BK tcp_BR
  have h2 : V ≤ V ^ 2 := by nlinarith
  have h3 : V ^ 2 ≤ V ^ 3 := by nlinarith
  have h4 : 2 * V ^ 2 ≤ V ^ 3 := by nlinarith
  nlinarith

theorem tcp_tb (n : ℕ) : 1000 * (4 * (n + 2) ^ 2) ^ 3 + 10 * n + 20 ≤ tb 24 n := by
  unfold tb
  set y := n + 2
  have hy : 2 ≤ y := by omega
  have e : y ^ 24 = y ^ 18 * y ^ 6 := by ring
  have h18 : 2 ^ 18 ≤ y ^ 18 := Nat.pow_le_pow_left hy 18
  have h6 : y ≤ y ^ 6 := Nat.le_self_pow (by norm_num) y
  have e2 : (4 * y ^ 2) ^ 3 = 64 * y ^ 6 := by ring
  rw [e, e2]
  have : 2 ^ 18 * y ^ 6 ≤ y ^ 18 * y ^ 6 := Nat.mul_le_mul_right _ h18
  norm_num at this
  omega

theorem tcp_exec (x : Str) : ∃ σ', ExecLe tcp_redCmd (init [x]).stk (.norm σ')
    (tb 24 x.length) ∧ σ' 1 = ((tcI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := tcp_code (clauses w)
  set V := 4 * (x.length + 2) ^ 2
  have hWL : W = L.flatMap ic := rfl
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hmw : mC w ≤ w.length := length_clauses_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hNV : NV w = L.length + 1 := rfl
  have hnT : nT w + 10 ≤ V := by
    unfold nT
    have h1 : NV w ≤ x.length + 1 := by omega
    have h2 : mC w ≤ x.length := by omega
    have h3 : 2 * NV w * (2 * mC w + 1) ≤ 2 * (x.length + 1) * (2 * x.length + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    simp only [V]; nlinarith
  have hWV : W.length ≤ V := by simp only [V]; nlinarith
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) =
      tcp_S W [] [] [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    simp only [tcp_S]; rw [← tcp_rg_zero]
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, hWL]
    split_ifs <;> simp_all
  rw [e3] at p3
  obtain ⟨s', E, hm, hE⟩ := tcp_ex_main w V hnT hWV
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm hm))).cast rfl ?_, ?_⟩
  · have hb := tcp_BT_le V (by simp only [V]; nlinarith)
    have ht : 1000 * V ^ 3 + 10 * x.length + 20 ≤ tb 24 x.length := tcp_tb x.length
    simp only [σ2, update_self, List.length_reverse, length_flatMap_ic]
    clear_value V
    omega
  · show rv E = _
    rw [hE]; rfl

/-- `tcI` is polynomial-time computable. -/
theorem tcp_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    tcI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    tcp_redCmd 1 24 (fun x => tcI (FunBridge.dec2 x)) tcp_exec
    tcI (fun t => (congrArg tcI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ DIRECTED TWO-COMMODITY INTEGRAL FLOW**, given the correctness of the instance
`tcI`. -/
theorem sat_le_tc_of (h : ∀ w, SATLang w ↔ TCLang (tcI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang TCLang := by
  obtain ⟨hc⟩ := tcp_computable
  exact ⟨tcI, hc, h⟩

end Pnp.Karp.TwoFlow
