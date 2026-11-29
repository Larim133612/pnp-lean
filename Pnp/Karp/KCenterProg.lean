import Pnp.Karp.KCenter
import Pnp.Karp.DomSetProg

/-!
# The K-CENTER reduction program, SAT ≤ₚ K-CENTER (given the correctness of `KCI`)

The DOMINATING SET program (`Pnp/Karp/DomSetProg.lean`) with the row `zero sep` (`B = 1`)
printed right after the budget row.
-/

namespace Pnp.Karp.KCenter

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.DomSet

/-- **The instance in printing order.** -/
theorem kcp_KCI_eq (w : List SatSym) : KCI w =
    List.replicate (NV w) zero ++ [sep] ++ [zero, sep] ++
      (List.range' 0 (NV w)).flatMap (dsp_triO3 (NV w)) ++ (trunc w).flatMap dsp_trpS := by
  have h := dsp_DSI_eq w
  unfold DSI at h
  unfold KCI
  rw [List.flatMap_cons] at h
  rw [List.flatMap_cons, List.flatMap_cons]
  simp only [List.append_assoc] at h ⊢
  rw [List.append_cancel_left_eq, List.append_cancel_left_eq] at h
  rw [h]; rfl

/-- Print the budget row and the row `B = 1`. -/
def kcp_hdC : Cmd := .seq dsp_hdC (emL [zero, sep])

/-- The reduction program. -/
def kcp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) (.seq (.push 5 true)
  (.seq sg_cntLoop (.seq kcp_hdC (.seq dsp_triC dsp_mapC)))))))

/-- Time bound of the program. -/
def kcp_Tred (n : ℕ) : ℕ := dsp_Tred n + 5

set_option maxHeartbeats 1600000 in
theorem kcp_exec_redCmd (x : Str) : ∃ σ', ExecLe kcp_redCmd (init [x]).stk (.norm σ')
    (kcp_Tred x.length) ∧ σ' 1 = ((KCI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set N := NV w
  set V := x.length + 1 with hVd
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hN : N = L.length + 1 := rfl
  have hNV : N ≤ V := by omega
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
  have q1 := ex_copyW (W := W) (O := []) (rv []) (fun _ : ℕ => (0 : ℕ)) rfl
  have q2 := ex_push_reg (W := W) (O := []) (Q := W) (r := 5) (by norm_num) (rv [])
    (fun _ : ℕ => (0 : ℕ))
  obtain ⟨v1, c1, c2, -, q3⟩ := sg_ex_cnt W [] L []
    (update (fun _ : ℕ => (0 : ℕ)) 5 ((fun _ : ℕ => (0 : ℕ)) 5 + 1))
  have v1_5 : v1 5 = N := by rw [c2]; simp [hN]; omega
  have v1_o : ∀ r, r ≠ 5 → r ≠ 9 → v1 r = 0 := fun r a b => by rw [c1 r a b]; simp [a]
  have q4 := ((dsp_em_hd (U := V) v1_5 hNV (v1_o 7 (by norm_num) (by norm_num))
    (v1_o 11 (by norm_num) (by norm_num))).seq (sg_em_emL [zero, sep] v1)) W [] [] []
  set E1 := [] ++ ((List.replicate N zero ++ [sep]) ++ [zero, sep])
  obtain ⟨v2, z2, q5⟩ := dsp_ex_tri N V hNV W [] [] E1 v1 v1_5
    (v1_o 7 (by norm_num) (by norm_num)) (v1_o 11 (by norm_num) (by norm_num))
    (v1_o 15 (by norm_num) (by norm_num)) (v1_o 16 (by norm_num) (by norm_num))
    (v1_o 17 (by norm_num) (by norm_num))
  set E2 := E1 ++ (List.range' 0 N).flatMap (dsp_triO3 N)
  have q6 := dsp_ex_map L [] E2 v2 z2
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm (q2.seq_norm
    (q3.seq_norm (q4.seq_norm (q5.seq_norm q6)))))))).cast rfl ?_, ?_⟩
  · have tσ : (σ2 4).length = W.length := by simp [σ2, W]
    rw [tσ, hW]
    unfold kcp_Tred dsp_Tred
    rw [← hVd]
    simp only [List.length_cons, List.length_nil]
    omega
  · simp only [st2_1, rv, E2, E1]
    rw [kcp_KCI_eq w]
    simp only [List.append_assoc, List.nil_append]
    rfl

theorem kcp_Tred_le (n : ℕ) : kcp_Tred n ≤ tb 11 n := by
  unfold kcp_Tred dsp_Tred dsp_tP dsp_tTB tb
  set V := n + 1
  set P := n + 2
  have hVP : V ≤ P := by omega
  have h1 : 1 ≤ P := by omega
  have e : 100 * V + 100 + (9 * V + 6) + 4 + (V * (162 * V + 160 + 1) + 12 * V + 20) + 5 =
      162 * (V * V) + 282 * V + 135 := by ring
  rw [e]
  have k2 : V * V ≤ P * P := Nat.mul_le_mul hVP hVP
  have k1 : V ≤ P * P := le_trans hVP (Nat.le_mul_of_pos_left P (by omega))
  have k0 : 4 ≤ P * P := Nat.mul_le_mul (show 2 ≤ P by omega) (show 2 ≤ P by omega)
  have h2 : 2 ^ 9 ≤ P ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have h3 : 2 ^ 9 * (P * P) ≤ P ^ 9 * (P * P) := Nat.mul_le_mul h2 le_rfl
  have e2 : P ^ 11 = P ^ 9 * (P * P) := by ring
  rw [e2]
  norm_num at h3
  generalize P ^ 9 * (P * P) = A at *
  generalize P * P = B at *
  generalize V * V = a2 at *
  clear_value V P
  omega

theorem kcp_computable :
    Nonempty (Turing.TM2ComputableInPolyTime (Millennium.fin_encoding_string SatSym).encode
      (Millennium.fin_encoding_string SatSym).encode KCI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    kcp_redCmd 1 11 (fun x => KCI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := kcp_exec_redCmd x
      exact ⟨σ', h1.mono (kcp_Tred_le _), h2⟩)
    KCI (fun t => (congrArg KCI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ K-CENTER** (official polynomial-time many-one reducibility), given the
correctness of the reduction instance `KCI`. -/
theorem sat_le_kc_of (h : ∀ w, SATLang w ↔ KCLang (KCI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang KCLang := by
  obtain ⟨hc⟩ := kcp_computable
  exact ⟨KCI, hc, h⟩

end Pnp.Karp.KCenter
