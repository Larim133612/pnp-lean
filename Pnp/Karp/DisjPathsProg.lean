import Pnp.Karp.DisjPathsProgH
import Pnp.CookLevin.FunBridge

/-!
# The DISJOINT CONNECTING PATHS reduction program: SAT ≤ₚ DISJOINT CONNECTING PATHS

`dpp_redCmd`, on the bit string `x` on stack `0` (`w = dec2 x`):

1. `parseLoop`, `trimC 4`, `move 4 2`: stack `2` holds the code `W` of `trunc w`;
2. `dpp_cnt`: `L = |trunc w| + 1 = NV w`, `M = mC w`;
3. `dpp_hd` (header row), `dpp_tL` (rows of the variable terminals), `dpp_cL` (rows of the clause
   terminals), `dpp_oL` (rows of the occurrence vertices), `dpp_pvL`, `dpp_pcL` (pair rows).

Parts: registers and loops (`DisjPathsProgA`), the inner scan printing the occurrence part of a
row (`DisjPathsProgB`), the rows (`DisjPathsProgC`, `DisjPathsProgD`), header and pair rows
(`DisjPathsProgE`), the closed form of the edges (`DisjPathsProgF`), and `dpp_dpI_eq`: the
printed word is `dpI w` (`DisjPathsProgG`, `DisjPathsProgH`).  `dpp_exec` bounds the run by
`tb 22 |x|`, and `sat_le_dp_of` follows from `FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem dpp_cpW3 (W Q : Str) (E : List SatSym) (s : dpp_R) :
    ExecLe (copyVia 2 3 11) (dpp_S W [] Q E s) (.norm (dpp_S W W Q E s)) (5 * W.length + 4) := by
  refine (ExecLe.of (exec_copyVia (a := 2) (b := 3) (t := 11) (by decide) (by decide)
    (by decide) _ (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg11]; rfl))).cast ?_
    (by simp [dpp_S])
  simp only [dpp_S, st2_2, st2_3, List.append_nil]; rw [upd2_3]

/-- The reduction program. -/
def dpp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) (.seq (.push 5 true)
  (.seq dpp_cnt (.seq dpp_hd
  (.seq (copyVia 5 10 11) (.seq dpp_tL (.seq (drain 12)
  (.seq (copyVia 6 8 11) (.seq dpp_cL (.seq (drain 9)
  (.seq (copyVia 2 3 11) (.seq (copyVia 6 8 11) (.seq dpp_oL (.seq (drain 9)
  (.seq (copyVia 5 10 11) (.seq dpp_pvL (.seq (drain 12)
  (.seq (copyVia 6 8 11) (.seq dpp_pcL (drain 9))))))))))))))))))))))

theorem dpp_rg_zero : (fun _ : ℕ => (0 : ℕ)) = dpp_rg ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  funext r; simp only [dpp_rg]; split_ifs <;> rfl

/-- Polynomial bound of the components (`V ≥ 4`). -/
theorem dpp_bounds (V : ℕ) (hV : 4 ≤ V) :
    dpp_BR V ≤ 400 * V ^ 2 ∧ dpp_BO V ≤ 1300 * V ^ 3 ∧ dpp_BP V ≤ 200 * V ^ 2 := by
  have h2 : V ≤ V ^ 2 := by nlinarith
  have h3 : V ^ 2 ≤ V ^ 3 := by nlinarith
  have hBR : dpp_BR V ≤ 400 * V ^ 2 := by
    unfold dpp_BR dpp_BG; nlinarith
  refine ⟨hBR, ?_, by unfold dpp_BP; nlinarith⟩
  unfold dpp_BO
  have : V * (3 * dpp_BR V + 5) ≤ V * (1200 * V ^ 2 + 5) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem dpp_poly (V : ℕ) (hV : 4 ≤ V) :
    2 * (V * (800 * V ^ 2 + 2)) + V * (1300 * V ^ 3 + 1) + 2 * (V * (200 * V ^ 2 + 1)) +
      V * (27 * V + 19) + 300 * V + 300 ≤ 10000 * V ^ 4 := by
  have hV2 : V ≤ V ^ 2 := by nlinarith
  have hV3 : V ^ 2 ≤ V ^ 3 := by nlinarith
  have hV4 : V ^ 3 ≤ V ^ 4 := by nlinarith
  nlinarith

theorem dpp_tb22 (n : ℕ) : 10000 * ((n + 2) ^ 2) ^ 4 ≤ tb 22 n := by
  unfold tb
  have e : (n + 2) ^ 22 = (n + 2) ^ 14 * ((n + 2) ^ 2) ^ 4 := by ring
  have h14 : 2 ^ 14 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  rw [e]
  exact Nat.mul_le_mul_right _ (by norm_num at h14; omega)

theorem dpp_exec (x : Str) : ∃ σ', ExecLe dpp_redCmd (init [x]).stk (.norm σ')
    (tb 22 x.length) ∧ σ' 1 = ((dpI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set cs := clauses w
  set W := dpp_code cs
  set M := mC w
  set N := NV w
  set V := (x.length + 2) ^ 2
  have hWL : W = L.flatMap ic := rfl
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hmw : M ≤ w.length := length_clauses_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hN : N = L.length + 1 := rfl
  have hMc : M = cs.length := rfl
  have hcnt : (L.flatMap hg).length = M := by
    simp only [L, hg_trunc, List.length_replicate]; rfl
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hVx : x.length + 4 ≤ V := by simp only [V]; nlinarith
  have hV4 : 4 ≤ V := by omega
  have hNV : N ≤ V := by omega
  have hMV : M + 2 ≤ V := by omega
  have hWV : W.length ≤ V := by simp only [V]; nlinarith
  have hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ N := fun c hc =>
    ⟨sep_not_mem_clauses w c hc, by
      have := hg_len_le_flatMap hc
      have e : N = (cs.flatMap (· ++ [sep])).length + 1 := rfl
      omega⟩
  -- initial phase
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) =
      dpp_S W [] [] [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    simp only [dpp_S]; rw [← dpp_rg_zero]
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, hWL]
    split_ifs <;> simp_all
  rw [e3] at p3
  have q1 : ExecLe (copyVia 2 4 11) (dpp_S W [] [] [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (dpp_S W [] W [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) (5 * W.length + 4) :=
    ex_copyW _ _ (dpp_rg11 _)
  have q2 : ExecLe (.push 5 true) (dpp_S W [] W [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (dpp_S W [] W [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) 1 :=
    (dpp_push W [] W [] _ dpp_ok5).cast (by simp) le_rfl
  set s0 : dpp_R := ⟨N, M, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have q3 : ExecLe dpp_cnt (dpp_S W [] W [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (dpp_S W [] [] [] s0)) (4 * L.length + 2) :=
    (dpp_ex_cnt W [] L [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).cast
      (by simp only [s0, hcnt, hN]; congr 3 <;> omega) le_rfl
  have hx : dpp_Ctx V cs s0 := ⟨rfl, rfl, rfl, rfl, hMc, hNV, by simp only [s0]; omega, hcs, hWV⟩
  -- the rows
  have q4 := dpp_em_hd V s0 rfl hNV (by simp only [s0]; omega) W [] [] []
  set E1 := [] ++ dpp_hdO N M
  have q5 := dpp_copy W [] [] E1 s0 dpp_ok5 dpp_ok10 (by norm_num)
  simp only [dpp_rg10, dpp_rg5, dpp_set10, s0, Nat.zero_add] at q5
  have q6 := dpp_ex_tL V cs {s0 with D := N} hx rfl rfl (by simp only [s0]; omega) (by omega) []
    E1
  set E2 := E1 ++ dpp_oTL N M cs
  have q7 := dpp_drain W [] [] E2 {s0 with D := 0, J := N} dpp_ok12
  have e7 : dpp_set {s0 with D := 0, J := N} 12 0 = s0 := rfl
  rw [e7] at q7
  have q8 := dpp_copy W [] [] E2 s0 dpp_ok6 dpp_ok8 (by norm_num)
  simp only [dpp_rg8, dpp_rg6, dpp_set8, s0, Nat.zero_add] at q8
  have q9 := dpp_ex_cL V cs {s0 with C := M} hx rfl rfl rfl (by simp only [s0]; omega) [] E2
  set E3 := E2 ++ dpp_oCL N M cs
  have q10 := dpp_drain W [] [] E3 {s0 with C := 0, K := M} dpp_ok9
  have e10 : dpp_set {s0 with C := 0, K := M} 9 0 = s0 := rfl
  rw [e10] at q10
  have q11 := dpp_cpW3 W [] E3 s0
  have q12 := dpp_copy W W [] E3 s0 dpp_ok6 dpp_ok8 (by norm_num)
  simp only [dpp_rg8, dpp_rg6, dpp_set8, s0, Nat.zero_add] at q12
  have q13 := dpp_ex_oL V cs cs E3 {s0 with C := M} hcs hMc hx rfl rfl
    (by simp only [s0]; omega)
  set E4 := E3 ++ dpp_itO N cs 0 cs
  have q14 := dpp_drain W [] [] E4 {s0 with C := 0, K := 0 + cs.length} dpp_ok9
  have e14 : dpp_set {s0 with C := 0, K := 0 + cs.length} 9 0 = s0 := rfl
  rw [e14] at q14
  have q15 := dpp_copy W [] [] E4 s0 dpp_ok5 dpp_ok10 (by norm_num)
  simp only [dpp_rg10, dpp_rg5, dpp_set10, s0, Nat.zero_add] at q15
  have q16 := dpp_ex_pvL V W [] E4 {s0 with D := N} rfl rfl rfl hNV (by simp only [s0]; omega)
  set E5 := E4 ++ dpp_oPV N M
  have q17 := dpp_drain W [] [] E5 {s0 with D := 0, J := N} dpp_ok12
  rw [e7] at q17
  have q18 := dpp_copy W [] [] E5 s0 dpp_ok6 dpp_ok8 (by norm_num)
  simp only [dpp_rg8, dpp_rg6, dpp_set8, s0, Nat.zero_add] at q18
  have q19 := dpp_ex_pcL V W [] E5 {s0 with C := M} rfl rfl rfl hNV (by simp only [s0]; omega)
  set E6 := E5 ++ dpp_oPC N M
  have q20 := dpp_drain W [] [] E6 {s0 with C := 0, K := M} dpp_ok9
  rw [e10] at q20
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm (q11.seq_norm (q12.seq_norm (q13.seq_norm (q14.seq_norm (q15.seq_norm (q16.seq_norm (q17.seq_norm (q18.seq_norm (q19.seq_norm (q20))))))))))))))))))))))).cast rfl ?_, ?_⟩
  · clear p1 p2 p3 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20
    simp only [σ2, update_self, List.length_reverse, length_flatMap_ic, s0, dpp_rg12, dpp_rg9,
      List.length_cons, List.length_nil]
    obtain ⟨b1, b2, b3⟩ := dpp_bounds V hV4
    have hm1 : V * (2 * dpp_BR V + 2) ≤ V * (800 * V ^ 2 + 2) := Nat.mul_le_mul_left _ (by omega)
    have hm2 : cs.length * (dpp_BO V + 1) ≤ V * (1300 * V ^ 3 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm3 : V * (dpp_BP V + 1) ≤ V * (200 * V ^ 2 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hsum := dpp_poly V hV4
    have h4 : 10000 * V ^ 4 ≤ tb 22 x.length := dpp_tb22 x.length
    have hV2 : V ≤ V * (27 * V + 19) := Nat.le_mul_of_pos_right _ (by omega)
    clear_value V
    generalize tb 22 x.length = T at *
    generalize V * (800 * V ^ 2 + 2) = A1 at *
    generalize V * (1300 * V ^ 3 + 1) = A2 at *
    generalize V * (200 * V ^ 2 + 1) = A3 at *
    generalize V * (27 * V + 19) = A4 at *
    generalize V ^ 4 = A5 at *
    clear_value E6 E5 E4 E3 E2 E1 s0 σ2 σ1 N M W cs L w
    clear e3 e7 e10 e14 hx he h0 hcs hWL hcnt b1 b2 b3
    generalize V * (2 * dpp_BR V + 2) = B1 at *
    generalize cs.length * (dpp_BO V + 1) = B2 at *
    generalize V * (dpp_BP V + 1) = B3 at *
    linarith
  · show rv E6 = _
    have hE : E6 = dpI w := by
      rw [dpp_dpI_eq w]
      simp only [E6, E5, E4, E3, E2, E1, List.nil_append]
      rfl
    rw [hE]; rfl

/-- `dpI` is polynomial-time computable. -/
theorem dpp_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    dpI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    dpp_redCmd 1 22 (fun x => dpI (FunBridge.dec2 x)) dpp_exec
    dpI (fun t => (congrArg dpI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ DISJOINT CONNECTING PATHS**, given the correctness of the instance `dpI`. -/
theorem sat_le_dp_of (h : ∀ w, SATLang w ↔ DPLang (dpI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang DPLang := by
  obtain ⟨hc⟩ := dpp_computable
  exact ⟨dpI, hc, h⟩

end Pnp.Karp.DisjPaths
