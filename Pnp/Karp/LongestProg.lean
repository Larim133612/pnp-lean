import Pnp.Karp.Longest
import Pnp.Karp.CommonSubProg
import Pnp.Karp.HPathProg

/-!
# LONGEST CIRCUIT / LONGEST PATH: the reduction programs

* `lgp_redC`, on the bit string `x` (`w = dec2 x`), counts the rows `n` of `w` (`csp_nl` on
  `trunc w`), prints `zero^n sep` (`csp_line`) and copies `trunc w` (`mapLoop`): this is `lcT w`.
* `lgp_redP` also computes `n - 1`, `n - 2` (a pop on a register copy) and prints
  `zero^(n-1) sep zero^(n-2) sep zero^(n-1) sep` before the rows: this is `lpT w`.
* `hpI_computable` is the computability of `hpI` (extracted from `uham_le_uhpath_of`);
  `uham_le_lp_of` composes it with `lpT_computable`.
-/

namespace Pnp.Karp.Longest

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Ham

/-! ## Common prefix -/

/-- The common prefix (parse, truncate, copy to stacks `2` and `4`) followed by `c`. -/
def lgp_wrap (c : Cmd) : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) c)))

theorem lgp_ex_wrap (x : Str) (c : Cmd) (σ' : ℕ → Str) (T : ℕ)
    (h : ExecLe c (st2 ((trunc (FunBridge.dec2 x)).flatMap ic) []
      ((trunc (FunBridge.dec2 x)).flatMap ic) (rv []) fun _ => 0) (.norm σ') T) :
    ExecLe (lgp_wrap c) (init [x]).stk (.norm σ') (30 * x.length + 15 + T) := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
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
      st2 W [] [] (rv []) fun _ => 0 := by
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, W, L]
    split_ifs <;> simp_all
  rw [e3] at p3
  have p4 := ex_copyW (W := W) (O := []) (rv []) (fun _ => 0) rfl
  have hT0 : 2 * x.length + 3 + (4 * w.length + 6 + (2 * (σ2 4).length + 2 +
      (5 * W.length + 4))) ≤ 30 * x.length + 15 := by
    simp only [σ2, update_self, List.length_reverse]
    rw [← show W = L.flatMap ic from rfl, hW]; omega
  exact (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm h)))).mono (by omega)

theorem lgp_count : ∀ rows : List (List SatSym), (∀ r ∈ rows, sep ∉ r) →
    (rows.flatMap (· ++ [sep])).count sep = rows.length
  | [], _ => rfl
  | r :: rs, hr => by
    simp only [List.flatMap_cons, List.count_append, List.length_cons]
    rw [lgp_count rs (fun r' h => hr r' (List.mem_cons_of_mem _ h)),
      List.count_eq_zero_of_not_mem (hr r (List.mem_cons_self ..))]
    simp; omega

theorem lgp_cnt_trunc (w : List SatSym) : (trunc w).count sep = (clauses w).length :=
  lgp_count _ (sep_not_mem_clauses w)

/-- Decrement a register (no-op at `0`). -/
theorem lgp_ex_dec {W O Q o : Str} {r : ℕ} (hr : 5 ≤ r) (v : ℕ → ℕ) :
    ExecLe (.pop r .skip .skip .skip) (st2 W O Q o v)
      (.norm (st2 W O Q o (update v r (v r - 1)))) 2 := by
  rcases h : v r with _ | m
  · refine (ExecLe.pop_nil (by rw [st2_reg hr, h]; rfl) (ExecLe.skip _)).cast ?_ le_rfl
    congr 1; rw [show (0 : ℕ) - 1 = v r by omega, update_eq_self]
  · refine ExecLe.pop_same (b := true) (s := List.replicate m true)
      (by rw [st2_reg hr, h]; simp [List.replicate_succ]) ?_
    rw [upd2_reg hr]
    simpa using ExecLe.skip _

/-! ## LONGEST CIRCUIT -/

def lgp_mainC : Cmd :=
  .seq csp_nl (.seq (copyVia 2 4 11) (.seq (csp_line 8 zero) (mapLoop fun s => [s])))

def lgp_redC : Cmd := lgp_wrap lgp_mainC

theorem lgp_exec_redC (x : Str) : ∃ σ', ExecLe lgp_redC (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((lcT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set n := (clauses w).length
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hnL : n ≤ L.length := by
    have h1 : L.count sep = n := lgp_cnt_trunc w
    have := List.count_le_length (a := sep) (l := L); omega
  have m1 := csp_ex_nl (W := W) (O := []) (rv []) L (fun _ => 0)
  rw [lgp_cnt_trunc] at m1
  set va := update (fun _ : ℕ => (0 : ℕ)) 8 n
  have m1' : ExecLe csp_nl (st2 W [] W (rv []) fun _ => 0) (.norm (st2 W [] [] (rv []) va))
      (4 * L.length + 2) := m1.cast (by simp [va, n]) le_rfl
  have m2 := ex_copyW (W := W) (O := []) (rv []) va (by simp [va])
  have m3 := csp_ex_line (W := W) (O := []) (Q := W) (a := 8) (by norm_num)
      (by norm_num) (by norm_num) zero va n (by simp [va]) (by simp [va]) (by simp [va]) []
  have m4 := ex_mapLoop W [] va (fun s => [s]) (by simp) L
    ([] ++ List.replicate n zero ++ [sep])
  have mm := m1'.seq_norm (m2.seq_norm (m3.seq_norm m4))
  refine ⟨_, (lgp_ex_wrap x lgp_mainC _ _ mm).mono ?_, ?_⟩
  · rw [hW]; nlinarith
  · simp only [st2_1, rv]
    congr 2
    simp [lcT, L, trunc, n, List.flatMap_cons]

/-- **`lcT` is polynomial-time computable.** -/
theorem lcT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    lcT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    lgp_redC 1 10 (fun x => lcT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := lgp_exec_redC x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    lcT (fun t => (congrArg lcT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **HAMILTONIAN CYCLE ≤ₚ LONGEST CIRCUIT**, given the correctness of `lcT`. -/
theorem uham_le_lc_of (h : ∀ w, UHamLang w ↔ LCLang (lcT w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang LCLang := by
  obtain ⟨hc⟩ := lcT_computable
  exact ⟨lcT, hc, h⟩

/-! ## LONGEST PATH -/

def lgp_mainP : Cmd :=
  .seq csp_nl (.seq (copyVia 8 9 11) (.seq (.pop 9 .skip .skip .skip)
    (.seq (copyVia 9 10 11) (.seq (.pop 10 .skip .skip .skip)
    (.seq (csp_line 9 zero) (.seq (csp_line 10 zero) (.seq (csp_line 9 zero)
    (.seq (copyVia 2 4 11) (mapLoop fun s => [s])))))))))

def lgp_redP : Cmd := lgp_wrap lgp_mainP

theorem lgp_exec_redP (x : Str) : ∃ σ', ExecLe lgp_redP (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((lpT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set n := (clauses w).length
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hnL : n ≤ L.length := by
    have h1 : L.count sep = n := lgp_cnt_trunc w
    have := List.count_le_length (a := sep) (l := L); omega
  have m1 := csp_ex_nl (W := W) (O := []) (rv []) L (fun _ => 0)
  rw [lgp_cnt_trunc] at m1
  set va := update (fun _ : ℕ => (0 : ℕ)) 8 n
  have m1' : ExecLe csp_nl (st2 W [] W (rv []) fun _ => 0) (.norm (st2 W [] [] (rv []) va))
      (4 * L.length + 2) := m1.cast (by simp [va, n]) le_rfl
  have m2 := ex_copy_reg (W := W) (O := []) (Q := []) (a := 8) (b := 9) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv []) va (by simp [va])
  set vb := update va 9 (n - 1)
  have m3 := lgp_ex_dec (W := W) (O := []) (Q := []) (o := rv []) (r := 9) (by norm_num)
    (update va 9 (va 9 + va 8))
  have e3 : update (update va 9 (va 9 + va 8)) 9 (update va 9 (va 9 + va 8) 9 - 1) = vb := by
    simp [vb, va]
  rw [e3] at m3
  have m4 := ex_copy_reg (W := W) (O := []) (Q := []) (a := 9) (b := 10) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv []) vb (by simp [vb, va])
  set vc := update vb 10 (n - 2)
  have m5 := lgp_ex_dec (W := W) (O := []) (Q := []) (o := rv []) (r := 10) (by norm_num)
    (update vb 10 (vb 10 + vb 9))
  have e5 : update (update vb 10 (vb 10 + vb 9)) 10 (update vb 10 (vb 10 + vb 9) 10 - 1) = vc := by
    simp only [update_self, update_idem, vc]; congr 1; simp [vb, va]; omega
  rw [e5] at m5
  have m6 := csp_ex_line (W := W) (O := []) (Q := []) (a := 9) (by norm_num)
      (by norm_num) (by norm_num) zero vc (n - 1) (by simp [vc, vb]) (by simp [vc, vb, va])
      (by simp [vc, vb, va]) []
  have m7 := csp_ex_line (W := W) (O := []) (Q := []) (a := 10) (by norm_num)
      (by norm_num) (by norm_num) zero vc (n - 2) (by simp [vc]) (by simp [vc, vb, va])
      (by simp [vc, vb, va]) ([] ++ List.replicate (n - 1) zero ++ [sep])
  have m8 := csp_ex_line (W := W) (O := []) (Q := []) (a := 9) (by norm_num)
      (by norm_num) (by norm_num) zero vc (n - 1) (by simp [vc, vb]) (by simp [vc, vb, va])
      (by simp [vc, vb, va])
      ([] ++ List.replicate (n - 1) zero ++ [sep] ++ List.replicate (n - 2) zero ++ [sep])
  set E := [] ++ List.replicate (n - 1) zero ++ [sep] ++ List.replicate (n - 2) zero ++ [sep] ++
    List.replicate (n - 1) zero ++ [sep]
  have m9 := ex_copyW (W := W) (O := []) (rv E) vc (by simp [vc, vb, va])
  have m10 := ex_mapLoop W [] vc (fun s => [s]) (by simp) L E
  have mm := m1'.seq_norm (m2.seq_norm (m3.seq_norm (m4.seq_norm (m5.seq_norm
    (m6.seq_norm (m7.seq_norm (m8.seq_norm (m9.seq_norm m10))))))))
  refine ⟨_, (lgp_ex_wrap x lgp_mainP _ _ mm).mono ?_, ?_⟩
  · have h8 : va 8 = n := by simp [va]
    have h9' : vb 9 = n - 1 := by simp [vb]
    simp only [h8, h9', hW]
    have a1 : n - 1 ≤ x.length := by omega
    have a2 : n - 2 ≤ x.length := by omega
    have a3 : L.length ≤ x.length := by omega
    have a4 : n ≤ x.length := by omega
    nlinarith
  · simp only [st2_1, rv]
    congr 2
    simp [E, lpT, L, trunc, n, List.flatMap_cons]

/-- **`lpT` is polynomial-time computable.** -/
theorem lpT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    lpT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    lgp_redP 1 10 (fun x => lpT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := lgp_exec_redP x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    lpT (fun t => (congrArg lpT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **`hpI` is polynomial-time computable** (the program `hq_redCmd` of M45). -/
theorem hpI_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    hpI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    hq_redCmd 0 16 (fun x => hpI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := hq_exec_redCmd x
      exact ⟨σ', h1.mono (hq_Tred_le _), by rw [h2, hq_outP_eq]⟩)
    hpI (fun t => (congrArg hpI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **HAMILTONIAN CYCLE ≤ₚ LONGEST PATH**, given the correctness of `LPI = lpT ∘ hpI`. -/
theorem uham_le_lp_of (h : ∀ w, UHamLang w ↔ LPLang (LPI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang LPLang := by
  obtain ⟨hH⟩ := hpI_computable
  obtain ⟨hL⟩ := lpT_computable
  exact ⟨lpT ∘ hpI, Pnp.TM2Comp.comp hH hL, h⟩

end Pnp.Karp.Longest
