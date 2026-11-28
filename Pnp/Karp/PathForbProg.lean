import Pnp.Karp.PathForbProgD
import Pnp.CookLevin.FunBridge

/-!
# The PATH WITH FORBIDDEN PAIRS reduction program, part 5: the whole program, SAT ≤ₚ PF

`pfp_redCmd`, on the bit string `x` on stack `0` (`w = dec2 x`):

1. `parseLoop`, `trimC 4`, `move 4 2`: stack `2` holds the code `W` of `trunc w`;
2. `pfp_cnt`: `L = |trunc w| + 1 = NV w`, `M = mC w`;
3. `pfp_hd` (header rows), `pfp_phA` (`cRow`s), `[sep]`, `pfp_phC` (`lRow`s), `pfp_phD`
   (empty rows), `pfp_phE` (`fRow`s).

`pfp_pfI_eq` (`Pnp/Karp/PathForbProgD.lean`) shows that this prints `pfI w`; `pfp_exec` bounds
the run by a polynomial, and `sat_le_pf_of` follows from `FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem pfp_cpW3 (W Q : Str) (E : List SatSym) (s : pfp_R) :
    ExecLe (copyVia 2 3 11) (pfp_S W [] Q E s) (.norm (pfp_S W W Q E s)) (5 * W.length + 4) := by
  refine (ExecLe.of (exec_copyVia (a := 2) (b := 3) (t := 11) (by decide) (by decide)
    (by decide) _ (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg11]; rfl))).cast ?_
    (by simp [pfp_S])
  simp only [pfp_S, st2_2, st2_3, List.append_nil]; rw [upd2_3]

/-! ## The phases -/

def pfp_phA : Cmd :=
  .seq (copyVia 6 9 11) (.seq (.push 9 true) (.seq (copyVia 6 8 11) (.seq (copyVia 2 3 11)
    (.seq pfp_aLoop (drain 9)))))

theorem pfp_ex_phA (V : ℕ) (cs : List (List SatSym)) (E : List SatSym) (s : pfp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : s.M = cs.length) (hC : s.C = 0)
    (hA : s.A = 0) (hML : s.M + 1 + s.M * s.L ≤ V) (hL : s.L ≤ V)
    (hW : (pfp_code cs).length ≤ V) :
    ExecLe pfp_phA (pfp_S (pfp_code cs) [] [] E s)
      (.norm (pfp_S (pfp_code cs) [] [] (E ++ pfp_it (pfp_FA s.M s.L) 0 cs) s))
      (V * (20 * V + 21) + 20 * V + 30) := by
  set W := pfp_code cs
  have p1 : ExecLe (copyVia 6 9 11) (pfp_S W [] [] E s) (.norm (pfp_S W [] [] E {s with A := s.M}))
      (5 * s.M + 4) :=
    (pfp_copy W [] [] E s pfp_ok6 pfp_ok9 (by norm_num)).cast (by simp [hA]) (by simp)
  have p2 : ExecLe (.push 9 true) (pfp_S W [] [] E {s with A := s.M})
      (.norm (pfp_S W [] [] E {s with A := s.M + 1})) 1 :=
    (pfp_push W [] [] E _ pfp_ok9).cast (by simp) le_rfl
  have p3 : ExecLe (copyVia 6 8 11) (pfp_S W [] [] E {s with A := s.M + 1})
      (.norm (pfp_S W [] [] E {s with A := s.M + 1, C := s.M})) (5 * s.M + 4) :=
    (pfp_copy W [] [] E _ pfp_ok6 pfp_ok8 (by norm_num)).cast (by simp [hC]) (by simp)
  have p4 := pfp_cpW3 W [] E {s with A := s.M + 1, C := s.M}
  have p5 := pfp_ex_aLoop V W [] cs 0 E {s with A := s.M + 1, C := s.M} hcs (by simp [hM])
    (by simp) (by simp only [Nat.zero_add]; rw [← hM]; exact hML) hL
  have p6 : ExecLe (drain 9) (pfp_S W [] [] (E ++ pfp_it (pfp_FA s.M s.L) 0 cs)
      {s with A := s.M + 1 + (0 + cs.length) * s.L, C := 0})
      (.norm (pfp_S W [] [] (E ++ pfp_it (pfp_FA s.M s.L) 0 cs) s))
      (2 * (s.M + 1 + (0 + cs.length) * s.L) + 2) :=
    (pfp_drain W [] [] _ _ pfp_ok9).cast (by congr 2; cases s; simp_all) (by simp)
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm (p5.seq_norm p6))))).cast rfl ?_
  have hm : cs.length * (20 * V + 21) ≤ V * (20 * V + 21) := Nat.mul_le_mul_right _ (by omega)
  have hm' : s.M * (20 * V + 21) ≤ V * (20 * V + 21) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.zero_add, ← hM]
  omega

def pfp_phC : Cmd :=
  .seq (.push 9 true) (.seq (copyVia 6 8 11) (.seq (copyVia 2 3 11) (.seq pfp_cLoop (drain 9))))

theorem pfp_ex_phC (V : ℕ) (cs : List (List SatSym)) (E : List SatSym) (s : pfp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : s.M = cs.length) (hC : s.C = 0)
    (hA : s.A = 0) (hD : s.D = 0) (hMV : s.M + 1 ≤ V) (hL : s.L ≤ V)
    (hW : (pfp_code cs).length ≤ V) :
    ExecLe pfp_phC (pfp_S (pfp_code cs) [] [] E s)
      (.norm (pfp_S (pfp_code cs) [] [] (E ++ pfp_it (pfp_FC s.L) 0 cs) s))
      (V * (pfp_BC V + 1) + 20 * V + 20) := by
  set W := pfp_code cs
  have p1 : ExecLe (.push 9 true) (pfp_S W [] [] E s) (.norm (pfp_S W [] [] E {s with A := 1})) 1 :=
    (pfp_push W [] [] E _ pfp_ok9).cast (by simp [hA]) le_rfl
  have p2 : ExecLe (copyVia 6 8 11) (pfp_S W [] [] E {s with A := 1})
      (.norm (pfp_S W [] [] E {s with A := 1, C := s.M})) (5 * s.M + 4) :=
    (pfp_copy W [] [] E _ pfp_ok6 pfp_ok8 (by norm_num)).cast (by simp [hC]) (by simp)
  have p3 := pfp_cpW3 W [] E {s with A := 1, C := s.M}
  have p4 := pfp_ex_cLoop V W [] cs 0 E {s with A := 1, C := s.M} hcs (by simp [hM]) rfl
    (by simp [hD]) (by omega) hL
  have p5 : ExecLe (drain 9) (pfp_S W [] [] (E ++ pfp_it (pfp_FC s.L) 0 cs)
      {s with A := 0 + 1 + cs.length, C := 0})
      (.norm (pfp_S W [] [] (E ++ pfp_it (pfp_FC s.L) 0 cs) s)) (2 * (0 + 1 + cs.length) + 2) :=
    (pfp_drain W [] [] _ _ pfp_ok9).cast (by congr 2; cases s; simp_all) (by simp)
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5)))).cast rfl ?_
  have hm : cs.length * (pfp_BC V + 1) ≤ V * (pfp_BC V + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

def pfp_dL : Cmd := .loop (.pop 8 .brk (emL [sep]) (emL [sep]))

def pfp_phD : Cmd := .seq (emL [sep]) (.seq (copyVia 6 8 11) pfp_dL)

theorem pfp_ex_phD (V : ℕ) (W : Str) (E : List SatSym) (s : pfp_R) (hC : s.C = 0)
    (hMV : s.M ≤ V) :
    ExecLe pfp_phD (pfp_S W [] [] E s)
      (.norm (pfp_S W [] [] (E ++ ([sep] ++ List.replicate s.M sep)) s)) (10 * V + 10) := by
  have p1 := pfp_em_emL [sep] s W [] [] E
  have p2 : ExecLe (copyVia 6 8 11) (pfp_S W [] [] (E ++ [sep]) s)
      (.norm (pfp_S W [] [] (E ++ [sep]) {s with C := s.M})) (5 * s.M + 4) :=
    (pfp_copy W [] [] _ _ pfp_ok6 pfp_ok8 (by norm_num)).cast (by simp [hC]) (by simp)
  have p3 := pfp_rep1 pfp_ok8 sep W [] [] s.M (E ++ [sep]) {s with C := s.M} (by simp)
  have e : pfp_set {s with C := s.M} 8 0 = s := by simp only [pfp_set8]; cases s; simp_all
  rw [e] at p3
  refine (p1.seq_norm (p2.seq_norm p3)).cast (by simp [List.append_assoc]) ?_
  simp only [List.length_cons, List.length_nil]
  omega

def pfp_phE : Cmd := .seq (copyVia 6 8 11) (.seq (copyVia 2 3 11) pfp_eLoop)

theorem pfp_ex_phE (V : ℕ) (cs : List (List SatSym)) (E : List SatSym) (s : pfp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hW : (pfp_code cs).length ≤ V)
    (hP : pfp_PE V cs V s) (hC : s.C = 0) (hJ : s.J = 0) (hD : s.D = 0) :
    ExecLe pfp_phE (pfp_S (pfp_code cs) [] [] E s)
      (.norm (pfp_S (pfp_code cs) [] [] (E ++ cs.flatMap (pfp_eC s.M s.L cs)) s))
      (V * (V * (pfp_BE V + 2) + 15 * V + 21) + 10 * V + 10) := by
  set W := pfp_code cs
  have hM : s.M = cs.length := hP.2.2.2.2.1
  have hMV : s.M ≤ V := hP.2.2.2.2.2.1
  have p1 : ExecLe (copyVia 6 8 11) (pfp_S W [] [] E s)
      (.norm (pfp_S W [] [] E {s with C := s.M})) (5 * s.M + 4) :=
    (pfp_copy W [] [] _ _ pfp_ok6 pfp_ok8 (by norm_num)).cast (by simp [hC]) (by simp)
  have p2 := pfp_cpW3 W [] E {s with C := s.M}
  have p3 := pfp_ex_eLoop V cs hcs hW cs E {s with C := s.M} hcs (by simp [hM]) hP hJ hD
  have e : ({ ({s with C := s.M} : pfp_R) with C := 0 } : pfp_R) = s := by cases s; simp_all
  rw [e] at p3
  refine (p1.seq_norm (p2.seq_norm p3)).cast rfl ?_
  have hm : cs.length * (V * (pfp_BE V + 2) + 15 * V + 21) ≤
      V * (V * (pfp_BE V + 2) + 15 * V + 21) := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## The whole program -/

/-- The reduction program. -/
def pfp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) (.seq (.push 5 true)
  (.seq pfp_cnt (.seq pfp_hd (.seq pfp_phA (.seq (emL [sep]) (.seq pfp_phC
  (.seq pfp_phD pfp_phE))))))))))

/-- Time bound of the program (`V = (n + 2) ^ 2`). -/
def pfp_Tred (n : ℕ) : ℕ :=
  30 * n + 30 + ((n + 2) ^ 2 * (9 * (n + 2) ^ 2 + 7) + 30 * (n + 2) ^ 2 + 40) +
    ((n + 2) ^ 2 * (20 * (n + 2) ^ 2 + 21) + 20 * (n + 2) ^ 2 + 30) + 3 +
    ((n + 2) ^ 2 * (pfp_BC ((n + 2) ^ 2) + 1) + 20 * (n + 2) ^ 2 + 20) +
    (10 * (n + 2) ^ 2 + 10) +
    ((n + 2) ^ 2 * ((n + 2) ^ 2 * (pfp_BE ((n + 2) ^ 2) + 2) + 15 * (n + 2) ^ 2 + 21) +
      10 * (n + 2) ^ 2 + 10)

theorem pfp_rg_zero : (fun _ : ℕ => (0 : ℕ)) = pfp_rg ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  funext r; simp only [pfp_rg]; split_ifs <;> rfl

theorem pfp_exec (x : Str) : ∃ σ', ExecLe pfp_redCmd (init [x]).stk (.norm σ')
    (pfp_Tred x.length) ∧ σ' 1 = ((pfI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set cs := clauses w
  set W := pfp_code cs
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
  have hVx : x.length + 1 ≤ V := by simp only [V]; nlinarith
  have hNV : N ≤ V := by omega
  have hMV : M + 1 ≤ V := by omega
  have hWV : W.length ≤ V := by simp only [V]; nlinarith
  have hMLV : M + 1 + M * N ≤ V := by
    have : M * N ≤ x.length * (x.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    simp only [V]; nlinarith
  have hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V := fun c hc =>
    ⟨sep_not_mem_clauses w c hc, by have := pfp_len w c hc; omega⟩
  -- initial phase
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) =
      pfp_S W [] [] [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    simp only [pfp_S]; rw [← pfp_rg_zero]
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, hWL]
    split_ifs <;> simp_all
  rw [e3] at p3
  have q1 : ExecLe (copyVia 2 4 11) (pfp_S W [] [] [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (pfp_S W [] W [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) (5 * W.length + 4) :=
    ex_copyW _ _ (pfp_rg11 _)
  have q2 : ExecLe (.push 5 true) (pfp_S W [] W [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (pfp_S W [] W [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩)) 1 :=
    (pfp_push W [] W [] _ pfp_ok5).cast (by simp) le_rfl
  set s0 : pfp_R := ⟨N, M, 0, 0, 0, 0, 0, 0, 0⟩
  have q3 : ExecLe pfp_cnt (pfp_S W [] W [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (pfp_S W [] [] [] s0)) (4 * L.length + 2) :=
    (pfp_ex_cnt W [] L [] ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩).cast
      (by simp only [s0, hcnt, hN]; congr 3 <;> omega) le_rfl
  -- the rows
  have q4 := pfp_ex_hd V s0 rfl (by simp only [s0]; omega) hNV W [] [] []
  set E1 := [] ++ pfp_hdO M N
  have q5 := pfp_ex_phA V cs E1 s0 hcs hMc rfl rfl hMLV hNV hWV
  set E2 := E1 ++ pfp_it (pfp_FA M N) 0 cs
  have q6 := pfp_em_emL [sep] s0 W [] [] E2
  have q7 := pfp_ex_phC V cs (E2 ++ [sep]) s0 hcs hMc rfl rfl rfl hMV hNV hWV
  set E3 := E2 ++ [sep] ++ pfp_it (pfp_FC N) 0 cs
  have q8 := pfp_ex_phD V W E3 s0 rfl (by simp only [s0]; omega)
  set E4 := E3 ++ ([sep] ++ List.replicate M sep)
  have q9 := pfp_ex_phE V cs E4 s0 hcs hWV
    ⟨rfl, rfl, rfl, hNV, hMc, by simp only [s0]; omega, by simp only [s0]; omega⟩ rfl rfl rfl
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm (q2.seq_norm
    (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm (q7.seq_norm (q8.seq_norm
    q9))))))))))).cast rfl ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse, length_flatMap_ic, pfp_Tred]
    rw [show (x.length + 2) ^ 2 = V from rfl]
    clear p1 p2 p3 q1 q2 q3 q4 q5 q6 q7 q8 q9
    simp only [List.length_cons, List.length_nil]
    omega
  · simp only [pfp_S1, rv, E4, E3, E2, E1, List.nil_append]
    rw [pfp_pfI_eq w]

theorem pfp_Tred_le (n : ℕ) : pfp_Tred n ≤ tb 18 n := by
  unfold pfp_Tred tb
  set P := n + 2
  set V := P ^ 2
  have hP : 2 ≤ P := by omega
  have hV : 4 ≤ V := by simp only [V]; nlinarith
  have hBC : pfp_BC V ≤ 44 * V ^ 2 := by unfold pfp_BC; nlinarith
  have hBE : pfp_BE V ≤ 111 * V ^ 2 := by unfold pfp_BE; nlinarith
  have h1 : V * (V * (pfp_BE V + 2) + 15 * V + 21) ≤ V * (V * (111 * V ^ 2 + 2) + 15 * V + 21) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h2 : V * (pfp_BC V + 1) ≤ V * (44 * V ^ 2 + 1) := Nat.mul_le_mul_left _ (by omega)
  have hPV : P ≤ V := by simp only [V]; nlinarith
  have hn : 30 * n + 30 ≤ 30 * V := by have : P = n + 2 := rfl; omega
  have hV4 : V * (V * (111 * V ^ 2 + 2) + 15 * V + 21) + V * (44 * V ^ 2 + 1) +
      V * (9 * V + 7) + V * (20 * V + 21) + 200 * V + 200 ≤ 1000 * V ^ 4 := by
    have a1 : V ≤ V ^ 2 := by nlinarith
    have a2 : V ^ 2 ≤ V ^ 3 := by nlinarith
    have a3 : V ^ 3 ≤ V ^ 4 := by nlinarith
    nlinarith
  have e : P ^ 18 = P ^ 10 * V ^ 4 := by simp only [V]; ring
  have h10 : 2 ^ 10 ≤ P ^ 10 := Nat.pow_le_pow_left hP 10
  have h4 : 1000 * V ^ 4 ≤ P ^ 10 * V ^ 4 := Nat.mul_le_mul_right _ (by norm_num at h10; omega)
  rw [e]
  omega

/-- `pfI` is polynomial-time computable. -/
theorem pfp_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    pfI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    pfp_redCmd 1 18 (fun x => pfI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := pfp_exec x
      exact ⟨σ', h1.mono (pfp_Tred_le _), h2⟩)
    pfI (fun t => (congrArg pfI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ PATH WITH FORBIDDEN PAIRS**, given the correctness of the instance `pfI`. -/
theorem sat_le_pf_of (h : ∀ w, SATLang w ↔ PFLang (pfI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang PFLang := by
  obtain ⟨hc⟩ := pfp_computable
  exact ⟨pfI, hc, h⟩

end Pnp.Karp.PathForb
