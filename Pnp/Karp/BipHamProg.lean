import Pnp.Karp.BipHamProgB

/-!
# The bipartite HAMILTONIAN CYCLE reduction program: DHAM ≤ₚ BHAM

`bhp_redCmd`, on the bit string `x` on stack `0`, prints `BHI w` (`w = dec2 x`,
`Pnp/Karp/BipHam.lean`) on stack `0`: `parseLoop`, `trimC 4`, `move 4 1` (as in `dp_redCmd`),
then `bhp_main` (`Pnp/Karp/BipHamProgB.lean`).  `bhp_out_eq` identifies the printed word with
`BHI w`; the run takes at most `4000 (|x| + 2)^4 ≤ tb 16 |x|` steps, and `dham_le_bham_of`
follows from `FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.BipHam

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The printed word is `BHI w` -/

theorem bhp_range4 {α : Type} (f : ℕ → List α) : ∀ n : ℕ,
    (List.range (4 * n)).flatMap f =
      (List.range n).flatMap (fun u => f (4 * u) ++ f (4 * u + 1) ++ f (4 * u + 2) ++ f (4 * u + 3))
  | 0 => rfl
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    simp only [List.range_succ, List.flatMap_append, bhp_range4 f n, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]

theorem bhp_map4 {α : Type} (g : ℕ → α) (n : ℕ) :
    (List.range (4 * n)).map g =
      (List.range n).flatMap (fun v => [g (4 * v), g (4 * v + 1), g (4 * v + 2), g (4 * v + 3)]) := by
  rw [List.map_eq_flatMap, bhp_range4]; simp

theorem bhp_row0 (x : List SatSym) (n u : ℕ) :
    bhRow x n (4 * u) = bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B0) 0 n := by
  rw [bhRow, bhp_map4, bhp_seg, List.range_eq_range']
  congr 1; funext v
  have h3 : ¬ (4 * u % 4 = 3) := by omega
  simp only [h3, if_false, bhp_g]
  by_cases h : v = u
  · subst h; simp [bhp_B0]
  · simp only [h, if_false, bhp_Z4]
    simp only [List.cons.injEq]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> rw [if_neg (by omega)]

theorem bhp_row1 (x : List SatSym) (n u : ℕ) :
    bhRow x n (4 * u + 1) = bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B1) 0 n := by
  rw [bhRow, bhp_map4, bhp_seg, List.range_eq_range']
  congr 1; funext v
  have h3 : ¬ ((4 * u + 1) % 4 = 3) := by omega
  simp only [h3, if_false, bhp_g]
  by_cases h : v = u
  · subst h; simp only [if_true, bhp_B1, List.cons.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split_ifs) <;> first | rfl | omega | trivial
  · simp only [h, if_false, bhp_Z4]
    simp only [List.cons.injEq]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> rw [if_neg (by omega)]

theorem bhp_row2 (x : List SatSym) (n u : ℕ) :
    bhRow x n (4 * u + 2) = bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B2) 0 n := by
  rw [bhRow, bhp_map4, bhp_seg, List.range_eq_range']
  congr 1; funext v
  have h3 : ¬ ((4 * u + 2) % 4 = 3) := by omega
  simp only [h3, if_false, bhp_g]
  by_cases h : v = u
  · subst h; simp only [if_true, bhp_B2, List.cons.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split_ifs) <;> first | rfl | omega | trivial
  · simp only [h, if_false, bhp_Z4]
    simp only [List.cons.injEq]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> rw [if_neg (by omega)]

theorem bhp_sym_ent (x : List SatSym) (u v : ℕ) :
    dp_sym (hv_goS (dp_oh v) (clauses x) (dp_oh u)) = if ent x u v = pos then pos else zero := by
  rw [dp_goS_oh, dp_anyHit_oh]
  change dp_sym (isPos (ent x u v)) = _
  cases ent x u v <;> simp [dp_sym, isPos]

theorem bhp_row3 (x : List SatSym) (u : ℕ) :
    bhRow x (clauses x).length (4 * u + 3) =
      bhp_seg u (bhp_f3 (clauses x) u) (fun _ => bhp_Z4) 0 (clauses x).length := by
  rw [bhRow, bhp_map4, bhp_seg, List.range_eq_range']
  congr 1; funext v
  have h3 : (4 * u + 3) % 4 = 3 := by omega
  have hd : (4 * u + 3) / 4 = u := by omega
  have e0 : (4 * v) % 4 = 0 := by omega
  have e1 : ¬ ((4 * v + 1) % 4 = 0) := by omega
  have e2 : ¬ ((4 * v + 2) % 4 = 0) := by omega
  have e3 : ¬ ((4 * v + 3) % 4 = 0) := by omega
  have d0 : 4 * v / 4 = v := by omega
  simp only [h3, hd, e0, d0, e1, e2, e3, if_true, false_and, if_false, true_and, bhp_g]
  by_cases h : v = u
  · subst h; simp [bhp_Z4]
  · simp [h, bhp_f3, bhp_sym_ent]

theorem bhp_out_eq (x : List SatSym) : bhp_out (clauses x) = BHI x := by
  unfold bhp_out BHI
  split_ifs with hn
  · rfl
  · rw [List.flatMap_map, bhp_range4, bhp_us, ← List.range_eq_range']
    congr 1; funext u
    simp only [bhp_U, bhp_row0, bhp_row1, bhp_row2, bhp_row3, List.append_assoc]

/-! ## The program and its time bound -/

/-- The reduction program. -/
def bhp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) bhp_main))

/-- The time bound. -/
def bhp_Tred (L : ℕ) : ℕ := 4000 * (L + 2) ^ 4

theorem bhp_bound (L n t S : ℕ) (hn : n ≤ L) (ht : t ≤ L) (hS : S ≤ L) :
    (2 * L + 3) + (4 * L + 6) + (2 * (2 * t) + 2) + (18 * (2 * t) + 20 * n + 30 +
      n * (4 * (n * (2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24)
        + 7 + 3) + 15 * n + 30) + 1 + 1)) ≤ bhp_Tred L := by
  unfold bhp_Tred
  set A := L + 2
  have hn' : n ≤ A := by omega
  have ht' : t ≤ A := by omega
  have hS' : S ≤ A := by omega
  have hA : 2 ≤ A := by omega
  have hAA : 4 ≤ A * A := by nlinarith
  have hAAA : 8 ≤ A * A * A := by nlinarith
  have hP : 2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24) + 7 + 3
      ≤ 110 * (A * A) := by nlinarith [Nat.mul_le_mul hn' hn']
  have hR : n * (2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8) + 24)
        + 7 + 3) + 15 * n + 30 ≤ 125 * (A * A * A) := by
    have := Nat.mul_le_mul hn' hP
    nlinarith
  have hT : n * (4 * (n * (2 * (5 * (2 * t) + 26 * n + (10 * S + n * (7 * n + 20) + 2 * n + 8)
      + 24) + 7 + 3) + 15 * n + 30) + 1 + 1) ≤ 510 * (A * (A * A * A)) := calc
    _ ≤ A * (510 * (A * A * A)) := Nat.mul_le_mul hn' (by omega)
    _ = 510 * (A * (A * A * A)) := by ring
  have e : A ^ 4 = A * (A * A * A) := by ring
  rw [e]
  have h4 : 8 * A ≤ A * (A * A * A) := by nlinarith
  have h5 : 16 ≤ A * (A * A * A) := by nlinarith
  omega

theorem bhp_exec_redCmd (x : Str) : ∃ σ', ExecLe bhp_redCmd (init [x]).stk (.norm σ')
    (bhp_Tred x.length) ∧ σ' 0 = ((BHI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ₁ := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ₁ (by simp [σ₁, he 4 (by decide)])
  set σ₂ := update σ₁ 4 (((trunc w).flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 4 []) 1 ((σ₂ 4).reverse ++ σ₂ 1) =
      (hv_s0 [] (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 4 by omega]
  rw [hσ] at p3
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  obtain ⟨s, p4, hs⟩ := bhp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    simp only [bhp_Pu, dp_P, hv_Tsc_eq, htl, hen]
    have hb := bhp_bound x.length (clauses w).length (trunc w).length
      ((clauses w).map List.length).sum (by omega) (by omega) (by omega)
    omega
  · rw [hv_st0, hs, bhp_out_eq]; rfl

theorem bhp_Tred_le (n : ℕ) : bhp_Tred n ≤ tb 16 n := by
  unfold bhp_Tred tb
  have h12 : 2 ^ 12 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
  have e : (n + 2) ^ 16 = (n + 2) ^ 12 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 4000 ≤ (n + 2) ^ 12 := le_trans (by norm_num) h12
  exact Nat.mul_le_mul_right _ this

/-! ## The reduction -/

/-- **DIRECTED HAMILTONIAN CYCLE ≤ₚ bipartite HAMILTONIAN CYCLE** (official polynomial-time
many-one reducibility), given the correctness of the reduction instance `BHI`. -/
theorem dham_le_bham_of (h : ∀ x, DHamLang x ↔ BHamLang (BHI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DHamLang BHamLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    bhp_redCmd 0 16 (fun x => BHI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := bhp_exec_redCmd x
      exact ⟨σ', h1.mono (bhp_Tred_le _), h2⟩)
    BHI (fun t => (congrArg BHI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨BHI, hc, h⟩

end Pnp.Karp.BipHam
