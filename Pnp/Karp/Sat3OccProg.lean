import Pnp.Karp.Sat3OccProgC

/-!
# 3-SAT ≤ₚ 3-SAT with at most three occurrences per variable

`s3p_cmd` computes `s3p_T w` (`Pnp/Karp/Sat3OccProgA.lean`) on the bit code of `w`
(phases in `Pnp/Karp/Sat3OccProgC.lean`):

1. `MonoSat.mop_parse`, `trimC 4`, `move 4 0`: stack `0` holds the code of `trunc w`, stack `3`
   holds `n = |w|` marks;
2. `s3p_map`: the clause rows (stack `5` ends with `M = m·(n + 1)` marks);
3. `s3p_loopB`, `emitZ 2`, `emitL [neg, pos, sep]`: the cycle closing rows;
4. `s3p_loopA`: the implication rows.

`s3p_correct` (`Pnp/Karp/Sat3OccProgB.lean`: `SAT3Lang w ↔ S3OLang (s3p_T w)`) makes it a
reduction; `sat3_le_s3o_of` does not need its hypothesis.
-/

namespace Pnp.Karp.Sat3Occ

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT
  Pnp.Karp.Clique

/-! ## The printed word -/

theorem s3p_out_row (n : ℕ) (l : List SatSym) : ∀ (c : List SatSym) (p : ℕ), sep ∉ c →
    s3p_out n p (c ++ sep :: l) =
      s3p_g c ++ (sep :: (zs (2 * (p + (n + 1))) ++ s3p_out n (p + (n + 1)) l))
  | [], p, _ => by simp [s3p_out, s3p_g]
  | s :: c, p, h => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := s3p_out_row n l c p hc
    rw [List.cons_append, s3p_g_cons]
    cases s <;> simp_all [s3p_out]

theorem s3p_np_row (n : ℕ) (l : List SatSym) : ∀ (c : List SatSym) (p : ℕ), sep ∉ c →
    s3p_np n p (c ++ sep :: l) = s3p_np n (p + (n + 1)) l
  | [], p, _ => by simp [s3p_np]
  | s :: c, p, h => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := s3p_np_row n l c p hc
    rw [List.cons_append]
    cases s <;> simp_all [s3p_np]

theorem s3p_np_all (n : ℕ) : ∀ (cs : List (List SatSym)) (p : ℕ), (∀ c ∈ cs, sep ∉ c) →
    s3p_np n p (cs.flatMap (· ++ [sep])) = p + cs.length * (n + 1)
  | [], p, _ => by simp [s3p_np]
  | c :: cs, p, h => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      s3p_np_row n _ c p (h c (List.mem_cons_self ..)),
      s3p_np_all n cs _ (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    simp only [List.length_cons]; ring

theorem s3p_out_all (n : ℕ) : ∀ (cs : List (List SatSym)) (j : ℕ), (∀ c ∈ cs, sep ∉ c) →
    zs (2 * (j * (n + 1))) ++ s3p_out n (j * (n + 1)) (cs.flatMap (· ++ [sep])) =
      (s3p_crs n j cs).flatMap (· ++ [sep]) ++ zs (2 * ((j + cs.length) * (n + 1)))
  | [], j, _ => by simp [s3p_out, s3p_crs]
  | c :: cs, j, h => by
    have ih := s3p_out_all n cs (j + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      s3p_out_row n _ c _ (h c (List.mem_cons_self ..)),
      show j * (n + 1) + (n + 1) = (j + 1) * (n + 1) by ring]
    simp only [s3p_crs, List.flatMap_cons, s3p_cr, List.append_assoc, List.cons_append,
      List.nil_append, List.length_cons] at ih ⊢
    rw [ih, show j + 1 + cs.length = j + (cs.length + 1) by omega]

theorem s3p_outB_all (M : ℕ) : ∀ (d v : ℕ),
    zs (2 * M) ++ s3p_outB M v d =
      ((List.range' v d).flatMap fun u => [s3p_b1 M u, s3p_b2 M u]).flatMap (· ++ [sep]) ++
        zs (2 * M)
  | 0, v => by simp [s3p_outB]
  | d + 1, v => by
    have e : zs (2 * M) ++ s3p_oB M v =
        [s3p_b1 M v, s3p_b2 M v].flatMap (· ++ [sep]) ++ zs (2 * M) := by
      simp [s3p_oB, s3p_b1, s3p_b2, s3p_two, zs, List.append_assoc]
      rw [← List.append_assoc, List.replicate_append_replicate]
    rw [s3p_outB, ← List.append_assoc, e, List.append_assoc, s3p_outB_all M d (v + 1)]
    simp only [List.range'_succ, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
      List.append_nil, List.flatMap_append]

theorem s3p_T_eq (w : List SatSym) : s3p_T w =
    s3p_out w.length 0 (trunc w) ++ (s3p_outB (s3p_M w) 0 w.length ++ (zs (2 * w.length) ++
      ([neg, pos, sep] ++
      ((List.range' 0 (s3p_M w)).map (s3p_a w.length)).flatMap (· ++ [sep])))) := by
  have h1 := s3p_out_all w.length (clauses w) 0 (sep_not_mem_clauses w)
  rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_add,
    show (clauses w).length * (w.length + 1) = s3p_M w from rfl] at h1
  rw [show zs (2 * 0) = [] from rfl, List.nil_append] at h1
  have h2 := s3p_outB_all (s3p_M w) w.length 0
  have h3 : ∀ tail : List SatSym, zs (2 * s3p_M w) ++ (s3p_outB (s3p_M w) 0 w.length ++
      (zs (2 * w.length) ++ ([neg, pos, sep] ++ tail))) =
      ((List.range' 0 w.length).flatMap fun u =>
        [s3p_b1 (s3p_M w) u, s3p_b2 (s3p_M w) u]).flatMap (· ++ [sep]) ++
        ((s3p_b1 (s3p_M w) w.length ++ [sep]) ++ tail) := by
    intro tail
    rw [← List.append_assoc, h2, List.append_assoc]
    congr 1
    simp [s3p_b1, s3p_two, zs, List.append_assoc]
    rw [← List.append_assoc, List.replicate_append_replicate]
  rw [trunc, h1, List.append_assoc, h3, s3p_T, s3p_rows, ← List.range_eq_range',
    ← List.range_eq_range']
  simp only [List.flatMap_append, List.append_assoc, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-! ## The whole program -/

def s3p_cmd : Cmd :=
  .seq MonoSat.mop_parse (.seq (trimC 4) (.seq (move 4 0) (.seq s3p_map (.seq s3p_loopB
    (.seq (emitZ 2) (.seq (emitL [neg, pos, sep]) s3p_loopA))))))

theorem s3p_bound (X n L M : ℕ) (hn : n ≤ X) (hL : L ≤ n) (hM' : M ≤ (n + 1) * (n + 1)) :
    3 * X + 3 + (4 * n + 6 + (2 * (2 * L) + 2 +
      (L * (9 * (0 + (n + 1) * L) + 14 * n + 30) + 2 +
      (n * (18 * n + 18 * M + 41) + 2 + (9 * n + 4 + (2 * (0 + 1 + 1 + 1) + 1 +
      (M * (9 * (0 + M) + 9 * n + 21) + 2))))))) ≤ (X + 2) ^ 11 := by
  set Y := X + 2
  have hY : 2 ≤ Y := by omega
  have hn1 : n + 1 ≤ Y := by omega
  have hM : M ≤ Y * Y := hM'.trans (Nat.mul_le_mul hn1 hn1)
  have hLn : (n + 1) * L ≤ Y * Y := Nat.mul_le_mul hn1 (by omega)
  have e4 : L * (9 * (0 + (n + 1) * L) + 14 * n + 30) ≤ Y * (9 * (Y * Y) + 14 * Y + 30) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e5 : n * (18 * n + 18 * M + 41) ≤ Y * (18 * Y + 18 * (Y * Y) + 41) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e8 : M * (9 * (0 + M) + 9 * n + 21) ≤
      Y * Y * (9 * (Y * Y) + 9 * Y + 21) := Nat.mul_le_mul hM (by omega)
  have hY7 : 2 ^ 7 ≤ Y ^ 7 := Nat.pow_le_pow_left hY 7
  have e11 : Y ^ 11 = Y ^ 7 * (Y * Y * (Y * Y)) := by ring
  have hQ : 4 ≤ Y * Y := by nlinarith
  have h3 : Y * (Y * Y) ≤ Y * Y * (Y * Y) := Nat.mul_le_mul_right _ (by nlinarith)
  have hYQ : Y ≤ Y * Y := by nlinarith
  have hP : 128 * (Y * Y * (Y * Y)) ≤ Y ^ 11 := by
    rw [e11]; exact Nat.mul_le_mul_right _ (by simpa using hY7)
  have f4 : Y * (9 * (Y * Y) + 14 * Y + 30) = 9 * (Y * (Y * Y)) + 14 * (Y * Y) + 30 * Y := by
    ring
  have f5 : Y * (18 * Y + 18 * (Y * Y) + 41) = 18 * (Y * Y) + 18 * (Y * (Y * Y)) + 41 * Y := by
    ring
  have f8 : Y * Y * (9 * (Y * Y) + 9 * Y + 21) =
      9 * (Y * Y * (Y * Y)) + 9 * (Y * (Y * Y)) + 21 * (Y * Y) := by ring
  have g1 : 2 * (Y * (Y * Y)) ≤ Y * Y * (Y * Y) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith)
  have g2 : 4 * (Y * Y) ≤ Y * Y * (Y * Y) := Nat.mul_le_mul_right _ hQ
  omega

theorem s3p_exec_cmd (x : Str) : ∃ σ', ExecLe s3p_cmd (init [x]).stk (.norm σ') (tb 11 x.length) ∧
    σ' 1 = ((s3p_T (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set I := (init [x]).stk
  set n := w.length
  set Tc := (trunc w).flatMap ic
  have hwx : n ≤ x.length := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ n := length_trunc_le w
  have hmw : (clauses w).length ≤ n := length_clauses_le w
  have hT : Tc.length = 2 * (trunc w).length := length_flatMap_ic _
  have h0 : I 0 = x := rfl
  have he : ∀ j, j ≠ 0 → I j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [I, init]
  have p1 := MonoSat.mop_ex_parse x I h0
  set σ1 := update (update (update I 0 []) 4 ((w.flatMap ic).reverse ++ I 4)) 3
    (List.replicate n true ++ I 3)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 (Tc.reverse)
  have p3 := exec_move (a := 4) (b := 0) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 0 ((σ2 4).reverse ++ σ2 0) = s3p_S Tc [] 0 n 0 0 I := by
    funext j
    simp only [σ2, σ1, s3p_S, S, update_apply]
    split_ifs <;> subst_vars <;> simp_all [enc]
  rw [e3] at p3
  have p4 := s3p_ex_map n I (trunc w) 0 []
  rw [show s3p_np n 0 (trunc w) = s3p_M w by
    rw [trunc, s3p_np_all n (clauses w) 0 (sep_not_mem_clauses w), Nat.zero_add]; rfl] at p4
  have p5 := s3p_ex_loopB (s3p_M w) I n 0 ([] ++ s3p_out n 0 (trunc w))
  rw [Nat.zero_add] at p5
  have p6 := s3p_ex_Z2 [] ([] ++ s3p_out n 0 (trunc w) ++ s3p_outB (s3p_M w) 0 n) n 0
    (s3p_M w) 0 I
  have p7 := s3p_ex_L [] ([] ++ s3p_out n 0 (trunc w) ++ s3p_outB (s3p_M w) 0 n ++ zs (2 * n))
    n 0 (s3p_M w) 0 I [neg, pos, sep]
  have p8 := s3p_ex_loopA n I (s3p_M w) 0
    ([] ++ s3p_out n 0 (trunc w) ++ s3p_outB (s3p_M w) 0 n ++ zs (2 * n) ++ [neg, pos, sep])
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm (p5.seq_norm
    (p6.seq_norm (p7.seq_norm p8))))))).mono ?_, ?_⟩
  · simp only [tb, σ2, update_self, List.length_reverse, List.length_cons, List.length_nil]
    rw [hT]
    exact s3p_bound x.length n (trunc w).length (s3p_M w) hwx hLw
      (Nat.mul_le_mul (by omega) le_rfl)
  · rw [s3p_S_1, s3p_T_eq]; simp [enc, n]

/-- **3-SAT ≤ₚ 3-SAT with at most three occurrences per variable** (the hypothesis is not
needed: the program computes `s3p_T`, whose correctness `s3p_correct` is proved directly). -/
theorem sat3_le_s3o_of (_h : ∀ w, SAT3Lang w ↔ S3OLang (S3OI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SAT3Lang S3OLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    s3p_cmd 1 11 (fun x => s3p_T (FunBridge.dec2 x)) s3p_exec_cmd s3p_T
    (fun w => by
      show s3p_T w = s3p_T (FunBridge.dec2 (w.flatMap ic))
      rw [FunBridge.dec2_flatMap_ic])
  exact ⟨s3p_T, hc, fun w => s3p_correct w⟩

end Pnp.Karp.Sat3Occ
