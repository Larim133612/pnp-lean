import Pnp.Karp.KernelProgB

/-!
# A polynomial-time program for the KERNEL transformer `kerT`

`kp_cmd`, on the bit string `x` on stack `0` (`w = dec2 x`, layout `st2`):

1. `ssp_parse`, `trimC 4`, `move 4 2` (`Pnp/Karp/SetSplitProg.lean`): stack `2` holds the code
   `W` of `trunc w`, register `5 = |w|`;
2. `copyVia 2 4 11`, `kp_cntL`: register `7 = M = |clauses w|`, register `8 = 3M`;
3. `copyVia 2 3 11`, `kp_clLoop`: the rows of the clause vertices (`Pnp/Karp/KernelProgB.lean`);
4. `kp_litLoop`: the rows of the literal vertices.

`sat_le_ker_of` turns it into the polynomial-time reduction SAT ≤ₚ KERNEL.
-/

namespace Pnp.Karp.Kernel

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SetSplit

/-! ## The printed word is `kerT w` -/

theorem cRows_aux (M : ℕ) (cs : List (List SatSym)) : ∀ (r : List (List SatSym)) (m : ℕ),
    cs.drop m = r →
    ((List.range' m r.length).flatMap fun j =>
      (List.range 3).map fun k => cRow M j k (cs.getD j [])).flatMap (· ++ [sep]) = outC M m r
  | [], m, _ => by simp [outC]
  | c :: r, m, h => by
    have hm : cs[m]? = some c := by
      have := congrArg (fun l : List (List SatSym) => l[0]?) h
      simpa using this
    have hd : cs.drop (m + 1) = r := by
      rw [← List.drop_drop, h]; rfl
    have ih := cRows_aux M cs r (m + 1) hd
    rw [List.length_cons, List.range'_succ, List.flatMap_cons, List.flatMap_append, ih]
    simp only [outC, blk, List.getD_eq_getElem?_getD, hm, Option.getD_some]

theorem cRows_eq (cs : List (List SatSym)) :
    (cRows cs).flatMap (· ++ [sep]) = outC cs.length 0 cs := by
  rw [cRows, show List.range cs.length = List.range' 0 cs.length from List.range_eq_range']
  exact cRows_aux cs.length cs cs 0 rfl

theorem lRows_aux (M : ℕ) : ∀ (n i : ℕ),
    ((List.range' i n).flatMap fun i =>
      [List.replicate (3 * M + 2 * i + 1) zero ++ [pos], List.replicate (3 * M + 2 * i) zero ++
        [pos]]).flatMap (· ++ [sep]) = litO (3 * M + 2 * i) n
  | 0, i => by simp [litO]
  | n + 1, i => by
    rw [List.range'_succ, List.flatMap_cons, List.flatMap_append, lRows_aux M n (i + 1)]
    rw [show 3 * M + 2 * (i + 1) = 3 * M + 2 * i + 2 by ring]
    simp [litO, List.replicate_succ', List.append_assoc]

theorem kerT_eq (w : List SatSym) :
    [] ++ outC (clauses w).length 0 (clauses w) ++ litO (3 * (clauses w).length) w.length =
      kerT w := by
  rw [kerT, List.flatMap_append, cRows_eq, lRows, List.range_eq_range']
  have := lRows_aux (clauses w).length w.length 0
  simp only [Nat.mul_zero, Nat.add_zero] at this
  rw [this, List.nil_append]

/-! ## The whole program -/

def kp_cmd : Cmd :=
  .seq ssp_parse (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) (.seq kp_cntL
    (.seq (copyVia 2 3 11) (.seq kp_clLoop kp_litLoop))))))

theorem kp_bound (n a b c d : ℕ) (ha : a ≤ n) (hb : b ≤ a) (hc : c ≤ n) (hd : d ≤ n) :
    3 * n + 3 + (4 * a + 6 + (2 * (2 * b) + 2 + (5 * (2 * b) + 4 + (6 * b + 2 +
      (5 * (2 * b) + 4 + (c * (100 * (3 * n) + 200) + 2 + (d * (16 * (5 * n) + 30) + 2)))))))
      ≤ (n + 2) ^ 11 := by
  have e : (n + 2) ^ 11 = (n + 2) ^ 2 * (n + 2) ^ 9 := by ring
  have h9 : 2 ^ 9 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have hc' : c * (100 * (3 * n) + 200) ≤ n * (100 * (3 * n) + 200) := Nat.mul_le_mul_right _ hc
  have hd' : d * (16 * (5 * n) + 30) ≤ n * (16 * (5 * n) + 30) := Nat.mul_le_mul_right _ hd
  have h2 : 400 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 9 := by
    have : 400 ≤ (n + 2) ^ 9 := le_trans (by norm_num) h9
    nlinarith [Nat.zero_le ((n + 2) ^ 2)]
  rw [e]; nlinarith

theorem exec_kp_cmd (x : Str) : ∃ σ', ExecLe kp_cmd (init [x]).stk (.norm σ')
    (tb 11 x.length) ∧ σ' 1 = ((kerT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set cs := clauses w
  set M := cs.length
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hMw : M ≤ w.length := length_clauses_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_ssp_parse x _ h0
  set σ1 := update (update (update (init [x]).stk 0 []) 4
    ((w.flatMap ic).reverse ++ (init [x]).stk 4)) 5
    (List.replicate w.length true ++ (init [x]).stk 5)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  set v0 : ℕ → ℕ := update (fun _ => 0) 5 w.length
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) = st2 W [] [] (rv []) v0 := by
    funext j
    by_cases hj : j < 6
    · interval_cases j <;> simp [σ2, σ1, he, W, L, Clique.st2, v0]
    · rw [st2_reg (by omega)]
      simp [σ2, σ1, he j (by omega), show j ≠ 0 by omega, show j ≠ 2 by omega,
        show j ≠ 4 by omega, show j ≠ 5 by omega, v0]
  rw [e3] at p3
  have q1 := ex_copyW (W := W) (O := []) (rv []) v0 (by simp [v0])
  have q2 := ex_kp_cntL W [] (rv []) L v0
  have hcnt : L.count sep = M := count_sep_rows cs (sep_not_mem_clauses w)
  set v1 := update (update v0 7 (v0 7 + L.count sep)) 8 (v0 8 + 3 * L.count sep)
  have v1_5 : v1 5 = w.length := by simp [v1, v0]
  have v1_6 : v1 6 = 0 := by simp [v1, v0]
  have v1_7 : v1 7 = M := by simp [v1, v0, hcnt]
  have v1_8 : v1 8 = 3 * M := by simp [v1, v0, hcnt]
  have v1_11 : v1 11 = 0 := by simp [v1, v0]
  have q3 : ExecLe (copyVia 2 3 11) (st2 W [] [] (rv []) v1)
      (.norm (st2 W (rcode cs) [] (rv []) v1)) (5 * W.length + 4) := ex_copy23 W (rv []) v1 v1_11
  have hLc : (cs.flatMap (· ++ [sep])).length = L.length := rfl
  have q4 := ex_kp_clLoop W M (3 * x.length) cs 0 [] v1 (sep_not_mem_clauses w) (by simp [M])
    v1_7 v1_8 (by simp [v1_6]) v1_11 (by omega) (by omega)
  set v2 := update (update (update v1 6 (3 * M)) 7 0) 8 0
  have q5 := ex_kp_litLoop W [] [] (5 * x.length) w.length (3 * M) ([] ++ outC M 0 cs) v2
    (by simp [v2, v1_5]) (by simp [v2]) (by simp [v2, v1_11]) (by omega)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm
    (q2.seq_norm (q3.seq_norm (q4.seq_norm q5))))))).cast rfl ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse, length_flatMap_ic, tb]
    rw [hW]
    have := kp_bound _ _ _ _ _ hwx hLw (hMw.trans hwx) hwx
    omega
  · rw [st2_1, ← kerT_eq w]
    rfl

/-- `kerT` is polynomial-time computable. -/
theorem kerT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    kerT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    kp_cmd 1 11 (fun x => kerT (FunBridge.dec2 x)) exec_kp_cmd kerT
    (fun t => (congrArg kerT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ KERNEL**, given the correctness of the instance `kerT`. -/
theorem sat_le_ker_of (h : ∀ w, SATLang w ↔ KerLang (kerT w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang KerLang := by
  obtain ⟨hS⟩ := kerT_computable
  exact ⟨kerT, hS, h⟩

end Pnp.Karp.Kernel
