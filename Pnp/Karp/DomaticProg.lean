import Pnp.Karp.DomaticProgD
import Pnp.Karp.ColorProg

/-!
# The DOMATIC NUMBER reduction program and SAT ≤ₚ DOMATIC NUMBER

`dmp_redCmd`, on the bit string `x` on stack `0`, prints `dmT u` (`u = dec2 x`, `R = clauses u`)
on stack `1`, in the layout `st2` of `Pnp/Karp/CliqueGen.lean`, in the order of `dmp_out R`
(`dmp_dmT`, `Pnp/Karp/DomaticProgA.lean`):

1. `parseLoop`, `trimC 4`, `move 4 2`: stack `2` holds the code `W` of `trunc u`;
2. `dmp_mxC`: register `5` holds `m = dmM R` (`Pnp/Karp/DomaticProgC.lean`);
3. the header `zero zero zero sep`, the clique rows `dmp_clqC`;
4. `dmp_pairsC`: the pair rows of the vertices `i < m` (`Pnp/Karp/DomaticProgD.lean`);
5. `dmp_tailC`: the pair rows of the triangle vertices.

It runs in `O(|x|³)` steps (`tb 16`), so `dmT` is polynomial-time computable
(`dmT_computable`, via `FunBridge.computable_of_cmd_code`); `sat_le_dm_of` composes it with the
3-COLORING reduction `Color.G` (`dmp_G_computable`, from `Pnp/Karp/ColorProg.lean`).
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The reduction program. -/
def dmp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq dmp_mxC (.seq (emL [zero, zero, zero, sep])
    (.seq dmp_clqC (.seq dmp_pairsC dmp_tailC))))))

theorem dmp_exec_redCmd (x : Str) : ∃ σ', ExecLe dmp_redCmd (init [x]).stk (.norm σ')
    (1000 * (x.length + 3) ^ 3) ∧ σ' 1 = ((dmT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set R := clauses w
  set L := trunc w
  set W := L.flatMap ic
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hL : L = R.flatMap (· ++ [sep]) := rfl
  have hR : ∀ r ∈ R, sep ∉ r := sep_not_mem_clauses w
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
  set m := dmM R
  have hm : m ≤ L.length := dmp_dmM_le R
  set B := x.length + 3
  have hB : m + 3 ≤ B := by omega
  have q1 := dmp_ex_mxC R hR []
  rw [← hL] at q1
  set v := update (fun _ : ℕ => (0 : ℕ)) 5 m
  have q2 := ex_emL (W := W) (O := []) (Q := []) [zero, zero, zero, sep] [] v
  have q3 := dmp_ex_clqC W [] [] ([] ++ [zero, zero, zero, sep]) v B (by simp [v, hB])
    (by simp [v]) (by simp [v]) (by simp [v]) (by simp [v])
  have e5 : v 5 = m := by simp [v]
  rw [e5] at q3
  set E1 := [] ++ [zero, zero, zero, sep] ++ dmp_clq (m + 3)
  have q4 := dmp_ex_pairsC R hR [] E1 v B e5 (by rw [e5]; exact hB) (by simp [v]) (by simp [v])
    (by simp [v]) (by simp [v]) (by simp [v]) (by simp [v]) (by simp [v]) (by simp [v])
    (by simp [v]) (by simp [v])
  set E2 := E1 ++ dmp_pairs m R
  have q5 := dmp_ex_tailC (dmp_code R 0) [] [] E2 v B (by rw [e5]; exact hB) (by simp [v])
    (by simp [v]) (by simp [v])
  rw [e5] at q5
  have hc : dmp_code R 0 = W := rfl
  rw [hc] at q4 q5
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm (q2.seq_norm
    (q3.seq_norm (q4.seq_norm q5))))))).cast rfl ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse]
    simp only [List.length_cons, List.length_nil]
    have hLx : L.length ≤ x.length := by omega
    have h1 : L.length * L.length ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have h2 : B * B * B = B ^ 3 := by ring
    have h3 : 9 ≤ B * B := by nlinarith
    have h4 : 3 * B ≤ B * B := by nlinarith
    have hxB : x.length + 3 = B := rfl
    have h5 : 3 * (B * B) ≤ B * B * B := by nlinarith
    have h6 : 9 * B ≤ B * B * B := by nlinarith
    have h7 : 27 ≤ B * B * B := by nlinarith
    rw [← h2]
    nlinarith
  · simp only [st2_1, rv]
    rw [dmp_dmT]
    simp [dmp_out, E2, E1, List.append_assoc, R, m]

theorem dmp_T_le (n : ℕ) : 1000 * (n + 3) ^ 3 ≤ tb 16 n := by
  unfold tb
  have h1 : (n + 3) ^ 3 ≤ 8 * (n + 2) ^ 3 := by
    have : n + 3 ≤ 2 * (n + 2) := by omega
    calc (n + 3) ^ 3 ≤ (2 * (n + 2)) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * (n + 2) ^ 3 := by ring
  have h2 : 2 ^ 13 ≤ (n + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have e : (n + 2) ^ 16 = (n + 2) ^ 13 * (n + 2) ^ 3 := by ring
  rw [e]
  have h3 : 8000 ≤ (n + 2) ^ 13 := le_trans (by norm_num) h2
  calc 1000 * (n + 3) ^ 3 ≤ 1000 * (8 * (n + 2) ^ 3) := Nat.mul_le_mul_left _ h1
    _ = 8000 * (n + 2) ^ 3 := by ring
    _ ≤ (n + 2) ^ 13 * (n + 2) ^ 3 := Nat.mul_le_mul_right _ h3

/-- **`dmT` is polynomial-time computable.** -/
theorem dmT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    dmT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    dmp_redCmd 1 16 (fun x => dmT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := dmp_exec_redCmd x
      exact ⟨σ', h1.mono (dmp_T_le _), h2⟩)
    dmT (fun t => (congrArg dmT (FunBridge.dec2_flatMap_ic t)).symm)

/-- The 3-COLORING graph `Color.G` is polynomial-time computable. -/
theorem dmp_G_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    Color.G) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    Color.redCmd 1 11 (fun x => Color.G (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := Color.exec_redCmd x
      exact ⟨σ', h1.mono (Color.Tred_le _), h2⟩)
    Color.G (fun t => (congrArg Color.G (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ DOMATIC NUMBER** (official polynomial-time many-one reducibility), given the
correctness of the reduction instance `DMI`. -/
theorem sat_le_dm_of (h : ∀ w, SATLang w ↔ DomLang (DMI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang DomLang := by
  obtain ⟨hG⟩ := dmp_G_computable
  obtain ⟨hD⟩ := dmT_computable
  exact ⟨dmT ∘ Color.G, Pnp.TM2Comp.comp hG hD, h⟩

end Pnp.Karp.Domatic
