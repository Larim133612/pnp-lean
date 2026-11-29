import Pnp.Karp.BetweenProgD

/-!
# BETWEENNESS: the reduction program and SAT ≤ₚ BETWEENNESS

`btp_redCmd`, on the bit string `x` on stack `0`, prints `btT w` (`w = dec2 x`) on stack `1`:
the parsing prefix of `Pnp/Karp/SubIsoProg.lean` (`parseLoop`, `trimC 4`, `move 4 2`,
`copyVia 2 4 11`: stacks `2` and `4` hold the code of `trunc w`) followed by the main phase
`btp_main` (`Pnp/Karp/BetweenProgD.lean`).  The run takes `O(|x|²)` steps (`≤ tb 12 |x|`), so
`btT` is polynomial-time computable (`btp_btT_computable`); `sat_le_bt_of` composes it with the
NAE-3SAT program `naeI` (`Pnp/Karp/NAEProg.lean`) by `Pnp.TM2Comp.comp`.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso

def btp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) btp_main)))

theorem btp_TM_le (L : ℕ) : btp_TM L ≤ 400 * ((L + 2) * (L + 2)) := by
  unfold btp_TM; nlinarith

theorem btp_T_le (n L : ℕ) (hL : L ≤ n) : 30 * n + 15 + btp_TM L ≤ tb 12 n := by
  have h1 := btp_TM_le L
  have h2 : (L + 2) * (L + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
  unfold tb
  generalize hM : n + 2 = M at h2 ⊢
  have hM2 : 2 ≤ M := by omega
  have hm : 2 ^ 10 ≤ M ^ 10 := Nat.pow_le_pow_left hM2 10
  have e : M ^ 12 = M ^ 10 * (M * M) := by ring
  have : 1024 * (M * M) ≤ M ^ 10 * (M * M) := Nat.mul_le_mul_right _ (by simpa using hm)
  have h3 : 30 * n + 15 ≤ 30 * (M * M) := by nlinarith
  omega

theorem btp_v_zero : btp_v 0 0 0 0 0 0 0 0 0 = fun _ => 0 := by
  funext i; simp only [btp_v]; split_ifs <;> rfl

theorem btp_exec_redCmd (x : Str) : ∃ σ', ExecLe btp_redCmd (init [x]).stk (.norm σ')
    (tb 12 x.length) ∧ σ' 1 = ((btT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have m := btp_ex_main (clauses w) (fun c hc => sep_not_mem_clauses w c hc) L rfl
  rw [btp_v_zero] at m
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm m)))).mono ?_, ?_⟩
  · have := btp_T_le x.length L.length (hLw.trans hwx)
    omega
  · rw [st2_1, btp_btT]; rfl

theorem btp_btT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    btT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    btp_redCmd 1 12 (fun x => btT (FunBridge.dec2 x)) btp_exec_redCmd
    btT (fun t => (congrArg btT (FunBridge.dec2_flatMap_ic t)).symm)

theorem btp_naeI_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    NAE.naeI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    NAE.nap_cmd 1 5 (fun x => NAE.naeI (FunBridge.dec2 x)) NAE.nap_exec_cmd NAE.naeI
    (fun w => (congrArg NAE.naeI (FunBridge.dec2_flatMap_ic w)).symm)

/-- **SAT ≤ₚ BETWEENNESS** (official polynomial-time many-one reducibility), given the
correctness of the reduction instance `BTI = btT ∘ naeI`. -/
theorem sat_le_bt_of (h : ∀ w, SATLang w ↔ BTLang (BTI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang BTLang := by
  obtain ⟨hN⟩ := btp_naeI_computable
  obtain ⟨hB⟩ := btp_btT_computable
  exact ⟨btT ∘ NAE.naeI, Pnp.TM2Comp.comp hN hB, fun w => h w⟩

end Pnp.Karp.Between
