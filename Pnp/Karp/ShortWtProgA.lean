import Pnp.Karp.ShortWt
import Pnp.Karp.PartProg

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH reduction program, stage 1: the bound row

`swp_redA`, on the bit string `x` (`w = dec2 x`, `as = clauses w`), copies the rows `as` to the
output while adding them up (`pp_loop` of M42), then moves the printed copy back to the input
stack, prints `half as` (the sum without its lowest bit) and copies the rows again: the output
is `swp_H w = (half as :: as).flatMap (· ++ [sep])`.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Partition

/-- Stage 1: the bound row followed by the rows. -/
def swp_H (w : List SatSym) : List SatSym := (half (clauses w) :: clauses w).flatMap (· ++ [sep])

/-- Drop the lowest bit of the accumulator. -/
theorem swp_ex_pop5 {R Q T S : Str} {c : Bool} (A : Str) :
    ExecLe (.pop 5 .skip .skip .skip) (sv_st R Q T A S c) (.norm (sv_st R Q T A.tail S c)) 2 := by
  rcases A with _ | ⟨b, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast rfl le_rfl
  · refine ExecLe.pop_same (b := b) (s := s) rfl ?_
    rw [sv_u5]; exact (ExecLe.skip _).cast rfl (by omega)

def swp_redA : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 3) (.seq pp_loop (.seq (move 0 3)
    (.seq (.pop 5 .skip .skip .skip) (.seq (pp_pr 5) (.seq (pp_emL [sep]) pp_loop)))))))

theorem swp_T_le (n : ℕ) : 64 * (n + 2) ^ 2 ≤ tb 8 n := by
  unfold tb
  have hm : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  norm_num at hm
  have e : (n + 2) ^ 8 = (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
  rw [e]
  have h16 : 16 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := by nlinarith
  have h64 : 64 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
theorem swp_exec_redA (x : Str) : ∃ σ', ExecLe swp_redA (init [x]).stk (.norm σ')
    (64 * (x.length + 2) ^ 2) ∧ σ' 0 = ((swp_H (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set as := clauses w
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 (((trunc w).flatMap ic).reverse)
  have hsum : (as.map List.length).sum + as.length = (trunc w).length := sum_length_le _
  have hsep : ∀ r ∈ as, sep ∉ r := sep_not_mem_clauses w
  have m1 := exec_move (a := 4) (b := 3) (by decide) _ σ2 rfl
  have hσ : update (update σ2 4 []) 3 ((σ2 4).reverse ++ σ2 3) =
      sv_st [] (enc as) [] [] [] false := by
    funext j
    simp only [σ2, σ1, sv_st, update_apply, enc, trunc, as, CookLevin.fl]
    split_ifs <;> simp_all
  rw [hσ] at m1
  have m2 := pp_ex_rows (T := []) x.length as [] [] hsep (by simp; omega)
  set E1 := [] ++ as.flatMap (· ++ [sep])
  set S := accRows [] as
  have hE1 : E1.length = (trunc w).length := by simp [E1, trunc, as]
  have m3 := exec_move (a := 0) (b := 3) (by decide) _
    (sv_st (rv E1) [] [] S [] false) rfl
  have e3 : update (update (sv_st (rv E1) [] [] S [] false) 0 []) 3
      ((sv_st (rv E1) [] [] S [] false 0).reverse ++ sv_st (rv E1) [] [] S [] false 3) =
      sv_st [] (enc as) [] S [] false := by
    have : (rv E1).reverse = enc as := by simp [rv, E1, enc]
    funext j
    simp only [sv_st, update_apply, CookLevin.fl]
    split_ifs <;> simp_all
  rw [e3] at m3
  have m4 := swp_ex_pop5 (R := []) (Q := enc as) (T := []) (S := []) (c := false) S
  have m5 := pp_ex_pr (k := 5) (by decide) S.tail (sv_st [] (enc as) [] S.tail [] false) []
    rfl rfl
  have e5 : update (update (sv_st [] (enc as) [] S.tail [] false) 5 []) 0
      (rv ([] ++ toRow S.tail)) = sv_st (rv (toRow S.tail)) (enc as) [] [] [] false := by
    funext j
    simp only [sv_st, update_apply, CookLevin.fl]
    split_ifs <;> simp_all
  rw [e5] at m5
  have m6 := pp_ex_emL (Q := enc as) (T := []) (A := []) (S := []) (c := false) [sep]
    (toRow S.tail)
  have m7 := pp_ex_rows (T := []) x.length as (toRow S.tail ++ [sep]) [] hsep (by simp; omega)
  have hmain := p1.seq_norm (p2.seq_norm ((ExecLe.of m1).seq_norm (m2.seq_norm
    ((ExecLe.of m3).seq_norm (m4.seq_norm (m5.seq_norm (m6.seq_norm m7)))))))
  refine ⟨_, hmain.mono ?_, ?_⟩
  · have hS := pp_accRows_length [] as
    have hSt : S.tail.length ≤ S.length := by simp
    have h4 : (σ2 4).length = 2 * (trunc w).length := by
      simp only [σ2, update_self, List.length_reverse, length_flatMap_ic]
    have hrv : (rv E1).length = 2 * (trunc w).length := by
      simp only [rv, List.length_reverse, length_flatMap_ic, hE1]
    have hsx : (as.map List.length).sum ≤ x.length := by omega
    have hlx : as.length ≤ x.length := by omega
    have hSx : S.length ≤ x.length := by simp only [S, List.length_nil] at hS ⊢; omega
    have hT : pp_Trows x.length as ≤ 9 * x.length + x.length * (8 * x.length + 20) + 3 := by
      rw [pp_Trows_eq]
      have h1 : as.length * (8 * x.length + 20) ≤ x.length * (8 * x.length + 20) :=
        Nat.mul_le_mul_right _ hlx
      omega
    simp only [sv_st_0, List.length_cons, List.length_nil, hrv]
    nlinarith
  · simp only [sv_st_0, rv]
    congr 2
    simp [swp_H, half, S, as, toRow, List.flatMap_cons]

/-- **`swp_H` is polynomial-time computable.** -/
theorem swp_H_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    swp_H) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    swp_redA 0 8 (fun x => swp_H (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := swp_exec_redA x
      exact ⟨σ', h1.mono (swp_T_le _), h2⟩)
    swp_H (fun t => (congrArg swp_H (FunBridge.dec2_flatMap_ic t)).symm)

end Pnp.Karp.ShortWt
