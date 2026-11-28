import Pnp.Karp.DegTree
import Pnp.Karp.HPath
import Pnp.Karp.CommonSubProg

/-!
# DEGREE-CONSTRAINED SPANNING TREE: the reduction program

`dcp_redCmd`, on the bit string `x` on stack `0`, prints `dcT w` (`w = dec2 x`) on stack `1`:
after `parseLoop; trimC 4; move 4 2` (stack `2` holds the code of `trunc w`), it prints
`zero zero sep`, restores stack `4` and copies `trunc w` symbol by symbol (`mapLoop`).
-/

namespace Pnp.Karp.DegTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub

def dcp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (emL [zero, zero, sep])
    (.seq (copyVia 2 4 11) (mapLoop fun s => [s])))))

theorem dcp_out_eq (w : List SatSym) :
    [zero, zero, sep] ++ (trunc w).flatMap (fun s => [s]) = dcT w := by
  simp [dcT, trunc]

theorem dcp_exec_redCmd (x : Str) : ∃ σ', ExecLe dcp_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((dcT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have p4 := ex_emL (W := W) (O := []) (Q := []) [zero, zero, sep] [] (fun _ => 0)
  have p5 := ex_copyW (W := W) (O := []) (rv ([] ++ [zero, zero, sep])) (fun _ => 0) rfl
  have p6 := ex_mapLoop W [] (fun _ => 0) (fun s => [s]) (by simp) L ([] ++ [zero, zero, sep])
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm
    (p4.seq_norm (p5.seq_norm p6))))).mono ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse, List.length_cons, List.length_nil]
    rw [← show W = L.flatMap ic from rfl, hW]
    nlinarith
  · simp only [st2_1]
    rw [List.nil_append, dcp_out_eq]
    rfl

/-- **`dcT` is polynomial-time computable.** -/
theorem dcT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    dcT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    dcp_redCmd 1 10 (fun x => dcT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := dcp_exec_redCmd x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    dcT (fun t => (congrArg dcT (FunBridge.dec2_flatMap_ic t)).symm)

open Pnp.Karp.Ham in
/-- **HAMILTONIAN PATH ≤ₚ DEGREE-CONSTRAINED SPANNING TREE**, given the correctness of `dcT`. -/
theorem uhpath_le_dc_of (h : ∀ x, UHPathLang x ↔ DCLang (dcT x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHPathLang DCLang := by
  obtain ⟨hc⟩ := dcT_computable
  exact ⟨dcT, hc, h⟩

end Pnp.Karp.DegTree
