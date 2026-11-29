import Pnp.Karp.HamCompRed
import Pnp.Karp.DegTreeProg

/-!
# HAMILTONIAN COMPLETION: the reduction program

`hcx_redCmd`, on the bit string `x` on stack `0`, prints `hcT w = sep :: trunc w` (`w = dec2 x`)
on stack `1`: after `parseLoop; trimC 4; move 4 2` (stack `2` holds the code of `trunc w`), it
prints `sep`, restores stack `4` and copies `trunc w` symbol by symbol (`mapLoop`), as
`dcp_redCmd` of `Pnp/Karp/DegTreeProg.lean`.  Since `clauses (trunc w) = clauses w`,
`hcT w` and `HCI w` have the same rows.
-/

namespace Pnp.Karp.HamComp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Ham

/-- The computed instance: `sep` followed by the finished rows of `w`. -/
def hcT (w : List SatSym) : List SatSym := sep :: trunc w

theorem hcx_clauses_trunc (w : List SatSym) : clauses (trunc w) = clauses w :=
  clauses_flatMap _ (sep_not_mem_clauses w)

theorem hcx_hcT_iff (w : List SatSym) : HCLang (HCI w) ↔ HCLang (hcT w) := by
  unfold HCLang HCI hcT
  rw [hcx_clauses_sep, hcx_clauses_sep, hcx_clauses_trunc]

def hcx_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (emL [sep])
    (.seq (copyVia 2 4 11) (mapLoop fun s => [s])))))

theorem hcx_out_eq (w : List SatSym) :
    [sep] ++ (trunc w).flatMap (fun s => [s]) = hcT w := by
  simp [hcT]

theorem hcx_exec_redCmd (x : Str) : ∃ σ', ExecLe hcx_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((hcT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have p4 := ex_emL (W := W) (O := []) (Q := []) [sep] [] (fun _ => 0)
  have p5 := ex_copyW (W := W) (O := []) (rv ([] ++ [sep])) (fun _ => 0) rfl
  have p6 := ex_mapLoop W [] (fun _ => 0) (fun s => [s]) (by simp) L ([] ++ [sep])
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm
    (p4.seq_norm (p5.seq_norm p6))))).mono ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse, List.length_cons, List.length_nil]
    rw [← show W = L.flatMap ic from rfl, hW]
    nlinarith
  · simp only [st2_1]
    rw [List.nil_append, hcx_out_eq]
    rfl

/-- **`hcT` is polynomial-time computable.** -/
theorem hcx_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    hcT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    hcx_redCmd 1 10 (fun x => hcT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := hcx_exec_redCmd x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    hcT (fun t => (congrArg hcT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **HAMILTONIAN CYCLE ≤ₚ HAMILTONIAN COMPLETION**. -/
theorem uham_le_hc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang HCLang := by
  obtain ⟨hc⟩ := hcx_computable
  exact ⟨hcT, hc, fun x => (uham_iff_hc x).trans (hcx_hcT_iff x)⟩

end Pnp.Karp.HamComp
