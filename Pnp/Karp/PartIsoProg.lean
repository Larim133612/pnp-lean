import Pnp.Karp.PartIsoRed
import Pnp.Karp.HamCompProg

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS: the reduction program

`pix_redCmd`, on the bit string `x` on stack `0`, prints `PII (trunc w)` (`w = dec2 x`) on
stack `1`: after `parseLoop; trimC 4; move 4 2` (stack `2` holds the code of `trunc w`), it
prints the constant word `[zero, zero, zero, sep] ++ k3W` and copies `trunc w` symbol by symbol
(`mapLoop`), as `hcx_redCmd` of `Pnp/Karp/HamCompProg.lean`.  Since
`clauses (trunc w) = clauses w`, `PII (trunc w)` and `PII w` have the same rows.
-/

namespace Pnp.Karp.PartIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Ham Pnp.Karp.PartTri

/-- The constant prefix of the instance. -/
def pix_pre : List SatSym := [zero, zero, zero, sep] ++ k3W

/-- The computed instance. -/
def pix_T (w : List SatSym) : List SatSym := PII (trunc w)

theorem pix_clauses_trunc (w : List SatSym) : clauses (trunc w) = clauses w :=
  clauses_flatMap _ (sep_not_mem_clauses w)

theorem pix_T_iff (w : List SatSym) : PILang (PII w) ↔ PILang (pix_T w) := by
  unfold PILang pix_T
  rw [pix_clauses, pix_clauses, pix_clauses_trunc]

def pix_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (emL pix_pre)
    (.seq (copyVia 2 4 11) (mapLoop fun s => [s])))))

theorem pix_out_eq (w : List SatSym) :
    pix_pre ++ (trunc w).flatMap (fun s => [s]) = pix_T w := by
  simp [pix_T, PII, pix_pre]

theorem pix_exec_redCmd (x : Str) : ∃ σ', ExecLe pix_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((pix_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have p4 := ex_emL (W := W) (O := []) (Q := []) pix_pre [] (fun _ => 0)
  have p5 := ex_copyW (W := W) (O := []) (rv ([] ++ pix_pre)) (fun _ => 0) rfl
  have p6 := ex_mapLoop W [] (fun _ => 0) (fun s => [s]) (by simp) L ([] ++ pix_pre)
  have hpl : pix_pre.length = 16 := rfl
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm
    (p4.seq_norm (p5.seq_norm p6))))).mono ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse, hpl]
    rw [← show W = L.flatMap ic from rfl, hW]
    nlinarith
  · simp only [st2_1]
    rw [List.nil_append, pix_out_eq]
    rfl

/-- **`pix_T` is polynomial-time computable.** -/
theorem pix_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    pix_T) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    pix_redCmd 1 10 (fun x => pix_T (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := pix_exec_redCmd x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    pix_T (fun t => (congrArg pix_T (FunBridge.dec2_flatMap_ic t)).symm)

/-- The reduction program, given the correctness of the instance map `PII`. -/
theorem pt_le_pi_of (h : ∀ w, PTLang w ↔ PILang (PII w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PTLang PILang := by
  obtain ⟨hc⟩ := pix_computable
  exact ⟨pix_T, hc, fun x => (h x).trans (pix_T_iff x)⟩

end Pnp.Karp.PartIso
