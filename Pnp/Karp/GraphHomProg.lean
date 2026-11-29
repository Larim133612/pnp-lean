import Pnp.Karp.GraphHom
import Pnp.Karp.HamCompProg

/-!
# GRAPH HOMOMORPHISM: the reduction program

`ghx_redCmd`, on the bit string `x` on stack `0`, prints `ghT w = HomI (trunc w)`
(`w = dec2 x`) on stack `1`: as `hcx_redCmd` of `Pnp/Karp/HamCompProg.lean`, but printing the
constant word `[zero, zero, zero, sep] ++ k3W` (16 symbols) before copying `trunc w`.  Since
`clauses (trunc w) = clauses w`, `ghT w` and `HomI w` have the same rows.
-/

namespace Pnp.Karp.GraphHom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Ham Pnp.Karp.HamComp

/-- The constant prefix: the header row and the rows of `K₃`. -/
def ghx_pre : List SatSym := [zero, zero, zero, sep] ++ k3W

/-- The computed instance. -/
def ghT (w : List SatSym) : List SatSym := HomI (trunc w)

theorem ghx_clauses_HomI (x : List SatSym) :
    clauses (HomI x) = [zero, zero, zero] :: (k3Rows ++ clauses x) := by
  have e : HomI x = [zero, zero, zero] ++ sep :: ([zero, pos, pos] ++ sep ::
      ([pos, zero, pos] ++ sep :: ([pos, pos, zero] ++ sep :: x))) := by
    simp [HomI, k3W, k3Rows]
  rw [e, clauses, Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp)]
  rfl

theorem ghx_ghT_iff (w : List SatSym) : HomLang (HomI w) ↔ HomLang (ghT w) := by
  unfold HomLang ghT
  rw [ghx_clauses_HomI, ghx_clauses_HomI, hcx_clauses_trunc]

def ghx_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (emL ghx_pre)
    (.seq (copyVia 2 4 11) (mapLoop fun s => [s])))))

theorem ghx_out_eq (w : List SatSym) :
    ghx_pre ++ (trunc w).flatMap (fun s => [s]) = ghT w := by
  simp [ghT, HomI, ghx_pre]

theorem ghx_exec_redCmd (x : Str) : ∃ σ', ExecLe ghx_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((ghT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have p4 := ex_emL (W := W) (O := []) (Q := []) ghx_pre [] (fun _ => 0)
  have p5 := ex_copyW (W := W) (O := []) (rv ([] ++ ghx_pre)) (fun _ => 0) rfl
  have p6 := ex_mapLoop W [] (fun _ => 0) (fun s => [s]) (by simp) L ([] ++ ghx_pre)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm
    (p4.seq_norm (p5.seq_norm p6))))).mono ?_, ?_⟩
  · simp only [σ2, update_self, List.length_reverse]
    rw [← show W = L.flatMap ic from rfl, hW]
    have : ghx_pre.length = 16 := by simp [ghx_pre, k3W, k3Rows]
    rw [this]
    nlinarith
  · simp only [st2_1]
    rw [List.nil_append, ghx_out_eq]
    rfl

/-- **`ghT` is polynomial-time computable.** -/
theorem ghx_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    ghT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    ghx_redCmd 1 10 (fun x => ghT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := ghx_exec_redCmd x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    ghT (fun t => (congrArg ghT (FunBridge.dec2_flatMap_ic t)).symm)

theorem col_le_hom_of (h : ∀ w, Color.ColLang w ↔ HomLang (HomI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) Color.ColLang HomLang := by
  obtain ⟨hc⟩ := ghx_computable
  exact ⟨ghT, hc, fun x => (h x).trans (ghx_ghT_iff x)⟩

end Pnp.Karp.GraphHom
