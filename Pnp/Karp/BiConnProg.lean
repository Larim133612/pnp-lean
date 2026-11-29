import Pnp.Karp.BiConn
import Pnp.Karp.DegConnProg

/-!
# MINIMUM 2-CONNECTED SUBGRAPH: the reduction program

The program computes `bcp_T w = zero ^ n ++ [sep] ++ trunc w` (`n = |clauses w|`), which equals
`BCI (trunc w)` (`bcp_T_eq`).  It reuses the row counter `DegConn.dcp_cnt` (with an empty
stack `6`):

1. `parseLoop`, `trimC 4`, `move 4 3`: stack `3` holds the code of `trunc w`;
2. `copyVia 3 2 11`: a copy of the code on stack `2`;
3. `dcp_cnt`: print one `zero` per `sep` of `trunc w`;
4. print `sep`, then `bpup_loop` copies `trunc w` from stack `3`.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Partition Pnp.Karp.BinPackU Pnp.Karp.Ham Pnp.Karp.HamComp Pnp.Karp.DegConn

/-- The output of the reduction program. -/
def bcp_T (w : List SatSym) : List SatSym :=
  List.replicate (clauses w).length zero ++ [sep] ++ trunc w

theorem bcp_T_eq (w : List SatSym) : bcp_T w = BCI (trunc w) := by
  simp [bcp_T, BCI, dcp_clauses_trunc]

def bcp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 3)
    (.seq (copyVia 3 2 11) (.seq dcp_cnt (.seq (pp_emL [sep]) bpup_loop)))))

theorem bcp_exec_redCmd (x : Str) : ∃ σ', ExecLe bcp_redCmd (init [x]).stk (.norm σ')
    (100 * (x.length + 2) ^ 2) ∧ σ' 0 = ((bcp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hc : L.count sep ≤ L.length := List.count_le_length
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have hW : (σ2 4).length = 2 * L.length := by
    simp only [σ2, update_self, List.length_reverse, length_flatMap_ic]
  have p3 := exec_move (a := 4) (b := 3) (by decide) _ σ2 rfl
  set σ3 := update (update σ2 4 []) 3 ((σ2 4).reverse ++ σ2 3)
  have p5 := exec_copyVia (a := 3) (b := 2) (t := 11) (by decide) (by decide) (by decide) σ3
    (by simp [σ3, σ2, σ1, he 11 (by decide)])
  set σ5 := update σ3 2 (σ3 3 ++ σ3 2)
  have h43' : σ3 3 = L.flatMap ic := by simp [σ3, σ2, σ1, he 3 (by decide)]
  have h43 : (σ3 3).length = 2 * L.length := by rw [h43', length_flatMap_ic]
  have p7 := dcp_ex_cnt L σ5 [] 0
    (by simp [σ5, σ3, σ2, σ1, he 2 (by decide), he 3 (by decide)])
    (by simp [σ5, σ3, σ2, σ1, rv])
    (by simp [σ5, σ3, σ2, σ1, he 6 (by decide)])
  set E2 := ([] : List SatSym) ++ List.replicate (L.count sep) zero
  set σ7 := update (update (update σ5 2 []) 0 (rv E2)) 6
    (List.replicate (0 - L.count sep) false)
  have p9 := pp_ex_emL' [sep] E2 σ7 (by simp [σ7])
  set σ9 := update σ7 0 (rv (E2 ++ [sep]))
  have p10 := bpup_ex_loop L σ9 (E2 ++ [sep]) 0
    (by simp [σ9, σ7, σ5, σ3, σ2, σ1, he 3 (by decide)]) (by simp [σ9])
    (by simp [σ9, σ7, σ5, σ3, σ2, σ1, he 5 (by decide)])
  have hall := p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm
    ((ExecLe.of p5).seq_norm (p7.seq_norm (p9.seq_norm p10)))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [hW, h43, List.length_nil, List.length_cons]
    nlinarith
  · rw [update_of_ne (by decide : (0 : ℕ) ≠ 5), update_self]
    have hcs : L.count sep = (clauses w).length :=
      bpup_count_sep _ (sep_not_mem_clauses w)
    simp only [E2, rv, bcp_T, List.nil_append, List.append_assoc, hcs]; rfl

theorem bcp_T_le (n : ℕ) : 100 * (n + 2) ^ 2 ≤ tb 10 n := dcp_T_le n

/-- **`bcp_T` is polynomial-time computable.** -/
theorem bcp_T_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    bcp_T) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    bcp_redCmd 0 10 (fun x => bcp_T (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := bcp_exec_redCmd x
      exact ⟨σ', h1.mono (bcp_T_le _), h2⟩)
    bcp_T (fun t => (congrArg bcp_T (FunBridge.dec2_flatMap_ic t)).symm)

/-- **HAMILTONIAN CYCLE ≤ₚ MINIMUM 2-CONNECTED SUBGRAPH**, given the correctness of `BCI`. -/
theorem uham_le_bc_of (h : ∀ x, UHamLang x ↔ BCLang (BCI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang BCLang := by
  obtain ⟨hc⟩ := bcp_T_computable
  exact ⟨bcp_T, hc, fun x => by rw [bcp_T_eq, ← h, dcp_uham_trunc]⟩

end Pnp.Karp.BiConn
