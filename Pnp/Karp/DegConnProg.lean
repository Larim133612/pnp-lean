import Pnp.Karp.DegConn
import Pnp.Karp.BinPackUProg
import Pnp.Karp.CliqueRed

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH: the reduction program

The program computes `dcp_T w = [zero, zero, sep] ++ zero ^ (max n 3) ++ [sep] ++ trunc w`
(`n = |clauses w|`), which equals `DCI (trunc w)` (`dcp_T_eq`); since `UHamLang` only depends on
`clauses w = clauses (trunc w)`, this is a reduction as soon as `DCI` is one.

`dcp_redCmd`, on the bit string `x` on stack `0`, prints `dcp_T (dec2 x)` on stack `0`:

1. `parseLoop`, `trimC 4`, `move 4 3`: stack `3` holds the code of `trunc w`;
2. print `zero zero sep`;
3. `copyVia 3 2 11`: a copy of the code on stack `2`; stack `6` := `false ^ 3`;
4. `dcp_cnt`: read stack `2`, printing `zero` and popping stack `6` at each `sep`
   (`n` zeros, stack `6` := `false ^ (3 - n)`);
5. `dcp_dr`: print one `zero` per bit of stack `6` (in all `max n 3` zeros);
6. print `sep`, then `bpup_loop` copies `trunc w` from stack `3`.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Partition Pnp.Karp.BinPackU Pnp.Karp.Ham Pnp.Karp.HamComp

/-- The output of the reduction program. -/
def dcp_T (w : List SatSym) : List SatSym :=
  [zero, zero, sep] ++ List.replicate (max (clauses w).length 3) zero ++ [sep] ++ trunc w

theorem dcp_clauses_trunc (w : List SatSym) : clauses (trunc w) = clauses w :=
  clauses_flatMap _ (sep_not_mem_clauses w)

theorem dcp_T_eq (w : List SatSym) : dcp_T w = DCI (trunc w) := by
  simp [dcp_T, DCI, dcp_clauses_trunc]

theorem dcp_uham_trunc (w : List SatSym) : UHamLang (trunc w) ↔ UHamLang w := by
  have e : adjU (trunc w) = adjU w := by
    funext u v; simp only [adjU, Ham.ent, dcp_clauses_trunc]
  simp only [UHamLang, e, dcp_clauses_trunc]

/-! ## Counting the rows -/

def dcp_A : Cmd := .seq (pp_emL [zero]) (.pop 6 .skip .skip .skip)
def dcp_B : Cmd := .pop 2 .brk (.pop 2 .brk dcp_A .skip) (.pop 2 .brk .skip .skip)
def dcp_cnt : Cmd := .loop dcp_B
def dcp_D : Cmd := .pop 6 .brk (pp_emL [zero]) (pp_emL [zero])
def dcp_dr : Cmd := .loop dcp_D

theorem dcp_ex_A (σ : ℕ → Str) (E : List SatSym) (k : ℕ) (h0 : σ 0 = rv E)
    (h6 : σ 6 = List.replicate k false) :
    ExecLe dcp_A σ (.norm (update (update σ 0 (rv (E ++ [zero]))) 6
      (List.replicate (k - 1) false))) 5 := by
  have h1 := pp_ex_emL' [zero] E σ h0
  cases k with
  | zero =>
    have h2 : ExecLe (.pop 6 .skip .skip .skip) (update σ 0 (rv (E ++ [zero])))
        (.norm (update σ 0 (rv (E ++ [zero])))) 2 :=
      ExecLe.pop_nil (by simp [h6]) (ExecLe.skip _)
    refine (h1.seq_norm h2).cast ?_ (by simp)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all
  | succ k =>
    have h2 : ExecLe (.pop 6 .skip .skip .skip) (update σ 0 (rv (E ++ [zero])))
        (.norm (update (update σ 0 (rv (E ++ [zero]))) 6 (List.replicate k false))) 2 :=
      ExecLe.pop_same (by rw [update_of_ne (by decide), h6, List.replicate_succ]) (ExecLe.skip _)
    exact (h1.seq_norm h2).cast (by simp) (by simp)

theorem dcp_ex_B (s : SatSym) (rest : Str) (σ : ℕ → Str) (E : List SatSym) (k : ℕ)
    (h2 : σ 2 = ic s ++ rest) (h0 : σ 0 = rv E) (h6 : σ 6 = List.replicate k false) :
    ExecLe dcp_B σ (.norm (update (update (update σ 2 rest) 0
      (rv (E ++ List.replicate (bpup_c s) zero))) 6
      (List.replicate (k - bpup_c s) false))) 7 := by
  cases s
  all_goals
    simp only [ic, List.cons_append, List.nil_append] at h2
    refine ExecLe.pop_cons h2 ?_
    refine ExecLe.pop_cons (by rw [update_self]) ?_
    rw [update_idem]
    simp only [Bool.false_eq_true, ↓reduceIte]
  case sep =>
    refine (dcp_ex_A _ E k (by simp [h0]) (by simp [h6])).cast ?_ (by omega)
    simp [bpup_c]
  all_goals
    refine (ExecLe.skip _).cast ?_ (by omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [bpup_c]

theorem dcp_ex_cnt : ∀ (L : List SatSym) (σ : ℕ → Str) (E : List SatSym) (k : ℕ),
    σ 2 = L.flatMap ic → σ 0 = rv E → σ 6 = List.replicate k false →
    ExecLe dcp_cnt σ (.norm (update (update (update σ 2 []) 0
      (rv (E ++ List.replicate (L.count sep) zero))) 6
      (List.replicate (k - L.count sep) false))) (7 * L.length + 2)
  | [], σ, E, k, h2, h0, h6 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h2) (ExecLe.brk _))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all
  | s :: L, σ, E, k, h2, h0, h6 => by
    have hb := dcp_ex_B s (L.flatMap ic) σ E k (by simpa using h2) h0 h6
    have ih := dcp_ex_cnt L (update (update (update σ 2 (L.flatMap ic)) 0
      (rv (E ++ List.replicate (bpup_c s) zero))) 6 (List.replicate (k - bpup_c s) false))
      (E ++ List.replicate (bpup_c s) zero) (k - bpup_c s) (by simp) (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    have e : bpup_c s + L.count sep = (s :: L).count sep := by
      rw [List.count_cons]; cases s <;> simp [bpup_c]; omega
    rw [List.append_assoc, ← List.replicate_add, e, Nat.sub_sub, e]
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all

theorem dcp_ex_dr : ∀ (k : ℕ) (σ : ℕ → Str) (E : List SatSym),
    σ 6 = List.replicate k false → σ 0 = rv E →
    ExecLe dcp_dr σ (.norm (update (update σ 6 []) 0 (rv (E ++ List.replicate k zero))))
      (4 * k + 2)
  | 0, σ, E, h6, h0 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h6) (ExecLe.brk _))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all
  | k + 1, σ, E, h6, h0 => by
    have hb : ExecLe dcp_D σ (.norm (update (update σ 6 (List.replicate k false)) 0
        (rv (E ++ [zero])))) 4 :=
      ExecLe.pop_same (by rw [h6, List.replicate_succ])
        (pp_ex_emL' [zero] E _ (by simp [h0]))
    have ih := dcp_ex_dr k (update (update σ 6 (List.replicate k false)) 0 (rv (E ++ [zero])))
      (E ++ [zero]) (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all

/-! ## The program -/

def dcp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 3) (.seq (pp_emL [zero, zero, sep])
    (.seq (copyVia 3 2 11) (.seq (pushList 6 [false, false, false]) (.seq dcp_cnt
    (.seq dcp_dr (.seq (pp_emL [sep]) bpup_loop))))))))

theorem dcp_exec_redCmd (x : Str) : ∃ σ', ExecLe dcp_redCmd (init [x]).stk (.norm σ')
    (100 * (x.length + 2) ^ 2) ∧ σ' 0 = ((dcp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have p4 := pp_ex_emL' [zero, zero, sep] [] σ3 (by simp [σ3, σ2, σ1, rv])
  set σ4 := update σ3 0 (rv ([] ++ [zero, zero, sep]))
  have p5 := exec_copyVia (a := 3) (b := 2) (t := 11) (by decide) (by decide) (by decide) σ4
    (by simp [σ4, σ3, σ2, σ1, he 11 (by decide)])
  set σ5 := update σ4 2 (σ4 3 ++ σ4 2)
  have h43' : σ4 3 = L.flatMap ic := by simp [σ4, σ3, σ2, σ1, he 3 (by decide)]
  have h43 : (σ4 3).length = 2 * L.length := by rw [h43', length_flatMap_ic]
  have p6 := exec_pushList 6 [false, false, false] σ5
  set σ6 := update σ5 6 ([false, false, false] ++ σ5 6)
  have p7 := dcp_ex_cnt L σ6 [zero, zero, sep] 3
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, he 2 (by decide), he 3 (by decide)])
    (by simp [σ6, σ5, σ4])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, he 6 (by decide), List.replicate_succ])
  set E1 := [zero, zero, sep] ++ List.replicate (L.count sep) zero
  set σ7 := update (update (update σ6 2 []) 0 (rv E1)) 6
    (List.replicate (3 - L.count sep) false)
  have p8 := dcp_ex_dr (3 - L.count sep) σ7 E1 (by simp [σ7]) (by simp [σ7])
  set E2 := E1 ++ List.replicate (3 - L.count sep) zero
  set σ8 := update (update σ7 6 []) 0 (rv E2)
  have p9 := pp_ex_emL' [sep] E2 σ8 (by simp [σ8])
  set σ9 := update σ8 0 (rv (E2 ++ [sep]))
  have p10 := bpup_ex_loop L σ9 (E2 ++ [sep]) 0
    (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, he 3 (by decide)]) (by simp [σ9])
    (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, he 5 (by decide)])
  have hall := p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm
    ((ExecLe.of p5).seq_norm ((ExecLe.of p6).seq_norm (p7.seq_norm (p8.seq_norm
    (p9.seq_norm p10))))))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [hW, h43, List.length_nil, List.length_cons]
    have : 3 - L.count sep ≤ 3 := Nat.sub_le _ _
    nlinarith
  · rw [update_of_ne (by decide : (0 : ℕ) ≠ 5), update_self]
    have hcs : L.count sep = (clauses w).length :=
      bpup_count_sep _ (sep_not_mem_clauses w)
    have hm : List.replicate (L.count sep) zero ++ List.replicate (3 - L.count sep) zero =
        List.replicate (max (clauses w).length 3) zero := by
      rw [← List.replicate_add, hcs]; congr 1; omega
    simp only [E2, E1, rv, dcp_T, List.append_assoc] at hm ⊢
    rw [← List.append_assoc (List.replicate _ zero), hm]

theorem dcp_T_le (n : ℕ) : 100 * (n + 2) ^ 2 ≤ tb 10 n := by
  unfold tb
  have hm : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 10 = (n + 2) ^ 8 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 100 ≤ (n + 2) ^ 8 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`dcp_T` is polynomial-time computable.** -/
theorem dcp_T_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    dcp_T) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    dcp_redCmd 0 10 (fun x => dcp_T (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := dcp_exec_redCmd x
      exact ⟨σ', h1.mono (dcp_T_le _), h2⟩)
    dcp_T (fun t => (congrArg dcp_T (FunBridge.dec2_flatMap_ic t)).symm)

/-- **HAMILTONIAN CYCLE ≤ₚ DEGREE-BOUNDED CONNECTED SUBGRAPH**, given the correctness of
`DCI`. -/
theorem uham_le_dc_of (h : ∀ x, UHamLang x ↔ DCLang (DCI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang DCLang := by
  obtain ⟨hc⟩ := dcp_T_computable
  exact ⟨dcp_T, hc, fun x => by rw [dcp_T_eq, ← h, dcp_uham_trunc]⟩

end Pnp.Karp.DegConn
