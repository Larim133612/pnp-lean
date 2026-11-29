import Pnp.Karp.MonoSat
import Pnp.Karp.ThreeSATProg
import Pnp.Karp.CliqueGen
import Pnp.CookLevin.FunBridge

/-!
# A polynomial-time program for the MONOTONE SATISFIABILITY instance `MSI`

`mop_cmd` (stacks as in `Pnp/Karp/ThreeSATProg.lean`: `0` input, `1` output, `2` unary `j`,
`3` unary count, `4` temporary):

1. `mop_parse`: decode the input bits to stack `4` (reversed code of `w`), one mark per symbol
   on stack `3` (so stack `3` holds `|w|` marks);
2. `trimC 4`, `move 4 0`: stack `0` holds the code of `trunc w`;
3. `mop_map`: print `mop_g s` for each symbol (`sym2` on literals/`zero`, `sep ↦ sep`): this is
   the block of the rows `mrow c`;
4. `mop_pairs`: for `j = 0, …, |w| - 1` print `pairRows j`.

`sat_le_mono_of` turns it into the official reduction SAT ≤ₚ MONOTONE SATISFIABILITY.
-/

namespace Pnp.Karp.MonoSat

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT
  Pnp.Karp.Clique

/-! ## Parsing with a symbol count -/

/-- Parse one bit pair to stack `4`, one mark on stack `3`. -/
def mop_parseB : Cmd :=
  .pop 0 .brk
    (.pop 0 .brk (.seq (.push 3 true) (.seq (.push 4 false) (.push 4 false)))
      (.seq (.push 3 true) (.seq (.push 4 false) (.push 4 true))))
    (.pop 0 .brk (.seq (.push 3 true) (.seq (.push 4 true) (.push 4 false)))
      (.seq (.push 3 true) (.seq (.push 4 true) (.push 4 true))))

def mop_parse : Cmd := .loop mop_parseB

theorem mop_ic_sym (a b : Bool) : ic (FunBridge.sym a b) = [a, b] := by
  cases a <;> cases b <;> rfl

theorem mop_ex_parse : ∀ (x : Str) (σ : ℕ → Str), σ 0 = x →
    ExecLe mop_parse σ
      (.norm (update (update (update σ 0 []) 4 (((FunBridge.dec2 x).flatMap ic).reverse ++ σ 4))
        3 (List.replicate (FunBridge.dec2 x).length true ++ σ 3)))
      (3 * x.length + 3)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [FunBridge.dec2])
      (by simp)
  | [a], σ, h => by
    cases a <;> exact (ExecLe.loop_brk (ExecLe.pop_cons (s := []) h
      (ExecLe.pop_nil (by simp) (ExecLe.brk _)))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [FunBridge.dec2])
      (by simp)
  | a :: b :: r, σ, h => by
    have hb : ExecLe mop_parseB σ
        (.norm (update (update (update σ 0 r) 3 (true :: σ 3)) 4 (b :: a :: σ 4))) 5 := by
      have e : ∀ c d : Bool, ExecLe (.seq (.push 3 true) (.seq (.push 4 c) (.push 4 d)))
          (update σ 0 r)
          (.norm (update (update (update σ 0 r) 3 (true :: σ 3)) 4 (d :: c :: σ 4))) 3 :=
        fun c d =>
        ((ExecLe.push 3 true _).seq_norm ((ExecLe.push 4 c _).seq_norm
          (ExecLe.push 4 d _))).cast (by simp [update_idem]) le_rfl
      refine ExecLe.pop_cons (b := a) (s := b :: r) h ?_
      have h2 : update σ 0 (b :: r) 0 = b :: r := by simp
      cases a <;> cases b <;> exact (ExecLe.pop_cons h2 (by rw [update_idem]; exact e _ _)).cast
        rfl le_rfl
    have ih := mop_ex_parse r (update (update (update σ 0 r) 3 (true :: σ 3)) 4 (b :: a :: σ 4))
      (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [FunBridge.dec2, mop_ic_sym, List.replicate_succ']

/-! ## The row map -/

/-- The per-symbol substitution: `sym2` on non-separators, `sep ↦ sep`. -/
def mop_g : SatSym → List SatSym
  | sep => [sep]
  | pos => sym2 pos
  | neg => sym2 neg
  | zero => sym2 zero

theorem mop_g_len (s : SatSym) : (mop_g s).length ≤ 2 := by
  cases s <;> simp [mop_g, sym2]

def mop_map : Cmd := .loop (disp 0 fun s => emitL (mop_g s))

theorem mop_ex_map (j d : ℕ) (τ : ℕ → Str) : ∀ (l O : List SatSym),
    ExecLe mop_map (S (l.flatMap ic) O j d τ) (.norm (S [] (O ++ l.flatMap mop_g) j d τ))
      (7 * l.length + 2)
  | [], O => (ex_disp_nil (by simp)).cast (by simp) le_rfl
  | s :: l, O => by
    have ih := mop_ex_map j d τ l (O ++ mop_g s)
    have hb := ex_disp (k := 0) (f := fun s => emitL (mop_g s)) (s := s) (Q' := l.flatMap ic)
      (σ := S ((s :: l).flatMap ic) O j d τ) (by simp)
      (by rw [S_upd0]; exact ex_emitL (mop_g s) _ O j d τ)
    refine (ExecLe.loop_norm hb ih).cast (by simp) ?_
    have := mop_g_len s; simp; omega

theorem mop_row : ∀ c : List SatSym, sep ∉ c → c.flatMap mop_g = mrow c
  | [], _ => rfl
  | s :: c, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.flatMap_cons, mrow] at *
    rw [mop_row c hc]
    cases s <;> simp_all [mop_g, mrow]

theorem mop_rows : ∀ L : List (List SatSym), (∀ c ∈ L, sep ∉ c) →
    (L.flatMap (· ++ [sep])).flatMap mop_g = (L.map mrow).flatMap (· ++ [sep])
  | [], _ => rfl
  | c :: L, h => by
    simp only [List.flatMap_cons, List.map_cons, List.flatMap_append]
    rw [mop_row c (h c (List.mem_cons_self ..)),
      mop_rows L (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    simp [mop_g]

/-! ## The pair rows -/

def mop_pc : Cmd :=
  .seq (emitZ 2) (.seq (emitL [pos, pos, sep]) (.seq (emitZ 2) (.seq (emitL [neg, neg, sep])
    (.push 2 true))))

def mop_pairs : Cmd := .loop (.pop 3 .brk mop_pc mop_pc)

theorem mop_ex_pc (r : Str) (O : List SatSym) (j d : ℕ) (τ : ℕ → Str) :
    ExecLe mop_pc (S r O j d τ)
      (.norm (S r (O ++ (pairRows j).flatMap (· ++ [sep])) (j + 1) d τ)) (18 * j + 23) := by
  have h1 := ex_emitZ2 r O j d τ
  have h2 := ex_emitL [pos, pos, sep] r (O ++ zs (2 * j)) j d τ
  have h3 := ex_emitZ2 r (O ++ zs (2 * j) ++ [pos, pos, sep]) j d τ
  have h4 := ex_emitL [neg, neg, sep] r (O ++ zs (2 * j) ++ [pos, pos, sep] ++ zs (2 * j)) j d τ
  have h5 := ExecLe.push 2 true (S r (O ++ zs (2 * j) ++ [pos, pos, sep] ++ zs (2 * j) ++
    [neg, neg, sep]) j d τ)
  rw [S_2, show true :: List.replicate j true = List.replicate (j + 1) true from rfl,
    S_upd2] at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ (by simp; omega)
  simp [pairRows, List.append_assoc]

theorem mop_ex_pairs (r : Str) (τ : ℕ → Str) : ∀ (d j : ℕ) (O : List SatSym),
    ExecLe mop_pairs (S r O j d τ)
      (.norm (S r (O ++ ((List.range' j d).flatMap pairRows).flatMap (· ++ [sep])) (j + d) 0 τ))
      (d * (18 * (j + d) + 25) + 2)
  | 0, j, O => (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast (by simp)
      (by simp)
  | d + 1, j, O => by
    have hb : ExecLe (.pop 3 .brk mop_pc mop_pc) (S r O j (d + 1) τ)
        (.norm (S r (O ++ (pairRows j).flatMap (· ++ [sep])) (j + 1) d τ)) (18 * j + 24) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate d true)
        (by rw [S_3, List.replicate_succ]) ?_
      rw [S_upd3]
      exact mop_ex_pc r O j d τ
    have ih := mop_ex_pairs r τ d (j + 1) (O ++ (pairRows j).flatMap (· ++ [sep]))
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 2
      · simp [List.range'_succ, List.flatMap_append, List.append_assoc]
      · omega
    · rw [show j + 1 + d = j + (d + 1) by omega]
      nlinarith

/-! ## The whole program -/

def mop_cmd : Cmd := .seq mop_parse (.seq (trimC 4) (.seq (move 4 0) (.seq mop_map mop_pairs)))

theorem mop_msi (w : List SatSym) : MSI w = (trunc w).flatMap mop_g ++
    ((List.range' 0 w.length).flatMap pairRows).flatMap (· ++ [sep]) := by
  rw [MSI, List.flatMap_append, trunc, mop_rows _ (sep_not_mem_clauses w), List.range_eq_range']

theorem mop_exec_cmd (x : Str) : ∃ σ', ExecLe mop_cmd (init [x]).stk (.norm σ') (tb 5 x.length) ∧
    σ' 1 = ((MSI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set I := (init [x]).stk
  set n := w.length
  set Tc := (trunc w).flatMap ic
  have hwx : n ≤ x.length := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ n := length_trunc_le w
  have hT : Tc.length = 2 * (trunc w).length := length_flatMap_ic _
  have h0 : I 0 = x := rfl
  have he : ∀ j, j ≠ 0 → I j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [I, init]
  have p1 := mop_ex_parse x I h0
  set σ1 := update (update (update I 0 []) 4 ((w.flatMap ic).reverse ++ I 4)) 3
    (List.replicate n true ++ I 3)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 (Tc.reverse)
  have p3 := exec_move (a := 4) (b := 0) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 0 ((σ2 4).reverse ++ σ2 0) = S Tc [] 0 n I := by
    funext j
    simp only [σ2, σ1, S, update_apply]
    split_ifs <;> subst_vars <;> simp_all [enc]
  rw [e3] at p3
  have p4 := mop_ex_map 0 n I (trunc w) []
  have p5 := mop_ex_pairs [] I n 0 ([] ++ (trunc w).flatMap mop_g)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm p5)))).mono ?_, ?_⟩
  · simp only [tb, σ2, update_self, List.length_reverse]
    rw [hT]
    set m := x.length
    have e : (m + 2) ^ 5 = m ^ 5 + 10 * m ^ 4 + 40 * m ^ 3 + 80 * m ^ 2 + 80 * m + 32 := by ring
    have hn2 : n * (18 * (0 + n) + 25) ≤ 18 * m ^ 2 + 25 * m := by nlinarith
    have hwn : w.length = n := rfl
    omega
  · rw [S_1, mop_msi]; simp [enc, n]

/-- **SAT ≤ₚ MONOTONE SATISFIABILITY**, given the correctness of the instance `MSI`. -/
theorem sat_le_mono_of (h : ∀ w, SATLang w ↔ MonoLang (MSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang MonoLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mop_cmd 1 5 (fun x => MSI (FunBridge.dec2 x)) mop_exec_cmd MSI
    (fun w => by
      show MSI w = MSI (FunBridge.dec2 (w.flatMap ic))
      rw [FunBridge.dec2_flatMap_ic])
  exact ⟨MSI, hc, fun w => h w⟩

end Pnp.Karp.MonoSat
