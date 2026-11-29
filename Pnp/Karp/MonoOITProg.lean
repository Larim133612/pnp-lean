import Pnp.Karp.MonoOITProgA
import Pnp.Karp.MonoSatProg

/-!
# ONE-IN-THREE 3SAT ≤ₚ MONOTONE ONE-IN-THREE 3SAT

`mop_cmd` computes `mop_T x` (`Pnp/Karp/MonoOITProgA.lean`) on the bit code of `x`, with the
stack layout of `Pnp/Karp/MonoSatProg.lean` (`0` input, `1` output, `2` unary `j`, `3` unary
count, `4` temporary):

1. `MonoSat.mop_parse`, `trimC 4`, `move 4 0`: stack `0` holds the code of `trunc x`, stack `3`
   holds `|x|` marks;
2. `mop_map`: print `mop_g s` for each symbol of `trunc x` (the clause rows);
3. `mop_blocks`: for `j = 0, …, |x| - 1` print the four rows `mop_grp j`.

`mop_correct` (`OILang x ↔ MOILang (mop_T x)`) makes it a reduction; `oi_le_moi_of` does not
need its hypothesis.
-/

namespace Pnp.Karp.MonoOIT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT
  Pnp.Karp.OneInThree

/-! ## The clause rows -/

theorem mop_g_len (s : SatSym) : (mop_g s).length ≤ 6 := by
  cases s <;> simp [mop_g]

def mop_map : Cmd := .loop (Clique.disp 0 fun s => emitL (mop_g s))

theorem mop_ex_map (j d : ℕ) (τ : ℕ → Str) : ∀ (l O : List SatSym),
    ExecLe mop_map (S (l.flatMap ic) O j d τ) (.norm (S [] (O ++ l.flatMap mop_g) j d τ))
      (15 * l.length + 2)
  | [], O => (Clique.ex_disp_nil (by simp)).cast (by simp) le_rfl
  | s :: l, O => by
    have ih := mop_ex_map j d τ l (O ++ mop_g s)
    have hb := Clique.ex_disp (k := 0) (f := fun s => emitL (mop_g s)) (s := s)
      (Q' := l.flatMap ic) (σ := S ((s :: l).flatMap ic) O j d τ) (by simp)
      (by rw [S_upd0]; exact ex_emitL (mop_g s) _ O j d τ)
    refine (ExecLe.loop_norm hb ih).cast (by simp) ?_
    have := mop_g_len s; simp; omega

/-! ## The variable blocks -/

/-- Print `zero^(6j) ++ P ++ [sep]`. -/
def mop_rowC (P : List SatSym) : Cmd :=
  .seq (emitZ 2) (.seq (emitZ 2) (.seq (emitZ 2) (emitL (P ++ [sep]))))

theorem mop_ex_rowC (P : List SatSym) (r : Str) (O : List SatSym) (j d : ℕ) (τ : ℕ → Str) :
    ExecLe (mop_rowC P) (S r O j d τ)
      (.norm (S r (O ++ (List.replicate (6 * j) zero ++ P ++ [sep])) j d τ))
      (27 * j + 2 * P.length + 15) := by
  have h1 := ex_emitZ2 r O j d τ
  have h2 := ex_emitZ2 r (O ++ zs (2 * j)) j d τ
  have h3 := ex_emitZ2 r (O ++ zs (2 * j) ++ zs (2 * j)) j d τ
  have h4 := ex_emitL (P ++ [sep]) r (O ++ zs (2 * j) ++ zs (2 * j) ++ zs (2 * j)) j d τ
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ (by simp; omega)
  rw [show 6 * j = 2 * j + 2 * j + 2 * j by ring, ← List.replicate_append_replicate,
    ← List.replicate_append_replicate]
  simp [zs, List.append_assoc]

/-- Print the rows `P` (each prefixed by `zero^(6j)`), then `j := j + 1`. -/
def mop_rowsC : List (List SatSym) → Cmd
  | [] => .push 2 true
  | P :: Ps => .seq (mop_rowC P) (mop_rowsC Ps)

theorem mop_ex_rowsC (r : Str) (j d : ℕ) (τ : ℕ → Str) : ∀ (Ps : List (List SatSym)) (O : List SatSym),
    (∀ P ∈ Ps, P.length ≤ 6) →
    ExecLe (mop_rowsC Ps) (S r O j d τ)
      (.norm (S r (O ++ (Ps.map (List.replicate (6 * j) zero ++ ·)).flatMap (· ++ [sep])) (j + 1) d τ))
      (Ps.length * (27 * j + 27) + 1)
  | [], O, _ => by
    have h5 := ExecLe.push 2 true (S r O j d τ)
    rw [S_2, show true :: List.replicate j true = List.replicate (j + 1) true from rfl,
      S_upd2] at h5
    exact h5.cast (by simp) (by simp)
  | P :: Ps, O, hP => by
    have h1 := mop_ex_rowC P r O j d τ
    have h2 := mop_ex_rowsC r j d τ Ps (O ++ (List.replicate (6 * j) zero ++ P ++ [sep]))
      (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ))
    have hl := hP P (List.mem_cons_self ..)
    refine (h1.seq_norm h2).cast ?_ ?_
    · simp [List.append_assoc]
    · simp only [List.length_cons]; nlinarith

def mop_blk : Cmd := mop_rowsC mop_pats

def mop_blocks : Cmd := .loop (.pop 3 .brk mop_blk mop_blk)

theorem mop_pats_len : ∀ P ∈ mop_pats, P.length ≤ 6 := by decide

theorem mop_ex_blocks (r : Str) (τ : ℕ → Str) : ∀ (d j : ℕ) (O : List SatSym),
    ExecLe mop_blocks (S r O j d τ)
      (.norm (S r (O ++ ((List.range' j d).flatMap mop_grp).flatMap (· ++ [sep])) (j + d) 0 τ))
      (d * (108 * (j + d) + 110) + 2)
  | 0, j, O => (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast (by simp)
      (by simp)
  | d + 1, j, O => by
    have hb : ExecLe (.pop 3 .brk mop_blk mop_blk) (S r O j (d + 1) τ)
        (.norm (S r (O ++ (mop_grp j).flatMap (· ++ [sep])) (j + 1) d τ)) (108 * j + 110) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate d true)
        (by rw [S_3, List.replicate_succ]) ?_
      rw [S_upd3]
      exact (mop_ex_rowsC r j d τ mop_pats O mop_pats_len).cast rfl
        (by simp [mop_pats]; omega)
    have ih := mop_ex_blocks r τ d (j + 1) (O ++ (mop_grp j).flatMap (· ++ [sep]))
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 2
      · simp [List.range'_succ, List.flatMap_append, List.append_assoc]
      · omega
    · rw [show j + 1 + d = j + (d + 1) by omega]
      nlinarith

/-! ## The whole program -/

def mop_cmd : Cmd :=
  .seq MonoSat.mop_parse (.seq (Clique.trimC 4) (.seq (move 4 0) (.seq mop_map mop_blocks)))

theorem mop_exec_cmd (x : Str) : ∃ σ', ExecLe mop_cmd (init [x]).stk (.norm σ') (tb 6 x.length) ∧
    σ' 1 = ((mop_T (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set I := (init [x]).stk
  set n := w.length
  set Tc := (Clique.trunc w).flatMap ic
  have hwx : n ≤ x.length := FunBridge.length_dec2_le x
  have hLw : (Clique.trunc w).length ≤ n := Clique.length_trunc_le w
  have hT : Tc.length = 2 * (Clique.trunc w).length := length_flatMap_ic _
  have h0 : I 0 = x := rfl
  have he : ∀ j, j ≠ 0 → I j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [I, init]
  have p1 := MonoSat.mop_ex_parse x I h0
  set σ1 := update (update (update I 0 []) 4 ((w.flatMap ic).reverse ++ I 4)) 3
    (List.replicate n true ++ I 3)
  have p2 := Clique.exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 (Tc.reverse)
  have p3 := exec_move (a := 4) (b := 0) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 0 ((σ2 4).reverse ++ σ2 0) = S Tc [] 0 n I := by
    funext j
    simp only [σ2, σ1, S, update_apply]
    split_ifs <;> subst_vars <;> simp_all [enc]
  rw [e3] at p3
  have p4 := mop_ex_map 0 n I (Clique.trunc w) []
  have p5 := mop_ex_blocks [] I n 0 ([] ++ (Clique.trunc w).flatMap mop_g)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm p5)))).mono ?_, ?_⟩
  · simp only [tb, σ2, update_self, List.length_reverse]
    rw [hT]
    set m := x.length
    have e : (m + 2) ^ 6 = m ^ 6 + 12 * m ^ 5 + 60 * m ^ 4 + 160 * m ^ 3 + 240 * m ^ 2 +
      192 * m + 64 := by ring
    have hn2 : n * (108 * (0 + n) + 110) ≤ 108 * m ^ 2 + 110 * m := by nlinarith
    have hwn : w.length = n := rfl
    omega
  · rw [S_1, mop_T]; simp [enc, n]

/-- **ONE-IN-THREE 3SAT ≤ₚ MONOTONE ONE-IN-THREE 3SAT** (the hypothesis is not needed: the
program computes `mop_T`, whose correctness `mop_correct` is proved directly). -/
theorem oi_le_moi_of (_h : ∀ x, OILang x ↔ MOILang (MOI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) OneInThree.OILang MOILang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mop_cmd 1 6 (fun x => mop_T (FunBridge.dec2 x)) mop_exec_cmd mop_T
    (fun w => by
      show mop_T w = mop_T (FunBridge.dec2 (w.flatMap ic))
      rw [FunBridge.dec2_flatMap_ic])
  exact ⟨mop_T, hc, fun w => mop_correct w⟩

end Pnp.Karp.MonoOIT
