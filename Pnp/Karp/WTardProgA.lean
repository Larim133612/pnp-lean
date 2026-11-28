import Pnp.Karp.WTard
import Pnp.Karp.WCTProg

/-!
# The unary weighted-tardiness reduction program, part A: the loops

State `srp_st` (`Pnp/Karp/SeqRDProgA.lean`).

* `wtp_sqL`: read all rows, add the squared length of every row but the last one to the
  accumulator on stack `6` (nothing printed); the last row stays in the buffer;
* `wtp_itL`: print the task `(a, 2 a, 0)` for every row `a` but the last one;
* `wtp_sL`: print the separators `(1, K + 1, (j + 1) P)` (`K` on stack `6`, `P` on stack `5`,
  accumulator on stack `7`, counter on stack `8`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.WTard

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.NumTS
  Pnp.Karp.MinSumSq Pnp.Karp.WCT

/-! ## Squaring a row into the accumulator -/

def wtp_sqX : Cmd := .seq (copyVia 2 5 3) (.seq msp_half (.seq srp_mul (drain 5)))

theorem wtp_ex_sqX (a A : ℕ) (o i ac k x : Str) :
    ExecLe wtp_sqX (srp_st o i (rv (uRow a)) [] [] (rv (uRow A)) ac k x)
      (.norm (srp_st o i [] [] [] (rv (uRow (a * a + A))) ac k x))
      (10 * a * a + 30 * a + 20) := by
  have h1 := srp_ex_cp o i (rv (uRow a)) [] [] (rv (uRow A)) ac k x (a := 2) (b := 5)
    (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st2, srp_st5, List.append_nil] at h1
  have h6 := msp_ex_half o i (rv (uRow a)) (rv (uRow A)) ac k x a []
  simp only [List.append_nil] at h6
  have h7 := srp_ex_mul o i [] (rv (uRow a)) ac k x a (rv (uRow A))
  simp only [fpup_rv_uRow_mul, ← fpup_rv_uRow_add] at h7
  have h8 := msp_ex_dr5 o i [] [] (rv (uRow a)) (rv (uRow (a * a + A))) ac k x
  refine (h1.seq_norm (h6.seq_norm (h7.seq_norm h8))).mono ?_
  simp only [fpup_len_rv_uRow]; nlinarith

def wtp_sqL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 wtp_sqX))

theorem wtp_ex_sqL (Z : ℕ) (o ac k x : Str) :
    ∀ (rows : List (List SatSym)) (A : ℕ),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe wtp_sqL (srp_st o (fpup_code rows) [] [] [] (rv (uRow A)) ac k x)
      (.norm (srp_st o [] (rv (uRow (rows.getLastD []).length)) [] []
        (rv (uRow (wcp_Q rows + A))) ac k x))
      ((rows.length + 1) * (10 * Z * Z + 40 * Z + 30))
  | [], A, _ => by
    have h1 := fpup_ex_rdRow_nil (srp_st o (fpup_code []) [] [] [] (rv (uRow A)) ac k x) rfl
    have h2 : ExecLe (tpp_pk 1 wtp_sqX) (srp_st o (fpup_code []) [] [] [] (rv (uRow A)) ac k x)
        (.brk (srp_st o (fpup_code []) [] [] [] (rv (uRow A)) ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [wcp_Q, fpup_code, uRow]
  | [r], A, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r [] o [] [] (rv (uRow A)) ac k x hr1.1
    have h2 : ExecLe (tpp_pk 1 wtp_sqX)
        (srp_st o (fpup_code []) (rv (uRow r.length)) [] [] (rv (uRow A)) ac k x)
        (.brk (srp_st o (fpup_code []) (rv (uRow r.length)) [] [] (rv (uRow A)) ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [wcp_Q, ntp_code_nil]
    · simp only [List.length_cons, List.length_nil]; nlinarith [hr1.2]
  | r :: r' :: rs, A, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r (r' :: rs) o [] [] (rv (uRow A)) ac k x hr1.1
    obtain ⟨b, M', hbm⟩ := ntp_code_ne r' rs
    have h2 := tpp_ex_pk (srp_st o (fpup_code (r' :: rs)) (rv (uRow r.length)) [] []
      (rv (uRow A)) ac k x) (k := 1) hbm (wtp_ex_sqX r.length A o _ ac k x)
    have ih := wtp_ex_sqL Z o ac k x (r' :: rs) (r.length * r.length + A)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    have eQ : wcp_Q (r' :: rs) + (r.length * r.length + A) = wcp_Q (r :: r' :: rs) + A := by
      simp only [wcp_Q, List.dropLast_cons_cons, List.map_cons, List.sum_cons]; ring
    rw [eQ] at ih
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · simp
    · have := hr1.2
      simp only [List.length_cons] at this ⊢
      nlinarith

/-! ## Printing an item task -/

def wtp_pr : Cmd :=
  .seq (copyVia 2 0 3) (.seq (pushList 0 (rv [sep])) (.seq (copyVia 2 0 3) (.seq (copyVia 2 0 3)
    (.seq (pushList 0 (rv [sep, sep])) (drain 2)))))

theorem wtp_ex_pr (a : ℕ) (E : List SatSym) (i c p d ac k x : Str) :
    ExecLe wtp_pr (srp_st (rv E) i (rv (uRow a)) c p d ac k x)
      (.norm (srp_st (rv (E ++ (wtask a (2 * a) 0).flatMap (· ++ [sep]))) i [] c p d ac k x))
      (40 * a + 30) := by
  have h1 := srp_ex_cp (rv E) i (rv (uRow a)) c p d ac k x (a := 2) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h1
  have h2 := srp_ex_em i (rv (uRow a)) c p d ac k x (E ++ uRow a) [sep]
  have h3 := srp_ex_cp (rv (E ++ uRow a ++ [sep])) i (rv (uRow a)) c p d ac k x (a := 2) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h3
  have h4 := srp_ex_cp (rv (E ++ uRow a ++ [sep] ++ uRow a)) i (rv (uRow a)) c p d ac k x
    (a := 2) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h4
  have h5 := srp_ex_em i (rv (uRow a)) c p d ac k x (E ++ uRow a ++ [sep] ++ uRow a ++ uRow a)
    [sep, sep]
  have h6 := srp_ex_dr2 (rv (E ++ uRow a ++ [sep] ++ uRow a ++ uRow a ++ [sep, sep])) i
    (rv (uRow a)) c p d ac k x
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 2
    rw [show 2 * a = a + a by omega]
    simp only [wtask, uRow, List.replicate_add, List.flatMap_cons, List.flatMap_nil,
      List.replicate_zero, List.append_assoc, List.nil_append, List.append_nil,
      List.singleton_append, List.cons_append]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

/-! ## The item loop -/

def wtp_itL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 wtp_pr))

/-- The printed item tasks. -/
def wtp_itO (rows : List (List SatSym)) : List SatSym :=
  (rows.dropLast.flatMap (fun r => wtask r.length (2 * r.length) 0)).flatMap (· ++ [sep])

theorem wtp_ex_itL (Z : ℕ) (c p d ac k x : Str) :
    ∀ (rows : List (List SatSym)) (E : List SatSym),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe wtp_itL (srp_st (rv E) (fpup_code rows) [] c p d ac k x)
      (.norm (srp_st (rv (E ++ wtp_itO rows)) [] (rv (uRow (rows.getLastD []).length)) c p d
        ac k x))
      ((rows.length + 1) * (50 * Z + 40))
  | [], E, _ => by
    have h1 := fpup_ex_rdRow_nil (srp_st (rv E) (fpup_code []) [] c p d ac k x) rfl
    have h2 : ExecLe (tpp_pk 1 wtp_pr) (srp_st (rv E) (fpup_code []) [] c p d ac k x)
        (.brk (srp_st (rv E) (fpup_code []) [] c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [wtp_itO, fpup_code, uRow]
  | [r], E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r [] (rv E) c p d ac k x hr1.1
    have h2 : ExecLe (tpp_pk 1 wtp_pr)
        (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) c p d ac k x)
        (.brk (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [wtp_itO, ntp_code_nil]
    · simp only [List.length_cons, List.length_nil]; nlinarith [hr1.2]
  | r :: r' :: rs, E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r (r' :: rs) (rv E) c p d ac k x hr1.1
    obtain ⟨b, M', hbm⟩ := ntp_code_ne r' rs
    have h2 := tpp_ex_pk (srp_st (rv E) (fpup_code (r' :: rs)) (rv (uRow r.length)) c p d ac k x)
      (k := 1) hbm (wtp_ex_pr r.length E _ c p d ac k x)
    have ih := wtp_ex_itL Z c p d ac k x (r' :: rs)
      (E ++ (wtask r.length (2 * r.length) 0).flatMap (· ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · congr 2
      simp [wtp_itO, List.flatMap_append]
    · have := hr1.2
      simp only [List.length_cons] at this ⊢
      nlinarith

/-! ## Printing a separator task -/

def wtp_sb : Cmd :=
  .seq (pushList 0 (rv [pos, sep])) (.seq (copyVia 6 0 3) (.seq (pushList 0 (rv [pos, sep]))
    (.seq (copyVia 7 0 3) (.seq (pushList 0 (rv [sep])) (copyVia 5 7 3)))))

theorem wtp_ex_sb (P A K : ℕ) (E : List SatSym) (i rb c k x : Str) :
    ExecLe wtp_sb (srp_st (rv E) i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow A)) k x)
      (.norm (srp_st (rv (E ++ (wtask 1 (K + 1) A).flatMap (· ++ [sep]))) i rb c (rv (uRow P))
        (rv (uRow K)) (rv (uRow (P + A))) k x))
      (10 * K + 20 * A + 10 * P + 40) := by
  have h1 := srp_ex_em i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow A)) k x E [pos, sep]
  have h2 := srp_ex_cp (rv (E ++ [pos, sep])) i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow A)) k x
    (a := 6) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st6, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_em i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow A)) k x
    (E ++ [pos, sep] ++ uRow K) [pos, sep]
  have h4 := srp_ex_cp (rv (E ++ [pos, sep] ++ uRow K ++ [pos, sep])) i rb c (rv (uRow P))
    (rv (uRow K)) (rv (uRow A)) k x (a := 7) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st7, srp_st0, ← rv_append] at h4
  have h5 := srp_ex_em i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow A)) k x
    (E ++ [pos, sep] ++ uRow K ++ [pos, sep] ++ uRow A) [sep]
  have h6 := srp_ex_cp (rv (E ++ [pos, sep] ++ uRow K ++ [pos, sep] ++ uRow A ++ [sep])) i rb c
    (rv (uRow P)) (rv (uRow K)) (rv (uRow A)) k x (a := 5) (b := 7) (by decide) (by decide)
    (by decide)
  simp only [srp_u7, srp_st7, srp_st5, ← fpup_rv_uRow_add] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 2; simp [wtask, uRow, List.replicate_succ']
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

/-! ## The separator loop -/

def wtp_sL : Cmd := .loop (.pop 8 .brk wtp_sb wtp_sb)

/-- The printed separator tasks `j + 1, …, j + t`. -/
def wtp_sO (K P : ℕ) : ℕ → ℕ → List SatSym
  | _, 0 => []
  | j, t + 1 => (wtask 1 (K + 1) ((j + 1) * P)).flatMap (· ++ [sep]) ++ wtp_sO K P (j + 1) t

theorem wtp_sO_eq (K P : ℕ) : ∀ (t j : ℕ), wtp_sO K P j t =
    ((List.range t).flatMap (fun i => wtask 1 (K + 1) ((j + i + 1) * P))).flatMap (· ++ [sep])
  | 0, j => by simp [wtp_sO]
  | t + 1, j => by
    rw [wtp_sO, wtp_sO_eq K P t (j + 1), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.flatMap_append]
    simp only [show ∀ i, j + 1 + i + 1 = j + (i + 1) + 1 from fun i => by omega, Nat.add_zero]

theorem wtp_ex_sL (K P Z : ℕ) (i rb c x : Str) : ∀ (t j : ℕ) (E : List SatSym),
    (j + t + 1) * P ≤ Z →
    ExecLe wtp_sL (srp_st (rv E) i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow ((j + 1) * P)))
        (List.replicate t false) x)
      (.norm (srp_st (rv (E ++ wtp_sO K P j t)) i rb c (rv (uRow P)) (rv (uRow K))
        (rv (uRow ((j + t + 1) * P))) [] x))
      (t * (10 * K + 30 * Z + 50) + 2)
  | 0, j, E, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [wtp_sO]) (by omega)
  | t + 1, j, E, hZ => by
    have hb : ExecLe (.pop 8 .brk wtp_sb wtp_sb)
        (srp_st (rv E) i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow ((j + 1) * P)))
          (List.replicate (t + 1) false) x)
        (.norm (srp_st (rv (E ++ (wtask 1 (K + 1) ((j + 1) * P)).flatMap (· ++ [sep])))
          i rb c (rv (uRow P)) (rv (uRow K)) (rv (uRow ((j + 1 + 1) * P)))
          (List.replicate t false) x))
        (10 * K + 20 * ((j + 1) * P) + 10 * P + 41) := by
      refine ExecLe.pop_same (s := List.replicate t false) rfl ?_
      rw [srp_u8]
      exact (wtp_ex_sb P ((j + 1) * P) K E i rb c _ x).cast
        (by rw [show P + (j + 1) * P = (j + 1 + 1) * P by ring]) le_rfl
    have ih := wtp_ex_sL K P Z i rb c x t (j + 1)
      (E ++ (wtask 1 (K + 1) ((j + 1) * P)).flatMap (· ++ [sep]))
      (by rw [show j + 1 + t + 1 = j + (t + 1) + 1 by omega]; exact hZ)
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 1
      rw [wtp_sO, show j + 1 + t + 1 = j + (t + 1) + 1 by omega, List.append_assoc]
    · have e1 : (j + 1) * P ≤ Z := le_trans (Nat.mul_le_mul_right _ (by omega)) hZ
      have e2 : P ≤ Z := le_trans (by nlinarith) e1
      nlinarith

end Pnp.Karp.WTard
