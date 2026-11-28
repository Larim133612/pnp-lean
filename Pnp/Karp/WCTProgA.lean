import Pnp.Karp.WCT
import Pnp.Karp.MinSumSqProgA

/-!
# Unary WEIGHTED COMPLETION TIME reduction program, part A: halving and the row loop

State `srp_st` (`Pnp/Karp/SeqRDProgA.lean`): `0` the output; `1` the code of the input rows;
`2` the row buffer; `3` temporary; `4` a counter; `5` a copy of the current row;
`6` the accumulator `rv (uRow A)`; `7` junk; `8` the counter `m`; `9` junk.

* `wcp_hv`: print `uRow (A / 2)` from the accumulator `rv (uRow A)` (stack `6`);
* `wcp_X`: for the row buffer `rv (uRow a)`, print `uRow a` twice and add `a · a` to the
  accumulator;
* `wcp_rowL`: the row loop (every row but the last one goes through `wcp_X`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.WCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.NumTS
  Pnp.Karp.MinSumSq

/-! ## Unary halving of the accumulator onto the output -/

def wcp_h4 : Cmd := pushList 0 (rv [pos])
def wcp_h3 : Cmd := .pop 6 .brk wcp_h4 wcp_h4
def wcp_h2 : Cmd := .pop 6 .brk wcp_h3 wcp_h3
def wcp_h1 : Cmd := .pop 6 .brk wcp_h2 wcp_h2
def wcp_hv : Cmd := .loop (.pop 6 .brk wcp_h1 wcp_h1)

theorem wcp_rv_uRow_two (n : ℕ) :
    rv (uRow (n + 2)) = false :: true :: false :: true :: rv (uRow n) := by
  rw [fpup_rv_uRow_succ, fpup_rv_uRow_succ]; rfl

theorem wcp_ex_hv (i rb c p ac k x : Str) : ∀ (n : ℕ) (E : List SatSym),
    ExecLe wcp_hv (srp_st (rv E) i rb c p (rv (uRow n)) ac k x)
      (.norm (srp_st (rv (E ++ uRow (n / 2))) i rb c p [] ac k x)) (4 * n + 4)
  | 0, E => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [uRow]) (by omega)
  | 1, E => by
    have e : rv (uRow 1) = false :: true :: [] := rfl
    have hb : ExecLe (.pop 6 .brk wcp_h1 wcp_h1) (srp_st (rv E) i rb c p (rv (uRow 1)) ac k x)
        (.brk (srp_st (rv E) i rb c p [] ac k x)) 4 := by
      refine ExecLe.pop_same (s := [true]) (by rw [srp_st6, e]) ?_
      rw [srp_u6]
      refine ExecLe.pop_same (s := []) rfl ?_
      rw [srp_u6]
      exact ExecLe.pop_nil rfl (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp [uRow]) (by omega)
  | n + 2, E => by
    have hb : ExecLe (.pop 6 .brk wcp_h1 wcp_h1) (srp_st (rv E) i rb c p (rv (uRow (n + 2))) ac k x)
        (.norm (srp_st (rv (E ++ [pos])) i rb c p (rv (uRow n)) ac k x)) 7 := by
      rw [wcp_rv_uRow_two]
      refine ExecLe.pop_same rfl ?_
      rw [srp_u6]
      refine ExecLe.pop_same rfl ?_
      rw [srp_u6]
      refine ExecLe.pop_same rfl ?_
      rw [srp_u6]
      refine ExecLe.pop_same rfl ?_
      rw [srp_u6]
      exact (srp_ex_em i rb c p (rv (uRow n)) ac k x E [pos]).cast rfl (by simp)
    have ih := wcp_ex_hv i rb c p ac k x n (E ++ [pos])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    rw [show (n + 2) / 2 = n / 2 + 1 by omega]
    simp [uRow, List.replicate_succ]

/-! ## One item row -/

def wcp_X : Cmd :=
  .seq (copyVia 2 5 3) (.seq (copyVia 2 0 3) (.seq (pushList 0 (rv [sep])) (.seq (copyVia 2 0 3)
    (.seq (pushList 0 (rv [sep])) (.seq msp_half (.seq srp_mul (drain 5)))))))

theorem wcp_ex_X (a A : ℕ) (E : List SatSym) (i ac k x : Str) :
    ExecLe wcp_X (srp_st (rv E) i (rv (uRow a)) [] [] (rv (uRow A)) ac k x)
      (.norm (srp_st (rv (E ++ (uRow a ++ [sep]) ++ (uRow a ++ [sep]))) i [] [] []
        (rv (uRow (a * a + A))) ac k x))
      (10 * a * a + 50 * a + 30) := by
  have h1 := srp_ex_cp (rv E) i (rv (uRow a)) [] [] (rv (uRow A)) ac k x (a := 2) (b := 5)
    (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st2, srp_st5, List.append_nil] at h1
  have h2 := srp_ex_cp (rv E) i (rv (uRow a)) [] (rv (uRow a)) (rv (uRow A)) ac k x (a := 2)
    (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_em i (rv (uRow a)) [] (rv (uRow a)) (rv (uRow A)) ac k x (E ++ uRow a) [sep]
  have h4 := srp_ex_cp (rv (E ++ uRow a ++ [sep])) i (rv (uRow a)) [] (rv (uRow a))
    (rv (uRow A)) ac k x (a := 2) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h4
  have h5 := srp_ex_em i (rv (uRow a)) [] (rv (uRow a)) (rv (uRow A)) ac k x
    (E ++ uRow a ++ [sep] ++ uRow a) [sep]
  have h6 := msp_ex_half (rv (E ++ uRow a ++ [sep] ++ uRow a ++ [sep])) i (rv (uRow a))
    (rv (uRow A)) ac k x a []
  simp only [List.append_nil] at h6
  have h7 := srp_ex_mul (rv (E ++ uRow a ++ [sep] ++ uRow a ++ [sep])) i [] (rv (uRow a)) ac k x
    a (rv (uRow A))
  simp only [fpup_rv_uRow_mul, ← fpup_rv_uRow_add] at h7
  have h8 := msp_ex_dr5 (rv (E ++ uRow a ++ [sep] ++ uRow a ++ [sep])) i [] [] (rv (uRow a))
    (rv (uRow (a * a + A))) ac k x
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm h8))))))).cast ?_ ?_
  · simp only [List.append_assoc]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; nlinarith

/-! ## The row loop -/

def wcp_rowL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 wcp_X))

/-- The printed rows: every row but the last one, twice. -/
def wcp_O (rows : List (List SatSym)) : List SatSym :=
  (rows.dropLast.flatMap (fun r => [uRow r.length, uRow r.length])).flatMap (· ++ [sep])

/-- The sum of the squared lengths of all rows but the last one. -/
def wcp_Q (rows : List (List SatSym)) : ℕ :=
  (rows.dropLast.map fun r => r.length * r.length).sum

theorem wcp_ex_rowL (Z : ℕ) (ac k x : Str) :
    ∀ (rows : List (List SatSym)) (E : List SatSym) (A : ℕ),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe wcp_rowL (srp_st (rv E) (fpup_code rows) [] [] [] (rv (uRow A)) ac k x)
      (.norm (srp_st (rv (E ++ wcp_O rows)) [] (rv (uRow (rows.getLastD []).length)) [] []
        (rv (uRow (wcp_Q rows + A))) ac k x))
      ((rows.length + 1) * (10 * Z * Z + 60 * Z + 50))
  | [], E, A, _ => by
    have h1 := fpup_ex_rdRow_nil (srp_st (rv E) (fpup_code []) [] [] [] (rv (uRow A)) ac k x) rfl
    have h2 : ExecLe (tpp_pk 1 wcp_X) (srp_st (rv E) (fpup_code []) [] [] [] (rv (uRow A)) ac k x)
        (.brk (srp_st (rv E) (fpup_code []) [] [] [] (rv (uRow A)) ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [wcp_O, wcp_Q, fpup_code, uRow]
  | [r], E, A, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r [] (rv E) [] [] (rv (uRow A)) ac k x hr1.1
    have h2 : ExecLe (tpp_pk 1 wcp_X)
        (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) [] [] (rv (uRow A)) ac k x)
        (.brk (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) [] [] (rv (uRow A)) ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [wcp_O, wcp_Q, ntp_code_nil]
    · simp only [List.length_cons, List.length_nil]; nlinarith [hr1.2]
  | r :: r' :: rs, E, A, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r (r' :: rs) (rv E) [] [] (rv (uRow A)) ac k x hr1.1
    obtain ⟨b, M', hbm⟩ := ntp_code_ne r' rs
    have h2 := tpp_ex_pk (srp_st (rv E) (fpup_code (r' :: rs)) (rv (uRow r.length)) [] []
      (rv (uRow A)) ac k x) (k := 1) hbm (wcp_ex_X r.length A E _ ac k x)
    have ih := wcp_ex_rowL Z ac k x (r' :: rs)
      (E ++ (uRow r.length ++ [sep]) ++ (uRow r.length ++ [sep])) (r.length * r.length + A)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    have eQ : wcp_Q (r' :: rs) + (r.length * r.length + A) = wcp_Q (r :: r' :: rs) + A := by
      simp only [wcp_Q, List.dropLast_cons_cons, List.map_cons, List.sum_cons]; ring
    have eO : E ++ (uRow r.length ++ [sep]) ++ (uRow r.length ++ [sep]) ++ wcp_O (r' :: rs) =
        E ++ wcp_O (r :: r' :: rs) := by
      simp [wcp_O]
    rw [eQ, eO] at ih
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · simp
    · have := hr1.2
      simp only [List.length_cons] at this ⊢
      nlinarith

theorem wcp_sq_le (Z : ℕ) : ∀ (L : List (List SatSym)), (∀ r ∈ L, r.length ≤ Z) →
    (L.map fun r => r.length * r.length).sum ≤ L.length * (Z * Z)
  | [], _ => by simp
  | r :: L, h => by
    have h1 := h r List.mem_cons_self
    have ih := wcp_sq_le Z L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := Nat.mul_le_mul h1 h1
    nlinarith

theorem wcp_Q_le (Z : ℕ) (rows : List (List SatSym)) (h : ∀ r ∈ rows, r.length ≤ Z) :
    wcp_Q rows ≤ rows.length * (Z * Z) := by
  have h1 := wcp_sq_le Z rows.dropLast (fun r hr => h r (List.mem_of_mem_dropLast hr))
  have h2 : rows.dropLast.length ≤ rows.length := by simp
  exact h1.trans (Nat.mul_le_mul_right _ h2)

end Pnp.Karp.WCT
