import Pnp.Karp.PartTri
import Pnp.Karp.SeqRDProg

/-!
# The PARTITION INTO TRIANGLES program, part A: the small loops

State `srp_st` (`Pnp/Karp/SeqRDProgA.lean`): `0` the output; `1` the code of the input rows;
`2` the row buffer; `3` temporary; `4` `rv (uRow N)`; `5` the code of the current row;
`6` the work copy of the row; `7` `rv (uRow (9 i))`; `8` the zero counter.

* `ptp_un L`: print `L` once per unit of `rv (uRow n)` on stack `8`;
* `ptp_sel c`: print `selP c r` from the code of `r` on stack `6`;
* `ptp_rdR`: move one row (up to its `sep`) from stack `1` to stack `2` (reversed code).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PartTri

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD

/-- Print `L`. -/
def ptp_em (L : List SatSym) : Cmd := pushList 0 (rv L)

/-! ## Unary printing -/

def ptp_unB (L : List SatSym) : Cmd := .pop 8 .brk (ptp_em L) (ptp_em L)
def ptp_un (L : List SatSym) : Cmd := .loop (.pop 8 .brk (ptp_unB L) (ptp_unB L))

theorem ptp_ex_un (L : List SatSym) (i rb c p d ac x : Str) : ∀ (n : ℕ) (E : List SatSym),
    ExecLe (ptp_un L) (srp_st (rv E) i rb c p d ac (rv (uRow n)) x)
      (.norm (srp_st (rv (E ++ (List.replicate n L).flatten)) i rb c p d ac [] x))
      (n * (2 * L.length + 4) + 2)
  | 0, E => by
    have h : ExecLe (.loop (.pop 8 .brk (ptp_unB L) (ptp_unB L)))
        (srp_st (rv E) i rb c p d ac (rv (uRow 0)) x)
        (.norm (srp_st (rv E) i rb c p d ac (rv (uRow 0)) x)) 2 :=
      ExecLe.loop_brk (ExecLe.pop_nil (by simp [uRow]) (ExecLe.brk _))
    exact h.cast (by simp [uRow]) (by omega)
  | n + 1, E => by
    have hb : ExecLe (.pop 8 .brk (ptp_unB L) (ptp_unB L))
        (srp_st (rv E) i rb c p d ac (rv (uRow (n + 1))) x)
        (.norm (srp_st (rv (E ++ L)) i rb c p d ac (rv (uRow n)) x)) (2 * L.length + 3) := by
      rw [fpup_rv_uRow_succ]
      refine ExecLe.pop_same (s := true :: rv (uRow n)) rfl ?_
      rw [srp_u8]
      refine ExecLe.pop_same (T := 2 * L.length + 1) (s := rv (uRow n)) rfl ?_
      rw [srp_u8]
      exact srp_ex_em i rb c p d ac (rv (uRow n)) x E L
    have ih := ptp_ex_un L i rb c p d ac x n (E ++ L)
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · simp [List.replicate_succ]
    · have e : (n + 1) * (2 * L.length + 4) = n * (2 * L.length + 4) + (2 * L.length + 4) := by
        ring
      omega

/-! ## Selecting the `c`-th `pos` -/

def ptp_Z : Cmd := ptp_em [zero]
def ptp_zB : Cmd := .pop 6 .brk ptp_Z ptp_Z
def ptp_zall : Cmd := .loop (.pop 6 .brk ptp_zB ptp_zB)

theorem ptp_ic2 (s : SatSym) : ∃ b1 b2, ic s = [b1, b2] := by
  cases s <;> exact ⟨_, _, rfl⟩

theorem ptp_ex_zall (i rb c p ac k x : Str) : ∀ (r : List SatSym) (E : List SatSym),
    ExecLe ptp_zall (srp_st (rv E) i rb c p (r.flatMap ic) ac k x)
      (.norm (srp_st (rv (E ++ r.map (fun _ => zero))) i rb c p [] ac k x)) (5 * r.length + 2)
  | [], E => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp) (by omega)
  | s :: r, E => by
    obtain ⟨b1, b2, hs⟩ := ptp_ic2 s
    have hb : ExecLe (.pop 6 .brk ptp_zB ptp_zB) (srp_st (rv E) i rb c p ((s :: r).flatMap ic) ac k x)
        (.norm (srp_st (rv (E ++ [zero])) i rb c p (r.flatMap ic) ac k x)) 5 := by
      refine ExecLe.pop_same (b := b1) (s := b2 :: r.flatMap ic) (by simp [hs]) ?_
      rw [srp_u6]
      refine ExecLe.pop_same (T := 3) (s := r.flatMap ic) rfl ?_
      rw [srp_u6]
      exact (srp_ex_em i rb c p (r.flatMap ic) ac k x E [zero])
    have ih := ptp_ex_zall i rb c p ac k x r (E ++ [zero])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp

/-- The loop body: on a non-`pos` symbol print `zero`, on `pos` run `Y`. -/
def ptp_selB (Y : Cmd) : Cmd := .pop 6 .brk ptp_zB (.pop 6 .brk Y ptp_Z)

def ptp_selY : ℕ → Cmd
  | 0 => .seq (ptp_em [pos]) (.seq ptp_zall .brk)
  | c + 1 => .seq ptp_Z (.seq (.loop (ptp_selB (ptp_selY c))) .brk)

def ptp_sel (c : ℕ) : Cmd := .loop (ptp_selB (ptp_selY c))

theorem ptp_ex_selB_np (Y : Cmd) (i rb c p ac k x : Str) (s : SatSym) (hs : s ≠ pos)
    (r : List SatSym) (E : List SatSym) :
    ExecLe (ptp_selB Y) (srp_st (rv E) i rb c p ((s :: r).flatMap ic) ac k x)
      (.norm (srp_st (rv (E ++ [zero])) i rb c p (r.flatMap ic) ac k x)) 5 := by
  have em : ExecLe ptp_Z (srp_st (rv E) i rb c p (r.flatMap ic) ac k x)
      (.norm (srp_st (rv (E ++ [zero])) i rb c p (r.flatMap ic) ac k x)) 3 :=
    srp_ex_em i rb c p (r.flatMap ic) ac k x E [zero]
  cases s with
  | pos => exact absurd rfl hs
  | zero =>
    refine ExecLe.pop_cons (b := false) (s := true :: r.flatMap ic) rfl ?_
    simp only [Bool.false_eq_true, ite_false, srp_u6]
    refine ExecLe.pop_same (T := 3) (s := r.flatMap ic) rfl ?_
    rw [srp_u6]; exact em
  | sep =>
    refine ExecLe.pop_cons (b := false) (s := false :: r.flatMap ic) rfl ?_
    simp only [Bool.false_eq_true, ite_false, srp_u6]
    refine ExecLe.pop_same (T := 3) (s := r.flatMap ic) rfl ?_
    rw [srp_u6]; exact em
  | neg =>
    refine ExecLe.pop_cons (b := true) (s := true :: r.flatMap ic) rfl ?_
    simp only [ite_true, srp_u6]
    refine ExecLe.pop_cons (T := 3) (b := true) (s := r.flatMap ic) rfl ?_
    simp only [ite_true, srp_u6]; exact em

theorem ptp_ex_selB_pos (Y : Cmd) (i rb c p ac k x : Str) (r : List SatSym) (E : List SatSym)
    {res : Res} {T : ℕ} (hY : ExecLe Y (srp_st (rv E) i rb c p (r.flatMap ic) ac k x) res T) :
    ExecLe (ptp_selB Y) (srp_st (rv E) i rb c p ((pos :: r).flatMap ic) ac k x) res (T + 2) := by
  refine ExecLe.pop_cons (b := true) (s := false :: r.flatMap ic) rfl ?_
  simp only [ite_true, srp_u6]
  refine ExecLe.pop_cons (b := false) (s := r.flatMap ic) rfl ?_
  simp only [Bool.false_eq_true, ite_false, srp_u6]
  exact hY

theorem ptp_ex_sel (i rb c p ac k x : Str) : ∀ (r : List SatSym) (cc : ℕ) (E : List SatSym),
    ExecLe (ptp_sel cc) (srp_st (rv E) i rb c p (r.flatMap ic) ac k x)
      (.norm (srp_st (rv (E ++ selP cc r)) i rb c p [] ac k x)) (8 * r.length + 8 * cc + 10)
  | [], cc, E => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by cases cc <;> simp [selP]) (by omega)
  | s :: r, cc, E => by
    by_cases hs : s = pos
    · subst hs
      rcases cc with _ | cc
      · have h1 := srp_ex_em i rb c p (r.flatMap ic) ac k x E [pos]
        have h2 := ptp_ex_zall i rb c p ac k x r (E ++ [pos])
        have hY : ExecLe (ptp_selY 0) (srp_st (rv E) i rb c p (r.flatMap ic) ac k x)
            (.brk (srp_st (rv (E ++ [pos] ++ r.map (fun _ => zero))) i rb c p [] ac k x))
            (3 + (5 * r.length + 2) + 1) :=
          (h1.seq_norm (h2.seq_norm (ExecLe.brk _))).cast rfl (by simp; omega)
        refine (ExecLe.loop_brk (ptp_ex_selB_pos _ i rb c p ac k x r E hY)).cast ?_ ?_
        · simp [selP]
        · simp; omega
      · have h1 := srp_ex_em i rb c p (r.flatMap ic) ac k x E [zero]
        have h2 := ptp_ex_sel i rb c p ac k x r cc (E ++ [zero])
        have hY : ExecLe (ptp_selY (cc + 1)) (srp_st (rv E) i rb c p (r.flatMap ic) ac k x)
            (.brk (srp_st (rv (E ++ [zero] ++ selP cc r)) i rb c p [] ac k x))
            (3 + (8 * r.length + 8 * cc + 10) + 1) :=
          (h1.seq_norm (h2.seq_norm (ExecLe.brk _))).cast rfl (by simp; omega)
        refine (ExecLe.loop_brk (ptp_ex_selB_pos _ i rb c p ac k x r E hY)).cast ?_ ?_
        · simp [selP]
        · simp; omega
    · have hb := ptp_ex_selB_np (ptp_selY cc) i rb c p ac k x s hs r E
      have ih := ptp_ex_sel i rb c p ac k x r cc (E ++ [zero])
      have e : selP cc (s :: r) = zero :: selP cc r := by
        cases s <;> cases cc <;> first | exact absurd rfl hs | rfl
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp [e]

/-! ## Reading one row -/

def ptp_p2 (a b : Bool) : Cmd := .seq (.push 2 a) (.push 2 b)

def ptp_rdR : Cmd :=
  .loop (.pop 1 .brk (.pop 1 .brk .brk (ptp_p2 false true))
    (.pop 1 .brk (ptp_p2 true false) (ptp_p2 true true)))

theorem ptp_ex_rdR (o c p d ac k x : Str) : ∀ (r : List SatSym) (rest rb : Str), sep ∉ r →
    ExecLe ptp_rdR (srp_st o ((r ++ [sep]).flatMap ic ++ rest) rb c p d ac k x)
      (.norm (srp_st o rest (rv r ++ rb) c p d ac k x)) (5 * r.length + 4)
  | [], rest, rb, _ => by
    have h : ExecLe (.pop 1 .brk (.pop 1 .brk .brk (ptp_p2 false true))
        (.pop 1 .brk (ptp_p2 true false) (ptp_p2 true true)))
        (srp_st o (([] ++ [sep]).flatMap ic ++ rest) rb c p d ac k x)
        (.brk (srp_st o rest rb c p d ac k x)) 3 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest) (by simp [ic]) ?_
      simp only [Bool.false_eq_true, ite_false, srp_u1]
      refine ExecLe.pop_cons (b := false) (s := rest) rfl ?_
      simp only [Bool.false_eq_true, ite_false, srp_u1]
      exact ExecLe.brk _
    exact (ExecLe.loop_brk h).cast (by simp) (by simp)
  | s :: r, rest, rb, hs => by
    have hs' : s ≠ sep := fun e => hs (e ▸ List.mem_cons_self)
    have hr : sep ∉ r := fun e => hs (List.mem_cons_of_mem _ e)
    set R := (r ++ [sep]).flatMap ic ++ rest
    have hb : ExecLe (.pop 1 .brk (.pop 1 .brk .brk (ptp_p2 false true))
        (.pop 1 .brk (ptp_p2 true false) (ptp_p2 true true)))
        (srp_st o ((s :: r ++ [sep]).flatMap ic ++ rest) rb c p d ac k x)
        (.norm (srp_st o R ((ic s).reverse ++ rb) c p d ac k x)) 4 := by
      have pp : ∀ a b : Bool, ExecLe (ptp_p2 a b) (srp_st o R rb c p d ac k x)
          (.norm (srp_st o R (b :: a :: rb) c p d ac k x)) 2 := fun a b =>
        ((ExecLe.push 2 a _).seq_norm (ExecLe.push 2 b _)).cast (by simp) le_rfl
      cases s with
      | sep => exact absurd rfl hs'
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: R) (by simp [ic, R]) ?_
        simp only [Bool.false_eq_true, ite_false, srp_u1]
        refine ExecLe.pop_cons (T := 2) (b := true) (s := R) rfl ?_
        simp only [ite_true, srp_u1]
        exact (pp false true).cast (by simp [ic]) le_rfl
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: R) (by simp [ic, R]) ?_
        simp only [ite_true, srp_u1]
        refine ExecLe.pop_cons (T := 2) (b := false) (s := R) rfl ?_
        simp only [Bool.false_eq_true, ite_false, srp_u1]
        exact (pp true false).cast (by simp [ic]) le_rfl
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: R) (by simp [ic, R]) ?_
        simp only [ite_true, srp_u1]
        refine ExecLe.pop_cons (T := 2) (b := true) (s := R) rfl ?_
        simp only [ite_true, srp_u1]
        exact (pp true true).cast (by simp [ic]) le_rfl
    have ih := ptp_ex_rdR o c p d ac k x r rest ((ic s).reverse ++ rb) hr
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [rv]

end Pnp.Karp.PartTri
