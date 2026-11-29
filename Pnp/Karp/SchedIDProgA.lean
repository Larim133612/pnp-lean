import Pnp.Karp.SchedID
import Pnp.Karp.SeqRDProg

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES: the reduction program, part A

* `sdp_rd a b`: read one row from stack `a` (the code of rows), pushing the reversed code of
  each symbol onto stack `b` (so `rv E ↦ rv (E ++ r)`), consuming the separator;
* `sdp_L`: for each remaining row `r` of stack `1`, print `r # dv #` (`dv` held on stack `2`
  as `rv dv`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.SchedID

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD

/-! ## Reading one row with its symbols -/

def sdp_rd (a b : ℕ) : Cmd :=
  .loop (.pop a .brk (.pop a .brk .brk (pushList b (rv [zero])))
    (.pop a .brk (pushList b (rv [pos])) (pushList b (rv [neg]))))

theorem sdp_ex_rd_nil (a b : ℕ) (σ : ℕ → Str) (h : σ a = []) :
    ExecLe (sdp_rd a b) σ (.norm σ) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast rfl (by simp)

theorem sdp_ex_rd {a b : ℕ} (hab : a ≠ b) : ∀ (r : List SatSym) (rest : Str) (σ : ℕ → Str),
    sep ∉ r → σ a = (r ++ [sep]).flatMap ic ++ rest →
    ExecLe (sdp_rd a b) σ (.norm (update (update σ a rest) b (rv r ++ σ b)))
      (6 * r.length + 4)
  | [], rest, σ, _, h => by
    have h' : σ a = false :: false :: rest := by simpa [ic] using h
    have hb : ExecLe (.pop a .brk (.pop a .brk .brk (pushList b (rv [zero])))
        (.pop a .brk (pushList b (rv [pos])) (pushList b (rv [neg])))) σ
        (.brk (update σ a rest)) 3 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest) h' ?_
      simp only [Bool.false_eq_true, ite_false]
      refine ExecLe.pop_cons (b := false) (s := rest) (by simp) ?_
      simp only [Bool.false_eq_true, ite_false, update_idem]
      exact ExecLe.brk _
    refine (ExecLe.loop_brk hb).cast ?_ (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | s :: r, rest, σ, hs, h => by
    have hs' : s ≠ sep := fun e => hs (e ▸ List.mem_cons_self)
    have hr : sep ∉ r := fun e => hs (List.mem_cons_of_mem _ e)
    have hpl : ∀ (σ' : ℕ → Str) (t : SatSym), ExecLe (pushList b (rv [t])) σ'
        (.norm (update σ' b (rv [t] ++ σ' b))) 3 := fun σ' t =>
      (ExecLe.of (exec_pushList b _ _)).cast rfl (by cases t <;> simp [rv, ic])
    have h1 : ExecLe (.pop a .brk (.pop a .brk .brk (pushList b (rv [zero])))
        (.pop a .brk (pushList b (rv [pos])) (pushList b (rv [neg])))) σ
        (.norm (update (update σ a ((r ++ [sep]).flatMap ic ++ rest)) b (rv [s] ++ σ b))) 5 := by
      cases s with
      | sep => exact absurd rfl hs'
      | zero =>
        have h' : σ a = false :: true :: ((r ++ [sep]).flatMap ic ++ rest) := by
          rw [h]; simp [ic]
        refine ExecLe.pop_cons h' ?_
        refine ExecLe.pop_cons (b := true) (s := (r ++ [sep]).flatMap ic ++ rest) (by simp) ?_
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact (hpl _ zero).cast (by congr 1; simp [update_idem, update_of_ne hab.symm]) (by omega)
      | pos =>
        have h' : σ a = true :: false :: ((r ++ [sep]).flatMap ic ++ rest) := by
          rw [h]; simp [ic]
        refine ExecLe.pop_cons h' ?_
        refine ExecLe.pop_cons (b := false) (s := (r ++ [sep]).flatMap ic ++ rest) (by simp) ?_
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact (hpl _ pos).cast (by congr 1; simp [update_idem, update_of_ne hab.symm]) (by omega)
      | neg =>
        have h' : σ a = true :: true :: ((r ++ [sep]).flatMap ic ++ rest) := by
          rw [h]; simp [ic]
        refine ExecLe.pop_cons h' ?_
        refine ExecLe.pop_cons (b := true) (s := (r ++ [sep]).flatMap ic ++ rest) (by simp) ?_
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact (hpl _ neg).cast (by congr 1; simp [update_idem, update_of_ne hab.symm]) (by omega)
    have ih := sdp_ex_rd hab r rest
      (update (update σ a ((r ++ [sep]).flatMap ic ++ rest)) b (rv [s] ++ σ b)) hr
      (by rw [update_of_ne hab, update_self])
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]
    have e : rv (s :: r) = rv r ++ rv [s] := by
      rw [show s :: r = [s] ++ r from rfl, rv_append]
    split_ifs <;> simp_all

/-! ## The task loop -/

/-- The printed task rows `r # dv #`. -/
def sdp_T (dv : List SatSym) (tasks : List (List SatSym)) : List SatSym :=
  tasks.flatMap fun r => r ++ [sep] ++ dv ++ [sep]

def sdp_B : Cmd :=
  .seq (sdp_rd 1 0) (.seq (pushList 0 (rv [sep])) (.seq (copyVia 2 0 3) (pushList 0 (rv [sep]))))

def sdp_L : Cmd := .loop (tpp_pk 1 sdp_B)

theorem sdp_ex_L (Z : ℕ) (dv : List SatSym) (hdv : dv.length ≤ Z) :
    ∀ (tasks : List (List SatSym)) (E : List SatSym), (∀ r ∈ tasks, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe sdp_L (srp_st (rv E) (fpup_code tasks) (rv dv) [] [] [] [] [] [])
      (.norm (srp_st (rv (E ++ sdp_T dv tasks)) [] (rv dv) [] [] [] [] [] []))
      ((tasks.length + 1) * (20 * Z + 30))
  | [], E, _ => by
    have h2 : ExecLe (tpp_pk 1 sdp_B) (srp_st (rv E) (fpup_code []) (rv dv) [] [] [] [] [] [])
        (.brk (srp_st (rv E) (fpup_code []) (rv dv) [] [] [] [] [] [])) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk h2).cast ?_ (by simp)
    simp [fpup_code, sdp_T]
  | r :: t, E, hr => by
    have hr1 := hr r List.mem_cons_self
    obtain ⟨b, M', hbm⟩ : ∃ b M', fpup_code (r :: t) = b :: M' := by
      rw [fpup_code_cons]
      rcases r with _ | ⟨s, r⟩
      · exact ⟨_, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have q1 := sdp_ex_rd (a := 1) (b := 0) (by decide) r (fpup_code t)
      (srp_st (rv E) (fpup_code (r :: t)) (rv dv) [] [] [] [] [] []) hr1.1
      (by rw [srp_st1, fpup_code_cons])
    rw [srp_u1, srp_u0, srp_st0, ← rv_append] at q1
    have q2 := srp_ex_em (fpup_code t) (rv dv) [] [] [] [] [] [] (E ++ r) [sep]
    have q3 := srp_ex_cp (rv (E ++ r ++ [sep])) (fpup_code t) (rv dv) [] [] [] [] [] []
      (a := 2) (b := 0) (by decide) (by decide) (by decide)
    simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at q3
    have q4 := srp_ex_em (fpup_code t) (rv dv) [] [] [] [] [] [] (E ++ r ++ [sep] ++ dv) [sep]
    have hB := tpp_ex_pk (srp_st (rv E) (fpup_code (r :: t)) (rv dv) [] [] [] [] [] [])
      (k := 1) (c := sdp_B) hbm (q1.seq_norm (q2.seq_norm (q3.seq_norm q4)))
    have ih := sdp_ex_L Z dv hdv t (E ++ r ++ [sep] ++ dv ++ [sep])
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm hB ih).cast ?_ ?_
    · simp [sdp_T, List.append_assoc]
    · have := hr1.2
      have hl : (rv dv).length = 2 * dv.length := by
        simp only [rv, List.length_reverse, length_flatMap_ic]
      rw [hl]
      simp only [List.length_cons, List.length_singleton, List.length_nil]
      nlinarith

end Pnp.Karp.SchedID
