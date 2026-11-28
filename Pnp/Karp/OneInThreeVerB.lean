import Pnp.Karp.OneInThreeVer

/-!
# ONE-IN-THREE 3SAT is in NP: the evaluation loop

`oiv_loop` scans the internal code of the formula on stack `3` with the certificate bits on
stack `0` (used bits are moved to stack `5`, as in `phaseC` of `Pnp/CookLevin/SAT.lean`),
counting in unary the true literals of the current clause on stack `4` and all its literals on
stack `8`.  At a `sep` (`oiv_sepC`) it halts `false` unless the counts are `1` and `3`, and
otherwise empties the counters and restores the certificate.  `oiv_run` is what it computes.
-/

namespace Pnp.Karp.OneInThree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-- What `oiv_loop` computes (`Y`: unused certificate bits, `U`: used ones, reversed). -/
def oiv_run : List SatSym → Str → Str → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | sep :: w, Y, U, k, m => (k == 1 && m == 3) && oiv_run w (U.reverse ++ Y) [] 0 0
  | zero :: w, [], U, k, m => oiv_run w [] U k m
  | zero :: w, b :: Y, U, k, m => oiv_run w Y (b :: U) k m
  | pos :: w, [], U, k, m => oiv_run w [] U k (m + 1)
  | pos :: w, b :: Y, U, k, m => oiv_run w Y (b :: U) (if b then k + 1 else k) (m + 1)
  | neg :: w, [], U, k, m => oiv_run w [] U (k + 1) (m + 1)
  | neg :: w, b :: Y, U, k, m => oiv_run w Y (b :: U) (if b then k else k + 1) (m + 1)

/-- `oiv_run` agrees with `oiv_ev` (with `a j = y_j`, `y = U.reverse ++ Y`). -/
theorem oiv_run_eq (y : Str) : ∀ (w : List SatSym) (Y U : Str) (k m j : ℕ),
    U.reverse ++ Y = y → U.length ≤ j → (Y ≠ [] → U.length = j) →
    oiv_run w Y U k m = oiv_ev (fun i => y.getD i false) w j k m
  | [], _, _, _, _, _, _, _, _ => rfl
  | sep :: w, Y, U, k, m, j, hy, _, _ => by
    simp only [oiv_run, oiv_ev]
    rw [oiv_run_eq y w _ [] 0 0 0 (by simpa using hy) (by simp) (by simp)]
  | zero :: w, [], U, k, m, j, hy, hj, _ => by
    simp only [oiv_run, oiv_ev]
    exact oiv_run_eq y w [] U k m (j + 1) hy (by omega) (by simp)
  | zero :: w, b :: Y, U, k, m, j, hy, _, hj => by
    have hj := hj (by simp)
    simp only [oiv_run, oiv_ev]
    exact oiv_run_eq y w Y (b :: U) k m (j + 1) (by simpa using hy) (by simp; omega)
      (fun _ => by simp; omega)
  | pos :: w, [], U, k, m, j, hy, hj, _ => by
    have hd : y.getD j false = false := by
      rw [← hy]; simp only [List.append_nil]
      exact List.getD_eq_default _ _ (by simpa using hj)
    simp only [oiv_run, oiv_ev, hd, Bool.false_eq_true, if_false]
    exact oiv_run_eq y w [] U k (m + 1) (j + 1) hy (by omega) (by simp)
  | pos :: w, b :: Y, U, k, m, j, hy, _, hj => by
    have hj := hj (by simp)
    have hd : y.getD j false = b := by
      rw [← hy, ← hj, ← List.length_reverse]
      simp [List.getD_eq_getElem?_getD]
    simp only [oiv_run, oiv_ev, hd]
    exact oiv_run_eq y w Y (b :: U) _ _ (j + 1) (by simpa using hy) (by simp; omega)
      (fun _ => by simp; omega)
  | neg :: w, [], U, k, m, j, hy, hj, _ => by
    have hd : y.getD j false = false := by
      rw [← hy]; simp only [List.append_nil]
      exact List.getD_eq_default _ _ (by simpa using hj)
    simp only [oiv_run, oiv_ev, hd, Bool.false_eq_true, if_false]
    exact oiv_run_eq y w [] U (k + 1) (m + 1) (j + 1) hy (by omega) (by simp)
  | neg :: w, b :: Y, U, k, m, j, hy, _, hj => by
    have hj := hj (by simp)
    have hd : y.getD j false = b := by
      rw [← hy, ← hj, ← List.length_reverse]
      simp [List.getD_eq_getElem?_getD]
    simp only [oiv_run, oiv_ev, hd]
    exact oiv_run_eq y w Y (b :: U) _ _ (j + 1) (by simpa using hy) (by simp; omega)
      (fun _ => by simp; omega)

/-! ## The separator check -/

/-- Last step of the count-`3` check of stack `8`, then restore the certificate. -/
def oiv_q3 : Cmd := .pop 8 (move 5 0) (.halt false) (.halt false)
def oiv_q2 : Cmd := .pop 8 (.halt false) oiv_q3 oiv_q3
def oiv_q1 : Cmd := .pop 8 (.halt false) oiv_q2 oiv_q2
def oiv_q0 : Cmd := .pop 8 (.halt false) oiv_q1 oiv_q1
def oiv_p1 : Cmd := .pop 4 oiv_q0 (.halt false) (.halt false)
/-- At a separator: stack `4` must hold one mark, stack `8` three. -/
def oiv_sepC : Cmd := .pop 4 (.halt false) oiv_p1 oiv_p1

theorem oiv_exec_q (σ : ℕ → Str) (m : ℕ) (U : Str) (h8 : σ 8 = List.replicate m true)
    (h5 : σ 5 = U) :
    ExecLe oiv_q0 σ (if m = 3 then .norm (update (update (update σ 8 []) 5 []) 0
      (U.reverse ++ σ 0)) else .halt false) (2 * U.length + 6) := by
  match m, h8 with
  | 0, h8 => exact (ExecLe.pop_nil h8 (ExecLe.halt false _)).cast (by simp) (by omega)
  | 1, h8 => exact (ExecLe.pop_same (b := true) (s := []) h8 (ExecLe.pop_nil (by simp)
      (ExecLe.halt false _))).cast (by simp) (by omega)
  | 2, h8 => exact (ExecLe.pop_same (b := true) (s := [true]) h8 (ExecLe.pop_same (b := true) (s := []) (by simp)
      (ExecLe.pop_nil (by simp) (ExecLe.halt false _)))).cast (by simp) (by omega)
  | 3, h8 =>
    exact (ExecLe.pop_same (b := true) (s := [true, true]) h8 (ExecLe.pop_same (b := true) (s := [true]) (by simp)
      (ExecLe.pop_same (b := true) (s := []) (by simp) (ExecLe.pop_nil (by simp)
        (ExecLe.of (exec_move (a := 5) (b := 0) (by decide) U _ (by simp [h5]))))))).cast
      (by simp only [if_true]; ueq) (by omega)
  | m + 4, h8 =>
    have h' : σ 8 = true :: true :: true :: true :: List.replicate m true := by
      rw [h8]; simp [List.replicate_succ]
    exact (ExecLe.pop_same (b := true) h' (ExecLe.pop_same (b := true) (s := true :: true :: List.replicate m true)
      (by simp) (ExecLe.pop_same (b := true) (s := true :: List.replicate m true) (by simp)
      (ExecLe.pop_cons (b := true) (s := List.replicate m true) (by simp)
      (by simp only [if_true]; exact ExecLe.halt false _))))).cast
      (by rw [if_neg (by omega)]) (by omega)

theorem oiv_exec_sepC (σ : ℕ → Str) (k m : ℕ) (U : Str) (h4 : σ 4 = List.replicate k true)
    (h8 : σ 8 = List.replicate m true) (h5 : σ 5 = U) :
    ExecLe oiv_sepC σ (if k = 1 ∧ m = 3 then .norm (update (update (update (update σ 4 []) 8 [])
      5 []) 0 (U.reverse ++ σ 0)) else .halt false) (2 * U.length + 8) := by
  match k, h4 with
  | 0, h4 => exact (ExecLe.pop_nil h4 (ExecLe.halt false _)).cast (by simp) (by omega)
  | 1, h4 =>
    have hq := oiv_exec_q (update σ 4 []) m U (by simp [h8]) (by simp [h5])
    refine (ExecLe.pop_same (b := true) (s := []) h4 (ExecLe.pop_nil (cf := .halt false) (ct := .halt false) (by simp) hq)).cast ?_ (by omega)
    by_cases hm : m = 3
    · simp [hm]
    · simp [hm]
  | k + 2, h4 =>
    have h' : σ 4 = true :: true :: List.replicate k true := by
      rw [h4]; simp [List.replicate_succ]
    exact (ExecLe.pop_same (b := true) h' (ExecLe.pop_cons (b := true) (s := List.replicate k true) (by simp)
      (by simp only [if_true]; exact ExecLe.halt false _))).cast (by simp) (by omega)

/-! ## The loop -/

/-- Loop body of `oiv_loop` (reads one 2-bit symbol code from stack `3`). -/
def oiv_body : Cmd :=
  .pop 3 (.halt true)
    (.pop 3 (.halt true) oiv_sepC (.pop 0 .skip (.push 5 false) (.push 5 true)))
    (.pop 3 (.halt true)
      (.seq (.push 8 true) (.pop 0 .skip (.push 5 false) (.seq (.push 5 true) (.push 4 true))))
      (.seq (.push 8 true)
        (.pop 0 (.push 4 true) (.seq (.push 5 false) (.push 4 true)) (.push 5 true))))

/-- The evaluation loop. -/
def oiv_loop : Cmd := .loop oiv_body

theorem oiv_loopB {σ σ' : ℕ → Str} {r : Res} {T₁ T₂ T : ℕ} (hb : ExecLe oiv_body σ (.norm σ') T₁)
    (ih : ExecLe oiv_loop σ' r T₂) (hT : T₁ + T₂ ≤ T) : ExecLe oiv_loop σ r T :=
  (ExecLe.loop_norm hb ih).cast rfl hT

theorem oiv_exec_loop (N : ℕ) : ∀ (w : List SatSym) (σ : ℕ → Str) (Y U : Str) (k m : ℕ),
    σ 3 = w.flatMap ic → σ 0 = Y → σ 5 = U → σ 4 = List.replicate k true →
    σ 8 = List.replicate m true → U.length + Y.length ≤ N →
    ExecLe oiv_loop σ (.halt (oiv_run w Y U k m)) (w.length * (2 * N + 12) + 2)
  | [], σ, Y, U, k, m, h3, _, _, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil h3 (ExecLe.halt true σ))).cast (by simp [oiv_run])
      (by simp)
  | sep :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = false :: false :: w.flatMap ic := by simp [h3, ic]
    have hs := oiv_exec_sepC (update (update σ 3 (false :: w.flatMap ic)) 3 (w.flatMap ic)) k m U
      (by simp [h4]) (by simp [h8]) (by simp [h5])
    by_cases hc : k = 1 ∧ m = 3
    · rw [if_pos hc] at hs
      obtain ⟨rfl, rfl⟩ := hc
      let σ' := update (update (update (update (update σ 3 (w.flatMap ic)) 4 []) 8 []) 5 []) 0
        (U.reverse ++ Y)
      have hb : ExecLe oiv_body σ (.norm σ') (2 * U.length + 8 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (hs.cast (by simp only [σ']; ueq) le_rfl))
      have ih := oiv_exec_loop N w σ' (U.reverse ++ Y) [] 0 0 (by simp [σ']) (by simp [σ'])
        (by simp [σ']) (by simp [σ']) (by simp [σ']) (by simp; omega)
      exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
    · rw [if_neg hc] at hs
      have hb : ExecLe oiv_body σ (.halt false) (2 * U.length + 8 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) hs)
      have hf : (k == 1 && m == 3) = false := by
        cases h1 : (k == 1) <;> cases h2 : (m == 3) <;> simp_all
      exact (ExecLe.loop_halt hb).cast (by simp [oiv_run, hf]) (by simp; nlinarith)
  | zero :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = false :: true :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update σ 3 (w.flatMap ic)
      have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_nil (by simp [h0])
            ((ExecLe.skip _).cast (by simp only [σ']; ueq) le_rfl)))
      have ih := oiv_exec_loop N w σ' [] U k m (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', h8]) (by simpa using hN)
      exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      let σ' := update (update (update σ 3 (w.flatMap ic)) 0 Y) 5 (b :: U)
      have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + 1 + 1) := by
        refine ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_cons (b := b) (s := Y) (by simp [h0]) ?_))
        cases b
        · exact (ExecLe.push 5 false _).cast (by simp only [σ']; ueq) le_rfl
        · exact (ExecLe.push 5 true _).cast (by simp only [σ']; ueq) le_rfl
      have ih := oiv_exec_loop N w σ' Y (b :: U) k m (by simp [σ']) (by simp [σ'])
        (by simp [σ']) (by simp [σ', h4]) (by simp [σ', h8]) (by simp at hN ⊢; omega)
      exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
  | pos :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = true :: false :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)
      have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + (1 + (1 + 1))) :=
        ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _) (ExecLe.pop_nil (by simp [h0])
            (ExecLe.skip _))).cast (by simp only [σ']; ueq) le_rfl))
      have ih := oiv_exec_loop N w σ' [] U k (m + 1) (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', h8, List.replicate_succ])
        (by simpa using hN)
      exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      cases b
      · let σ' := update (update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 0 Y) 5
          (false :: U)
        have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + (1 + (1 + 1))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
            (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _)
              (ExecLe.pop_cons (b := false) (s := Y) (by simp [h0])
                (ExecLe.push 5 false _))).cast (by simp only [σ']; ueq) le_rfl))
        have ih := oiv_exec_loop N w σ' Y (false :: U) k (m + 1) (by simp [σ']) (by simp [σ'])
          (by simp [σ']) (by simp [σ', h4]) (by simp [σ', h8, List.replicate_succ])
          (by simp at hN ⊢; omega)
        exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
      · let σ' := update (update (update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 0 Y)
          5 (true :: U)) 4 (true :: σ 4)
        have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + (1 + (1 + (1 + 1)))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
            (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _)
              (ExecLe.pop_cons (b := true) (s := Y) (by simp [h0])
                (ExecLe.seq_norm (ExecLe.push 5 true _) (ExecLe.push 4 true _)))).cast
                  (by simp only [σ']; ueq) le_rfl))
        have ih := oiv_exec_loop N w σ' Y (true :: U) (k + 1) (m + 1) (by simp [σ'])
          (by simp [σ']) (by simp [σ']) (by simp [σ', h4, List.replicate_succ])
          (by simp [σ', h8, List.replicate_succ]) (by simp at hN ⊢; omega)
        exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
  | neg :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = true :: true :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 4 (true :: σ 4)
      have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + (1 + (1 + 1))) :=
        ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _) (ExecLe.pop_nil (by simp [h0])
            (ExecLe.push 4 true _))).cast (by simp only [σ']; ueq) le_rfl))
      have ih := oiv_exec_loop N w σ' [] U (k + 1) (m + 1) (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4, List.replicate_succ])
        (by simp [σ', h8, List.replicate_succ]) (by simpa using hN)
      exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      cases b
      · let σ' := update (update (update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 0 Y)
          5 (false :: U)) 4 (true :: σ 4)
        have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + (1 + (1 + (1 + 1)))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
            (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _)
              (ExecLe.pop_cons (b := false) (s := Y) (by simp [h0])
                (ExecLe.seq_norm (ExecLe.push 5 false _) (ExecLe.push 4 true _)))).cast
                  (by simp only [σ']; ueq) le_rfl))
        have ih := oiv_exec_loop N w σ' Y (false :: U) (k + 1) (m + 1) (by simp [σ'])
          (by simp [σ']) (by simp [σ']) (by simp [σ', h4, List.replicate_succ])
          (by simp [σ', h8, List.replicate_succ]) (by simp at hN ⊢; omega)
        exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)
      · let σ' := update (update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 0 Y) 5
          (true :: U)
        have hb : ExecLe oiv_body σ (.norm σ') (1 + 1 + (1 + (1 + 1))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
            (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _)
              (ExecLe.pop_cons (b := true) (s := Y) (by simp [h0])
                (ExecLe.push 5 true _))).cast (by simp only [σ']; ueq) le_rfl))
        have ih := oiv_exec_loop N w σ' Y (true :: U) k (m + 1) (by simp [σ']) (by simp [σ'])
          (by simp [σ']) (by simp [σ', h4]) (by simp [σ', h8, List.replicate_succ])
          (by simp at hN ⊢; omega)
        exact oiv_loopB hb (ih.cast (by simp [oiv_run]) le_rfl) (by simp; nlinarith)

end Pnp.Karp.OneInThree
