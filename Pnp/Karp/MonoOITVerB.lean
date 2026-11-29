import Pnp.Karp.MonoOITVer
import Pnp.Karp.OneInThreeVerB

/-!
# MONOTONE ONE-IN-THREE 3SAT is in NP: the evaluation loop

`mov_loop` is `oiv_loop` (`Pnp/Karp/OneInThreeVerB.lean`) except that a `neg` pushes four marks
(instead of one) on the literal counter stack `8`, so that the separator check `oiv_sepC`
(exactly one true literal, counter `3`) also rejects clauses containing `neg`.  `mov_run` is
what it computes.
-/

namespace Pnp.Karp.MonoOIT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.OneInThree

/-- What `mov_loop` computes (`Y`: unused certificate bits, `U`: used ones, reversed). -/
def mov_run : List SatSym → Str → Str → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | sep :: w, Y, U, k, m => (k == 1 && m == 3) && mov_run w (U.reverse ++ Y) [] 0 0
  | zero :: w, [], U, k, m => mov_run w [] U k m
  | zero :: w, b :: Y, U, k, m => mov_run w Y (b :: U) k m
  | pos :: w, [], U, k, m => mov_run w [] U k (m + 1)
  | pos :: w, b :: Y, U, k, m => mov_run w Y (b :: U) (if b then k + 1 else k) (m + 1)
  | neg :: w, [], U, k, m => mov_run w [] U (k + 1) (m + 4)
  | neg :: w, b :: Y, U, k, m => mov_run w Y (b :: U) (if b then k else k + 1) (m + 4)

/-- `mov_run` agrees with `mov_ev` (with `a j = y_j`, `y = U.reverse ++ Y`). -/
theorem mov_run_eq (y : Str) : ∀ (w : List SatSym) (Y U : Str) (k m j : ℕ),
    U.reverse ++ Y = y → U.length ≤ j → (Y ≠ [] → U.length = j) →
    mov_run w Y U k m = mov_ev (fun i => y.getD i false) w j k m
  | [], _, _, _, _, _, _, _, _ => rfl
  | sep :: w, Y, U, k, m, j, hy, _, _ => by
    simp only [mov_run, mov_ev]
    rw [mov_run_eq y w _ [] 0 0 0 (by simpa using hy) (by simp) (by simp)]
  | zero :: w, [], U, k, m, j, hy, hj, _ => by
    simp only [mov_run, mov_ev]
    exact mov_run_eq y w [] U k m (j + 1) hy (by omega) (by simp)
  | zero :: w, b :: Y, U, k, m, j, hy, _, hj => by
    have hj := hj (by simp)
    simp only [mov_run, mov_ev]
    exact mov_run_eq y w Y (b :: U) k m (j + 1) (by simpa using hy) (by simp; omega)
      (fun _ => by simp; omega)
  | pos :: w, [], U, k, m, j, hy, hj, _ => by
    have hd : y.getD j false = false := by
      rw [← hy]; simp only [List.append_nil]
      exact List.getD_eq_default _ _ (by simpa using hj)
    simp only [mov_run, mov_ev, hd, Bool.false_eq_true, if_false]
    exact mov_run_eq y w [] U k (m + 1) (j + 1) hy (by omega) (by simp)
  | pos :: w, b :: Y, U, k, m, j, hy, _, hj => by
    have hj := hj (by simp)
    have hd : y.getD j false = b := by
      rw [← hy, ← hj, ← List.length_reverse]
      simp [List.getD_eq_getElem?_getD]
    simp only [mov_run, mov_ev, hd]
    exact mov_run_eq y w Y (b :: U) _ _ (j + 1) (by simpa using hy) (by simp; omega)
      (fun _ => by simp; omega)
  | neg :: w, [], U, k, m, j, hy, hj, _ => by
    have hd : y.getD j false = false := by
      rw [← hy]; simp only [List.append_nil]
      exact List.getD_eq_default _ _ (by simpa using hj)
    simp only [mov_run, mov_ev, hd, Bool.false_eq_true, if_false]
    exact mov_run_eq y w [] U (k + 1) (m + 4) (j + 1) hy (by omega) (by simp)
  | neg :: w, b :: Y, U, k, m, j, hy, _, hj => by
    have hj := hj (by simp)
    have hd : y.getD j false = b := by
      rw [← hy, ← hj, ← List.length_reverse]
      simp [List.getD_eq_getElem?_getD]
    simp only [mov_run, mov_ev, hd]
    exact mov_run_eq y w Y (b :: U) _ _ (j + 1) (by simpa using hy) (by simp; omega)
      (fun _ => by simp; omega)

/-! ## The loop -/

/-- Loop body of `mov_loop` (reads one 2-bit symbol code from stack `3`). -/
def mov_body : Cmd :=
  .pop 3 (.halt true)
    (.pop 3 (.halt true) oiv_sepC (.pop 0 .skip (.push 5 false) (.push 5 true)))
    (.pop 3 (.halt true)
      (.seq (.push 8 true) (.pop 0 .skip (.push 5 false) (.seq (.push 5 true) (.push 4 true))))
      (.seq (.push 8 true) (.seq (.push 8 true) (.seq (.push 8 true) (.seq (.push 8 true)
        (.pop 0 (.push 4 true) (.seq (.push 5 false) (.push 4 true)) (.push 5 true)))))))

/-- The evaluation loop. -/
def mov_loop : Cmd := .loop mov_body

theorem mov_loopB {σ σ' : ℕ → Str} {r : Res} {T₁ T₂ T : ℕ} (hb : ExecLe mov_body σ (.norm σ') T₁)
    (ih : ExecLe mov_loop σ' r T₂) (hT : T₁ + T₂ ≤ T) : ExecLe mov_loop σ r T :=
  (ExecLe.loop_norm hb ih).cast rfl hT

/-- The four marks pushed on stack `8` by a `neg`. -/
theorem mov_push4 (σ : ℕ → Str) {c : Cmd} {r : Res} {T : ℕ}
    (h : ExecLe c (update σ 8 (true :: true :: true :: true :: σ 8)) r T) :
    ExecLe (.seq (.push 8 true) (.seq (.push 8 true) (.seq (.push 8 true) (.seq (.push 8 true) c))))
      σ r (1 + (1 + (1 + (1 + T)))) := by
  refine ExecLe.seq_norm (ExecLe.push 8 true _) (ExecLe.seq_norm (ExecLe.push 8 true _)
    (ExecLe.seq_norm (ExecLe.push 8 true _) (ExecLe.seq_norm (ExecLe.push 8 true _) ?_)))
  simpa [update_idem] using h

theorem mov_exec_loop (N : ℕ) : ∀ (w : List SatSym) (σ : ℕ → Str) (Y U : Str) (k m : ℕ),
    σ 3 = w.flatMap ic → σ 0 = Y → σ 5 = U → σ 4 = List.replicate k true →
    σ 8 = List.replicate m true → U.length + Y.length ≤ N →
    ExecLe mov_loop σ (.halt (mov_run w Y U k m)) (w.length * (2 * N + 12) + 2)
  | [], σ, Y, U, k, m, h3, _, _, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil h3 (ExecLe.halt true σ))).cast (by simp [mov_run])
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
      have hb : ExecLe mov_body σ (.norm σ') (2 * U.length + 8 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (hs.cast (by simp only [σ']; ueq) le_rfl))
      have ih := mov_exec_loop N w σ' (U.reverse ++ Y) [] 0 0 (by simp [σ']) (by simp [σ'])
        (by simp [σ']) (by simp [σ']) (by simp [σ']) (by simp; omega)
      exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
    · rw [if_neg hc] at hs
      have hb : ExecLe mov_body σ (.halt false) (2 * U.length + 8 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) hs)
      have hf : (k == 1 && m == 3) = false := by
        cases h1 : (k == 1) <;> cases h2 : (m == 3) <;> simp_all
      exact (ExecLe.loop_halt hb).cast (by simp [mov_run, hf]) (by simp; nlinarith)
  | zero :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = false :: true :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update σ 3 (w.flatMap ic)
      have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_nil (by simp [h0])
            ((ExecLe.skip _).cast (by simp only [σ']; ueq) le_rfl)))
      have ih := mov_exec_loop N w σ' [] U k m (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', h8]) (by simpa using hN)
      exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      let σ' := update (update (update σ 3 (w.flatMap ic)) 0 Y) 5 (b :: U)
      have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + 1 + 1) := by
        refine ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_cons (b := b) (s := Y) (by simp [h0]) ?_))
        cases b
        · exact (ExecLe.push 5 false _).cast (by simp only [σ']; ueq) le_rfl
        · exact (ExecLe.push 5 true _).cast (by simp only [σ']; ueq) le_rfl
      have ih := mov_exec_loop N w σ' Y (b :: U) k m (by simp [σ']) (by simp [σ'])
        (by simp [σ']) (by simp [σ', h4]) (by simp [σ', h8]) (by simp at hN ⊢; omega)
      exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
  | pos :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = true :: false :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)
      have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + (1 + (1 + 1))) :=
        ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _) (ExecLe.pop_nil (by simp [h0])
            (ExecLe.skip _))).cast (by simp only [σ']; ueq) le_rfl))
      have ih := mov_exec_loop N w σ' [] U k (m + 1) (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', h8, List.replicate_succ])
        (by simpa using hN)
      exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      cases b
      · let σ' := update (update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 0 Y) 5
          (false :: U)
        have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + (1 + (1 + 1))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
            (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _)
              (ExecLe.pop_cons (b := false) (s := Y) (by simp [h0])
                (ExecLe.push 5 false _))).cast (by simp only [σ']; ueq) le_rfl))
        have ih := mov_exec_loop N w σ' Y (false :: U) k (m + 1) (by simp [σ']) (by simp [σ'])
          (by simp [σ']) (by simp [σ', h4]) (by simp [σ', h8, List.replicate_succ])
          (by simp at hN ⊢; omega)
        exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
      · let σ' := update (update (update (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) 0 Y)
          5 (true :: U)) 4 (true :: σ 4)
        have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + (1 + (1 + (1 + 1)))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
            (by simp) ((ExecLe.seq_norm (ExecLe.push 8 true _)
              (ExecLe.pop_cons (b := true) (s := Y) (by simp [h0])
                (ExecLe.seq_norm (ExecLe.push 5 true _) (ExecLe.push 4 true _)))).cast
                  (by simp only [σ']; ueq) le_rfl))
        have ih := mov_exec_loop N w σ' Y (true :: U) (k + 1) (m + 1) (by simp [σ'])
          (by simp [σ']) (by simp [σ']) (by simp [σ', h4, List.replicate_succ])
          (by simp [σ', h8, List.replicate_succ]) (by simp at hN ⊢; omega)
        exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
  | neg :: w, σ, Y, U, k, m, h3, h0, h5, h4, h8, hN => by
    have h3' : σ 3 = true :: true :: w.flatMap ic := by simp [h3, ic]
    set σ₀ := update (update σ 3 (true :: w.flatMap ic)) 3 (w.flatMap ic) with hσ₀
    have h80 : σ₀ 8 = σ 8 := by simp [σ₀]
    have h00 : σ₀ 0 = σ 0 := by simp [σ₀]
    cases Y with
    | nil =>
      let σ' := update (update (update σ 3 (w.flatMap ic)) 8 (true :: true :: true :: true :: σ 8)) 4 (true :: σ 4)
      have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) :=
        ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) ((mov_push4 σ₀ (ExecLe.pop_nil (by simp [h00, h0])
            (ExecLe.push 4 true _))).cast (by simp only [σ', σ₀, h80]; ueq) le_rfl))
      have ih := mov_exec_loop N w σ' [] U (k + 1) (m + 4) (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4, List.replicate_succ])
        (by simp [σ', h8, List.replicate_succ]) (by simpa using hN)
      exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      cases b
      · let σ' := update (update (update (update (update σ 3 (w.flatMap ic)) 8
          (true :: true :: true :: true :: σ 8)) 0 Y) 5 (false :: U)) 4 (true :: σ 4)
        have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
            (by simp) ((mov_push4 σ₀ (ExecLe.pop_cons (b := false) (s := Y) (by simp [h00, h0])
                (ExecLe.seq_norm (ExecLe.push 5 false _) (ExecLe.push 4 true _)))).cast
                  (by simp only [σ', σ₀, h80]; ueq) le_rfl))
        have ih := mov_exec_loop N w σ' Y (false :: U) (k + 1) (m + 4) (by simp [σ'])
          (by simp [σ']) (by simp [σ']) (by simp [σ', h4, List.replicate_succ])
          (by simp [σ', h8, List.replicate_succ]) (by simp at hN ⊢; omega)
        exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)
      · let σ' := update (update (update (update σ 3 (w.flatMap ic)) 8
          (true :: true :: true :: true :: σ 8)) 0 Y) 5 (true :: U)
        have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
            (by simp) ((mov_push4 σ₀ (ExecLe.pop_cons (b := true) (s := Y) (by simp [h00, h0])
                (ExecLe.push 5 true _))).cast (by simp only [σ', σ₀, h80]; ueq) le_rfl))
        have ih := mov_exec_loop N w σ' Y (true :: U) k (m + 4) (by simp [σ']) (by simp [σ'])
          (by simp [σ']) (by simp [σ', h4]) (by simp [σ', h8, List.replicate_succ])
          (by simp at hN ⊢; omega)
        exact mov_loopB hb (ih.cast (by simp [mov_run]) le_rfl) (by simp; nlinarith)

end Pnp.Karp.MonoOIT
