import Pnp.Karp.HitStrVerA

/-!
# HITTING STRING: the row-length loop of the verifier

`hsx_l2` reads the code on stack `6`.  Stack `8` holds the marks left in the current row,
stack `9` the marks used, stack `10` the overflow flag.  A non-`sep` symbol moves a mark from
`8` to `9` (setting the flag if `8` is empty); a `sep` halts `false` unless `8` is empty and
the flag is clear, and then moves the marks of `9` back to `8`.  It computes `hsx_c2`.
-/

namespace Pnp.Karp.HitStr

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.MonoSat

def hsx_step : Cmd := .seq (.pop 8 (mov_set 10) .skip .skip) (.push 9 true)

def hsx_sepC : Cmd :=
  .pop 8 (.pop 10 (move 9 8) (.halt false) (.halt false)) (.halt false) (.halt false)

def hsx_B2 : Cmd :=
  .pop 6 .brk (.pop 6 .brk hsx_sepC hsx_step) (.pop 6 .brk hsx_step hsx_step)

def hsx_l2 : Cmd := .loop hsx_B2

/-- Stacks other than `6, 8, 9, 10` agree. -/
def hsx_Fr (σ σ' : ℕ → Str) : Prop := ∀ j, j ≠ 6 → j ≠ 8 → j ≠ 9 → j ≠ 10 → σ' j = σ j

theorem hsx_ex_step (σ : ℕ → Str) (r k : ℕ) (o : Bool) (h8 : σ 8 = List.replicate r true)
    (h9 : σ 9 = List.replicate k true) (h10 : σ 10 = CookLevin.fl o) :
    ∃ σ1, ExecLe hsx_step σ (.norm σ1) 4 ∧ σ1 6 = σ 6 ∧ σ1 8 = List.replicate (r - 1) true ∧
      σ1 9 = List.replicate (k + 1) true ∧ σ1 10 = CookLevin.fl (o || r == 0) ∧ hsx_Fr σ σ1 := by
  cases r with
  | zero =>
    have p1 : ExecLe (.pop 8 (mov_set 10) .skip .skip) σ (.norm (update σ 10 [true])) 3 :=
      ExecLe.pop_nil (by simpa using h8) (mov_exec_set 10 σ o h10)
    have p2 := ExecLe.push 9 true (update σ 10 [true])
    refine ⟨_, p1.seq_norm p2, by simp, by simp [h8], by simp [h9, List.replicate_succ],
      by simp [CookLevin.fl], fun j a b c d => by simp [c, d]⟩
  | succ r =>
    have p1 : ExecLe (.pop 8 (mov_set 10) .skip .skip) σ
        (.norm (update σ 8 (List.replicate r true))) 2 :=
      ExecLe.pop_same (b := true) (s := List.replicate r true) (by simp [h8, List.replicate_succ])
        (ExecLe.skip _)
    have p2 := ExecLe.push 9 true (update σ 8 (List.replicate r true))
    refine ⟨_, (p1.seq_norm p2).mono (by omega), by simp, by simp, by simp [h9, List.replicate_succ],
      by simp [h10], fun j a b c d => by simp [b, c]⟩

theorem hsx_ex_B2_sym (s : SatSym) (hs : s ≠ sep) (w : List SatSym) (σ : ℕ → Str) (r k : ℕ)
    (o : Bool) (h6 : σ 6 = (s :: w).flatMap ic) (h8 : σ 8 = List.replicate r true)
    (h9 : σ 9 = List.replicate k true) (h10 : σ 10 = CookLevin.fl o) :
    ∃ σ1, ExecLe hsx_B2 σ (.norm σ1) 6 ∧ σ1 6 = w.flatMap ic ∧
      σ1 8 = List.replicate (r - 1) true ∧ σ1 9 = List.replicate (k + 1) true ∧
      σ1 10 = CookLevin.fl (o || r == 0) ∧ hsx_Fr σ σ1 := by
  obtain ⟨σ1, e1, a6, a8, a9, a10, fr⟩ := hsx_ex_step (update σ 6 (w.flatMap ic)) r k o
    (by simp [h8]) (by simp [h9]) (by simp [h10])
  refine ⟨σ1, ?_, by simp [a6], a8, a9, a10, fun j a b c d => by rw [fr j a b c d]; simp [a]⟩
  simp only [List.flatMap_cons] at h6
  cases s
  case sep => exact absurd rfl hs
  all_goals
    simp only [ic, List.cons_append, List.nil_append] at h6
    refine (ExecLe.pop_cons h6 (ExecLe.pop_cons (by rw [update_self]) ?_)).mono
      (by omega : 4 + 1 + 1 ≤ _)
    rw [update_idem]
    simpa using e1

theorem hsx_ex_B2_sep (w : List SatSym) (σ : ℕ → Str) (r k : ℕ)
    (o : Bool) (h6 : σ 6 = (sep :: w).flatMap ic) (h8 : σ 8 = List.replicate r true)
    (h9 : σ 9 = List.replicate k true) (h10 : σ 10 = CookLevin.fl o) :
    ((r == 0) && !o) = true → ∃ σ1, ExecLe hsx_B2 σ (.norm σ1) (2 * k + 6) ∧
      σ1 6 = w.flatMap ic ∧ σ1 8 = List.replicate k true ∧ σ1 9 = [] ∧ σ1 10 = [] ∧
      hsx_Fr σ σ1 := by
  intro hro
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hro
  obtain ⟨rfl, rfl⟩ := hro
  simp only [List.flatMap_cons, ic, List.cons_append, List.nil_append] at h6
  set σa := update σ 6 (w.flatMap ic)
  have hm := exec_move (a := 9) (b := 8) (by decide) (List.replicate k true) σa (by simp [σa, h9])
  refine ⟨update (update σa 9 []) 8 ((List.replicate k true).reverse ++ σa 8),
    (ExecLe.pop_cons h6 (ExecLe.pop_cons (by rw [update_self]) ?_)).mono
    (by omega : 2 * k + 2 + 1 + 1 + 1 + 1 ≤ _), ?_, ?_, ?_, ?_, ?_⟩
  · rw [update_idem]
    simp only [Bool.false_eq_true, ↓reduceIte, hsx_sepC]
    refine ExecLe.pop_nil (by simpa [σa] using h8) (ExecLe.pop_nil (by simpa [σa, CookLevin.fl] using h10)
      ?_)
    exact (ExecLe.of hm).cast rfl (by simp)
  · simp [σa]
  · simp [σa, h8]
  · simp
  · simp [σa, h10, CookLevin.fl]
  · intro j a b c d; simp [σa, a, b, c]

theorem hsx_ex_B2_bad (w : List SatSym) (σ : ℕ → Str) (r : ℕ)
    (o : Bool) (h6 : σ 6 = (sep :: w).flatMap ic) (h8 : σ 8 = List.replicate r true)
    (h10 : σ 10 = CookLevin.fl o) :
    ((r == 0) && !o) = false → ExecLe hsx_B2 σ (.halt false) 5 := by
  intro hro
  simp only [List.flatMap_cons, ic, List.cons_append, List.nil_append] at h6
  refine ExecLe.pop_cons h6 (ExecLe.pop_cons (by rw [update_self]) ?_)
  rw [update_idem]
  simp only [Bool.false_eq_true, ↓reduceIte, hsx_sepC]
  cases r with
  | succ r =>
    exact (ExecLe.pop_same (b := true) (s := List.replicate r true)
      (by simp [h8, List.replicate_succ]) (ExecLe.halt false _)).mono (by omega)
  | zero =>
    have ho : o = true := by simpa using hro
    subst ho
    exact ExecLe.pop_nil (by simpa using h8) (ExecLe.pop_same (b := true) (s := [])
      (by simpa [CookLevin.fl] using h10) (ExecLe.halt false _))

theorem hsx_ex_l2 : ∀ (w : List SatSym) (σ : ℕ → Str) (r k : ℕ) (o : Bool),
    σ 6 = w.flatMap ic → σ 8 = List.replicate r true → σ 9 = List.replicate k true →
    σ 10 = CookLevin.fl o → ∃ σ', hsx_Fr σ σ' ∧
      ExecLe hsx_l2 σ (if hsx_c2 w r k o then .norm σ' else .halt false)
        (w.length * (2 * (k + w.length) + 8) + 2)
  | [], σ, r, k, o, h6, _, _, _ => ⟨σ, fun _ _ _ _ _ => rfl, by
      simp only [hsx_c2, if_true]
      exact (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h6) (ExecLe.brk _))).mono
        (by simp)⟩
  | s :: w, σ, r, k, o, h6, h8, h9, h10 => by
    by_cases hs : s = sep
    · subst hs
      cases hro : ((r == 0) && !o)
      · refine ⟨σ, fun _ _ _ _ _ => rfl, ?_⟩
        have e : hsx_c2 (sep :: w) r k o = false := by simp [hsx_c2, hro]
        rw [e]
        exact (ExecLe.loop_halt (hsx_ex_B2_bad w σ r o h6 h8 h10 hro)).mono (by simp; nlinarith)
      · obtain ⟨σ1, e1, a6, a8, a9, a10, fr⟩ := hsx_ex_B2_sep w σ r k o h6 h8 h9 h10 hro
        obtain ⟨σ2, fr2, e2⟩ := hsx_ex_l2 w σ1 k 0 false a6 a8 (by simpa using a9)
          (by simpa [CookLevin.fl] using a10)
        refine ⟨σ2, fun j a b c d => (fr2 j a b c d).trans (fr j a b c d), ?_⟩
        have e : hsx_c2 (sep :: w) r k o = hsx_c2 w k 0 false := by simp [hsx_c2, hro]
        rw [e]
        split_ifs with hc
        · rw [if_pos hc] at e2
          exact (ExecLe.loop_norm e1 e2).mono (by simp; nlinarith)
        · rw [if_neg hc] at e2
          exact (ExecLe.loop_norm e1 e2).mono (by simp; nlinarith)
    · obtain ⟨σ1, e1, a6, a8, a9, a10, fr⟩ := hsx_ex_B2_sym s hs w σ r k o h6 h8 h9 h10
      obtain ⟨σ2, fr2, e2⟩ := hsx_ex_l2 w σ1 (r - 1) (k + 1) (o || r == 0) a6 a8 a9 a10
      refine ⟨σ2, fun j a b c d => (fr2 j a b c d).trans (fr j a b c d), ?_⟩
      have e : hsx_c2 (s :: w) r k o = hsx_c2 w (r - 1) (k + 1) (o || r == 0) := by
        cases s <;> simp_all [hsx_c2]
      rw [e]
      split_ifs with hc
      · rw [if_pos hc] at e2
        exact (ExecLe.loop_norm e1 e2).mono (by simp; nlinarith)
      · rw [if_neg hc] at e2
        exact (ExecLe.loop_norm e1 e2).mono (by simp; nlinarith)

end Pnp.Karp.HitStr
