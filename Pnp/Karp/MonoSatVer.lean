import Pnp.Karp.MonoSat
import Pnp.Karp.ThreeSATNP

/-!
# MONOTONE SATISFIABILITY: the verifier program

The verifier extends the SAT verifier `satCmd` (as `sat3Cmd` of `Pnp/Karp/ThreeSATNP.lean`
does) by a one-pass monotonicity check `mov_loop` of the finished clauses: stack `8` flags
"the current clause has a `pos`", stack `9` flags "it has a `neg`"; at a `sep` the program
halts `false` if both flags are set, otherwise both are cleared.
-/

namespace Pnp.Karp.MonoSat

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-- One-pass check: `p`/`n` record whether the current clause has a `pos`/`neg`. -/
def mov_chk : List SatSym → Bool → Bool → Bool
  | [], _, _ => true
  | sep :: w, p, n => !(p && n) && mov_chk w false false
  | zero :: w, p, n => mov_chk w p n
  | pos :: w, _, n => mov_chk w true n
  | neg :: w, p, _ => mov_chk w p true

/-- Final `pos` flag. -/
def mov_fp : List SatSym → Bool → Bool
  | [], p => p
  | sep :: w, _ => mov_fp w false
  | zero :: w, p => mov_fp w p
  | pos :: w, _ => mov_fp w true
  | neg :: w, p => mov_fp w p

/-- Final `neg` flag. -/
def mov_fn : List SatSym → Bool → Bool
  | [], n => n
  | sep :: w, _ => mov_fn w false
  | zero :: w, n => mov_fn w n
  | pos :: w, n => mov_fn w n
  | neg :: w, _ => mov_fn w true

theorem mov_chk_iff : ∀ (w cur : List SatSym),
    mov_chk w (decide (pos ∈ cur)) (decide (neg ∈ cur)) = true ↔ ∀ c ∈ clausesAux w cur, Mono c
  | [], cur => by simp [mov_chk, clausesAux]
  | sep :: w, cur => by
    have ih := mov_chk_iff w []
    simp only [List.not_mem_nil, decide_false] at ih
    simp only [mov_chk, clausesAux, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp,
      Mono, List.mem_reverse]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
      by_contra hc; simp only [not_or, not_not] at hc; simp [hc.1, hc.2] at h1
    · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
      rcases h1 with h | h <;> simp [h]
  | zero :: w, cur => by
    have ih := mov_chk_iff w (zero :: cur)
    simpa [mov_chk, clausesAux] using ih
  | pos :: w, cur => by
    have ih := mov_chk_iff w (pos :: cur)
    simpa [mov_chk, clausesAux] using ih
  | neg :: w, cur => by
    have ih := mov_chk_iff w (neg :: cur)
    simpa [mov_chk, clausesAux] using ih

theorem mov_mono_iff (w : List SatSym) :
    (∀ c ∈ clauses w, Mono c) ↔ mov_chk w false false = true := by
  have := mov_chk_iff w []
  simp only [List.not_mem_nil, decide_false] at this
  rw [this]; rfl

/-! ## The program -/

/-- Set the flag on stack `k` (to `[true]`). -/
def mov_set (k : ℕ) : Cmd := .pop k (.push k true) (.push k true) (.push k true)

/-- Halt `false` if both flags are set, otherwise clear both. -/
def mov_sepC : Cmd :=
  .pop 8 (.pop 9 .skip .skip .skip) (.pop 9 .skip (.halt false) (.halt false))
    (.pop 9 .skip (.halt false) (.halt false))

/-- Loop body (reads one 2-bit symbol code from stack `6`). -/
def mov_body : Cmd :=
  .pop 6 .brk (.pop 6 .brk mov_sepC .skip) (.pop 6 .brk (mov_set 8) (mov_set 9))

/-- Compute `mov_chk` on the code on stack `6`. -/
def mov_loop : Cmd := .loop mov_body

theorem mov_exec_set (k : ℕ) (σ : ℕ → Str) (p : Bool) (h : σ k = CookLevin.fl p) :
    ExecLe (mov_set k) σ (.norm (update σ k [true])) 2 := by
  cases p
  · have h' : σ k = [] := by simpa [CookLevin.fl] using h
    exact (ExecLe.pop_nil h' (ExecLe.push k true σ)).cast (by simp [h']) le_rfl
  · have h' : σ k = true :: [] := by simpa [CookLevin.fl] using h
    exact (ExecLe.pop_cons h' (ExecLe.push k true _)).cast (by simp) le_rfl

theorem mov_exec_sepC (σ : ℕ → Str) (p n : Bool) (h8 : σ 8 = CookLevin.fl p) (h9 : σ 9 = CookLevin.fl n) :
    ExecLe mov_sepC σ (if p && n then .halt false else .norm (update (update σ 8 []) 9 [])) 3 := by
  cases p <;> cases n
  · have h8' : σ 8 = [] := by simpa [CookLevin.fl] using h8
    have h9' : σ 9 = [] := by simpa [CookLevin.fl] using h9
    refine (ExecLe.pop_nil h8' (ExecLe.pop_nil h9' (ExecLe.skip σ))).cast ?_ le_rfl
    simp only [Bool.and_false, Bool.false_eq_true, if_false]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  · have h8' : σ 8 = [] := by simpa [CookLevin.fl] using h8
    have h9' : σ 9 = true :: [] := by simpa [CookLevin.fl] using h9
    refine (ExecLe.pop_nil h8' (ExecLe.pop_cons h9' (ExecLe.skip _))).cast ?_ le_rfl
    simp only [Bool.and_true, Bool.false_eq_true, if_false]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  · have h8' : σ 8 = true :: [] := by simpa [CookLevin.fl] using h8
    have h9' : σ 9 = [] := by simpa [CookLevin.fl] using h9
    refine (ExecLe.pop_cons h8' (ExecLe.pop_nil (by simpa using h9') (ExecLe.skip _))).cast ?_
      le_rfl
    simp only [Bool.and_false, Bool.false_eq_true, if_false]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  · have h8' : σ 8 = true :: [] := by simpa [CookLevin.fl] using h8
    have h9' : σ 9 = true :: [] := by simpa [CookLevin.fl] using h9
    exact (ExecLe.pop_same h8' (ExecLe.pop_same (b := true) (s := []) (by simpa using h9')
      (ExecLe.halt false _))).cast (by simp) le_rfl

/-- What `mov_loop` produces. -/
def mov_res (σ : ℕ → Str) (w : List SatSym) (p n : Bool) : Res :=
  if mov_chk w p n then
    .norm (update (update (update σ 6 []) 8 (CookLevin.fl (mov_fp w p))) 9 (CookLevin.fl (mov_fn w n)))
  else .halt false

theorem mov_res_congr {σ σ' : ℕ → Str} (h : ∀ j, j ≠ 6 → j ≠ 8 → j ≠ 9 → σ' j = σ j)
    (w : List SatSym) (p n : Bool) : mov_res σ' w p n = mov_res σ w p n := by
  unfold mov_res
  split_ifs
  · congr 1; funext j; simp only [update_apply]; split_ifs with h1 h2 h3 <;> try rfl
    exact h j h3 h2 h1
  · rfl

theorem mov_loopK {σ σ' : ℕ → Str} {r : Res} {T₁ T₂ T : ℕ}
    (hb : ExecLe mov_body σ (.norm σ') T₁)
    (ih : ExecLe mov_loop σ' r T₂) (hT : T₁ + T₂ ≤ T) : ExecLe mov_loop σ r T :=
  (ExecLe.loop_norm hb ih).cast rfl hT

theorem mov_exec_loop : ∀ (w : List SatSym) (σ : ℕ → Str) (p n : Bool),
    σ 6 = w.flatMap ic → σ 8 = CookLevin.fl p → σ 9 = CookLevin.fl n →
    ExecLe mov_loop σ (mov_res σ w p n) (7 * w.length + 2)
  | [], σ, p, n, h6, h8, h9 => (ExecLe.loop_brk (ExecLe.pop_nil h6 (ExecLe.brk σ))).cast
      (by
        simp only [mov_res, mov_chk, mov_fp, mov_fn, if_true]
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | sep :: w, σ, p, n, h6, h8, h9 => by
    have h6' : σ 6 = false :: false :: w.flatMap ic := by simp [h6, ic]
    have hg := mov_exec_sepC (update (update σ 6 (false :: w.flatMap ic)) 6 (w.flatMap ic)) p n
      (by simp [h8]) (by simp [h9])
    by_cases hpn : (p && n) = true
    · rw [if_pos hpn] at hg
      have hb : ExecLe mov_body σ (.halt false) (3 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h6' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (hg.cast rfl le_rfl))
      refine (ExecLe.loop_halt hb).cast ?_ (by simp; omega)
      simp only [mov_res, mov_chk, hpn, Bool.not_true, Bool.false_and]; rfl
    · rw [if_neg hpn] at hg
      let σ' := update (update (update σ 6 (w.flatMap ic)) 8 []) 9 []
      have hb : ExecLe mov_body σ (.norm σ') (3 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h6' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (hg.cast (by simp only [σ', update_idem]) le_rfl))
      have ih := mov_exec_loop w σ' false false (by simp [σ']) (by simp [σ', CookLevin.fl])
        (by simp [σ', CookLevin.fl])
      refine mov_loopK hb (ih.cast ?_ le_rfl) (by simp; omega)
      have hpn' : (p && n) = false := Bool.eq_false_iff.mpr hpn
      rw [mov_res_congr (σ := σ) (fun j h1 h2 h3 => by simp [σ', h1, h2, h3])]
      unfold mov_res; simp only [mov_chk, mov_fp, mov_fn, hpn', Bool.not_false, Bool.true_and]
  | zero :: w, σ, p, n, h6, h8, h9 => by
    have h6' : σ 6 = false :: true :: w.flatMap ic := by simp [h6, ic]
    let σ' := update σ 6 (w.flatMap ic)
    have hb : ExecLe mov_body σ (.norm σ') (1 + 1 + 1) :=
      ExecLe.pop_cons (b := false) h6' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
        (by simp) ((ExecLe.skip _).cast (by rw [update_idem]) le_rfl))
    have ih := mov_exec_loop w σ' p n (by simp [σ']) (by simp [σ', h8]) (by simp [σ', h9])
    refine mov_loopK hb (ih.cast ?_ le_rfl) (by simp; omega)
    rw [mov_res_congr (σ := σ) (fun j h1 h2 h3 => by simp [σ', h1])]
    simp [mov_res, mov_chk, mov_fp, mov_fn]
  | pos :: w, σ, p, n, h6, h8, h9 => by
    have h6' : σ 6 = true :: false :: w.flatMap ic := by simp [h6, ic]
    let σ' := update (update σ 6 (w.flatMap ic)) 8 [true]
    have hs := mov_exec_set 8 (update (update σ 6 (false :: w.flatMap ic)) 6 (w.flatMap ic)) p
      (by simp [h8])
    have hb : ExecLe mov_body σ (.norm σ') (2 + 1 + 1) :=
      ExecLe.pop_cons (b := true) h6' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
        (by simp) (hs.cast (by simp [σ', update_idem]) le_rfl))
    have ih := mov_exec_loop w σ' true n (by simp [σ']) (by simp [σ', CookLevin.fl]) (by simp [σ', h9])
    refine mov_loopK hb (ih.cast ?_ le_rfl) (by simp; omega)
    rw [mov_res_congr (σ := σ) (fun j h1 h2 h3 => by simp [σ', h1, h2])]
    simp [mov_res, mov_chk, mov_fp, mov_fn]
  | neg :: w, σ, p, n, h6, h8, h9 => by
    have h6' : σ 6 = true :: true :: w.flatMap ic := by simp [h6, ic]
    let σ' := update (update σ 6 (w.flatMap ic)) 9 [true]
    have hs := mov_exec_set 9 (update (update σ 6 (true :: w.flatMap ic)) 6 (w.flatMap ic)) n
      (by simp [h9])
    have hb : ExecLe mov_body σ (.norm σ') (2 + 1 + 1) :=
      ExecLe.pop_cons (b := true) h6' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
        (by simp) (hs.cast (by simp [σ', update_idem]) le_rfl))
    have ih := mov_exec_loop w σ' p true (by simp [σ']) (by simp [σ', h8]) (by simp [σ', CookLevin.fl])
    refine mov_loopK hb (ih.cast ?_ le_rfl) (by simp; omega)
    rw [mov_res_congr (σ := σ) (fun j h1 h2 h3 => by simp [σ', h1, h3])]
    simp [mov_res, mov_chk, mov_fp, mov_fn]

end Pnp.Karp.MonoSat
