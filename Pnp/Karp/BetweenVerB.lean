import Pnp.Karp.BetweenVerA

/-!
# BETWEENNESS ∈ NP: comparisons and the betweenness test

* `btv_cmp a b c₁ c₂ c₃`: compare the unary stacks `a`, `b` (popping them in lockstep), empty
  them and continue with `c₁` (`a < b`), `c₂` (`a = b`) or `c₃` (`a > b`);
* `btv_btw`: with the values `p, q` on `S, Z` and `q, r` on `K, Y`, continue iff
  `btv_bw p q r` (via the flag `F`), else halt `false`.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Comparing two unary stacks -/

def btv_cB (a b : ℕ) : Cmd := .pop b (.seq (.push a true) .brk) .skip .skip

def btv_cL (a b : ℕ) : Cmd := .loop (.pop a .brk (btv_cB a b) (btv_cB a b))

section Cmp
variable {a b : ℕ} (hab : a ≠ b)
include hab

theorem btv_ex_cL : ∀ (p q : ℕ) (σ : ℕ → Str), σ a = List.replicate p true →
    σ b = List.replicate q true →
    ExecLe (btv_cL a b) σ (.norm (update (update σ a (List.replicate (p - q) true)) b
      (List.replicate (q - p) true))) (3 * p + 4)
  | 0, q, σ, ha, hb => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [ha]) (ExecLe.brk _))).cast ?_ (by omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | p + 1, 0, σ, ha, hb => by
    set σ' := update σ a (List.replicate p true)
    have hb' : σ' b = [] := by simp [σ', update_of_ne (Ne.symm hab), hb]
    have h : ExecLe (btv_cB a b) σ'
        (.brk (update (update σ a (List.replicate (p + 1) true)) b [])) 3 := by
      refine (ExecLe.pop_nil (σ := σ') hb'
        ((ExecLe.push a true σ').seq_norm (ExecLe.brk _))).cast ?_ (by omega)
      congr 1; funext j; simp only [σ', update_apply]; split_ifs <;> simp_all [List.replicate_succ]
    refine (ExecLe.loop_brk (ExecLe.pop_cons (σ := σ) (b := true) (s := List.replicate p true)
      (by simp [ha, List.replicate_succ]) (by simpa using h))).cast (by simp) (by omega)
  | p + 1, q + 1, σ, ha, hb => by
    set σ' := update σ a (List.replicate p true)
    set σ'' := update σ' b (List.replicate q true)
    have hb' : σ' b = true :: List.replicate q true := by
      simp [σ', update_of_ne (Ne.symm hab), hb, List.replicate_succ]
    have h : ExecLe (btv_cB a b) σ' (.norm σ'') 2 :=
      ExecLe.pop_cons (σ := σ') (b := true) (s := List.replicate q true) hb' (ExecLe.skip σ'')
    have ih := btv_ex_cL p q σ'' (by simp [σ'', σ', update_of_ne hab]) (by simp [σ''])
    refine (ExecLe.loop_norm (ExecLe.pop_cons (σ := σ) (b := true) (s := List.replicate p true)
      (by simp [ha, List.replicate_succ]) (by simpa using h)) ih).cast ?_ (by omega)
    congr 1; funext j; simp only [σ'', σ', update_apply]; split_ifs <;> simp_all

/-- Compare `a` and `b`, empty them, continue by the outcome. -/
def btv_cmp (a b : ℕ) (c₁ c₂ c₃ : Cmd) : Cmd :=
  .seq (btv_cL a b) (.pop a (.pop b c₂ (.seq (drain b) c₁) (.seq (drain b) c₁))
    (.seq (drain a) c₃) (.seq (drain a) c₃))

theorem btv_ex_cmp (c₁ c₂ c₃ : Cmd) (p q : ℕ) (σ : ℕ → Str) (r : Res) (T : ℕ)
    (ha : σ a = List.replicate p true) (hb : σ b = List.replicate q true)
    (hc : ExecLe (if p < q then c₁ else if p = q then c₂ else c₃) (update (update σ a []) b [])
      r T) :
    ExecLe (btv_cmp a b c₁ c₂ c₃) σ r (5 * p + 2 * q + 9 + T) := by
  have h1 := btv_ex_cL hab p q σ ha hb
  set σ1 := update (update σ a (List.replicate (p - q) true)) b (List.replicate (q - p) true)
  have e1 : σ1 a = List.replicate (p - q) true := by simp [σ1, update_of_ne hab]
  have e2 : σ1 b = List.replicate (q - p) true := by simp [σ1]
  refine (h1.seq_norm (T₂ := 2 * p + 2 * q + 5 + T) ?_).cast rfl (by omega)
  rcases Nat.lt_trichotomy p q with hpq | hpq | hpq
  · rw [if_pos hpq] at hc
    obtain ⟨k, hk⟩ : ∃ k, q - p = k + 1 := ⟨q - p - 1, by omega⟩
    set τ := update σ1 b (List.replicate k true)
    have hd := hv_ex_drain b τ
    have hτ : update τ b [] = update (update σ a []) b [] := by
      funext j; simp only [τ, σ1, update_apply]; split_ifs <;> simp_all; omega
    rw [hτ] at hd
    refine (ExecLe.pop_nil (σ := σ1) (by rw [e1]; simp; omega)
      (ExecLe.pop_cons (σ := σ1) (b := true)
      (s := List.replicate k true) (by rw [e2, hk, List.replicate_succ])
      (by simpa using hd.seq_norm hc))).mono ?_
    simp [τ]; omega
  · subst hpq
    rw [if_neg (lt_irrefl _), if_pos rfl] at hc
    have hτ : σ1 = update (update σ a []) b [] := by
      funext j; simp only [σ1, update_apply]; split_ifs <;> simp_all
    refine (ExecLe.pop_nil (σ := σ1) (by rw [e1]; simp) (ExecLe.pop_nil (by rw [e2]; simp)
      (hτ ▸ hc))).mono (by omega)
  · rw [if_neg (by omega), if_neg (by omega)] at hc
    obtain ⟨k, hk⟩ : ∃ k, p - q = k + 1 := ⟨p - q - 1, by omega⟩
    set τ := update σ1 a (List.replicate k true)
    have hd := hv_ex_drain a τ
    have hτ : update τ a [] = update (update σ a []) b [] := by
      funext j; simp only [τ, σ1, update_apply]; split_ifs <;> simp_all; omega
    rw [hτ] at hd
    refine (ExecLe.pop_cons (σ := σ1) (b := true) (s := List.replicate k true)
      (by rw [e1, hk, List.replicate_succ])
      (by simpa using hd.seq_norm hc)).mono ?_
    simp [τ]; omega

end Cmp

/-! ## The betweenness test -/

def btv_c2 : Cmd := btv_cmp 11 7 (.pop 13 (.halt false) (.halt false) .skip) (.halt false)
  (.pop 13 (.halt false) .skip (.halt false))

def btv_btw : Cmd := btv_cmp 9 8 (.seq (.push 13 true) btv_c2) (.halt false)
  (.seq (.push 13 false) btv_c2)

theorem btv_ex_c2 (q r : ℕ) (fl : Bool) (s : hv_HS) (hK : s.K = List.replicate q true)
    (hY : s.Y = List.replicate r true) (hF : s.F = [fl]) :
    ExecLe btv_c2 s.st (if (q < r ∧ fl = true) ∨ (r < q ∧ fl = false) then
      .norm {s with K := [], Y := [], F := []}.st else .halt false) (5 * q + 2 * r + 12) := by
  refine (btv_ex_cmp (a := 11) (b := 7) (by decide) _ _ _ q r s.st _ 2 (by simpa using hK)
    (by simpa using hY) ?_).mono (by omega)
  simp only [hv_u11, hv_u7]
  rcases Nat.lt_trichotomy q r with h | rfl | h
  · rw [if_pos h]
    cases fl
    · rw [if_neg (by simp; omega)]
      exact (ExecLe.pop_cons (b := false) (s := []) (by simp [hF]) (ExecLe.halt false _)).mono
        (by omega)
    · rw [if_pos (by simp [h])]
      exact (ExecLe.pop_cons (b := true) (s := []) (by simp [hF]) (ExecLe.skip _)).cast
        (by simp) le_rfl
  · rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (by omega)]
    exact (ExecLe.halt false _).mono (by omega)
  · rw [if_neg (by omega), if_neg (by omega)]
    cases fl
    · rw [if_pos (by simp [h])]
      exact (ExecLe.pop_cons (b := false) (s := []) (by simp [hF]) (ExecLe.skip _)).cast
        (by simp) le_rfl
    · rw [if_neg (by simp; omega)]
      exact (ExecLe.pop_cons (b := true) (s := []) (by simp [hF]) (ExecLe.halt false _)).mono
        (by omega)

theorem btv_ex_btw (p q r : ℕ) (s : hv_HS) (hS : s.S = List.replicate p true)
    (hZ : s.Z = List.replicate q true) (hK : s.K = List.replicate q true)
    (hY : s.Y = List.replicate r true) (hF : s.F = []) :
    ExecLe btv_btw s.st (if btv_bw p q r then
      .norm {s with S := [], Z := [], K := [], Y := []}.st else .halt false)
      (5 * p + 7 * q + 2 * r + 23) := by
  refine (btv_ex_cmp (a := 9) (b := 8) (by decide) _ _ _ p q s.st _ (5 * q + 2 * r + 13)
    (by simpa using hS) (by simpa using hZ) ?_).mono (by omega)
  simp only [hv_u9, hv_u8]
  rcases Nat.lt_trichotomy p q with h | rfl | h
  · rw [if_pos h]
    have := btv_ex_c2 q r true {s with S := [], Z := [], F := [true]} hK hY rfl
    have hp : ExecLe (.push 13 true) {s with S := [], Z := []}.st
        (.norm {s with S := [], Z := [], F := [true]}.st) 1 :=
      (ExecLe.push 13 true _).cast (by simp [hF]) le_rfl
    refine (hp.seq_norm this).cast ?_ ?_
    · unfold btv_bw
      by_cases hqr : q < r
      · rw [if_pos (by simp [hqr]), if_pos (by simp [h, hqr])]; (try simp [hF])
      · rw [if_neg (by simp [hqr]), if_neg (by simp; omega)]
    · omega
  · rw [if_neg (lt_irrefl _), if_pos rfl, btv_bw, if_neg (by simp)]
    exact (ExecLe.halt false _).mono (by omega)
  · rw [if_neg (by omega), if_neg (by omega)]
    have := btv_ex_c2 q r false {s with S := [], Z := [], F := [false]} hK hY rfl
    have hp : ExecLe (.push 13 false) {s with S := [], Z := []}.st
        (.norm {s with S := [], Z := [], F := [false]}.st) 1 :=
      (ExecLe.push 13 false _).cast (by simp [hF]) le_rfl
    refine (hp.seq_norm this).cast ?_ ?_
    · unfold btv_bw
      by_cases hqr : r < q
      · rw [if_pos (by simp [hqr]), if_pos (by simp [h, hqr])]; (try simp [hF])
      · rw [if_neg (by simp [hqr]), if_neg (by simp; omega)]
    · omega

end Pnp.Karp.Between
