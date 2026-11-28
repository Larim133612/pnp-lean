import Pnp.Karp.OneInThree

/-!
# ONE-IN-THREE 3SAT reduction: rows of three literals

Helpers for `Pnp/Karp/OneInThreeRed.lean`: a printed row `litRow NT [l₁, l₂, l₃]` on three
distinct variables `< NT` has exactly three literals, and its number of true literals is the
number of true `lᵢ` (`oir_row`).
-/

namespace Pnp.Karp.OneInThree

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-- The value of a literal under `a`. -/
def oir_lv (a : ℕ → Bool) (l : Lit) : Bool := Bool.xor (a l.1) l.2

theorem oir_lv_nLit (a : ℕ → Bool) (l : Lit) : oir_lv a (nLit l) = !oir_lv a l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [oir_lv, nLit]

/-- The symbol at position `p` of `litRow _ ls`. -/
def oir_sym (ls : List Lit) (p : ℕ) : SatSym :=
  if (p, false) ∈ ls then pos else if (p, true) ∈ ls then neg else zero

/-- The symbol of a literal of sign `b`. -/
def oir_lsym (b : Bool) : SatSym := if b then neg else pos

theorem oir_litRow_eq (NT : ℕ) (ls : List Lit) : litRow NT ls = (List.range NT).map (oir_sym ls) :=
  rfl

theorem oir_sym3 (v1 v2 v3 : ℕ) (b1 b2 b3 : Bool) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3)
    (h23 : v2 ≠ v3) (p : ℕ) :
    oir_sym [(v1, b1), (v2, b2), (v3, b3)] p =
      if p = v1 then oir_lsym b1 else if p = v2 then oir_lsym b2 else if p = v3 then oir_lsym b3
      else zero := by
  by_cases e1 : p = v1
  · subst e1; cases b1 <;> simp [oir_sym, oir_lsym, Prod.ext_iff, h12, h13]
  by_cases e2 : p = v2
  · subst e2; cases b2 <;> simp [oir_sym, oir_lsym, Prod.ext_iff, h23, Ne.symm h12]
  by_cases e3 : p = v3
  · subst e3; cases b3 <;> simp [oir_sym, oir_lsym, Prod.ext_iff, Ne.symm h13, Ne.symm h23]
  simp [oir_sym, Prod.ext_iff, e1, e2, e3]

theorem oir_ite_succ (v n X : ℕ) :
    (if v < n + 1 then X else 0) = (if v < n then X else 0) + (if n = v then X else 0) := by
  split_ifs <;> omega

theorem oir_step (F : ℕ → SatSym → Bool) (hF : ∀ p, F p zero = false) (v1 v2 v3 n : ℕ)
    (s1 s2 s3 : SatSym) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    (if F n (if n = v1 then s1 else if n = v2 then s2 else if n = v3 then s3 else zero) = true
      then 1 else 0) =
      (if n = v1 then (F v1 s1).toNat else 0) + (if n = v2 then (F v2 s2).toNat else 0) +
      (if n = v3 then (F v3 s3).toNat else 0) := by
  by_cases e1 : n = v1
  · subst e1; simp only [if_true, h12, h13, if_false, add_zero]; cases F n s1 <;> rfl
  by_cases e2 : n = v2
  · subst e2; simp only [e1, h23, if_true, if_false, add_zero, zero_add]; cases F n s2 <;> rfl
  by_cases e3 : n = v3
  · subst e3; simp only [e1, e2, if_true, if_false, zero_add]; cases F n s3 <;> rfl
  simp [e1, e2, e3, hF]

theorem oir_cnt (F : ℕ → SatSym → Bool) (hF : ∀ p, F p zero = false) (v1 v2 v3 : ℕ)
    (b1 b2 b3 : Bool) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) : ∀ n : ℕ,
    (List.range n).countP (fun p => F p (oir_sym [(v1, b1), (v2, b2), (v3, b3)] p)) =
      (if v1 < n then (F v1 (oir_lsym b1)).toNat else 0) +
      (if v2 < n then (F v2 (oir_lsym b2)).toNat else 0) +
      (if v3 < n then (F v3 (oir_lsym b3)).toNat else 0)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.countP_append, oir_cnt F hF v1 v2 v3 b1 b2 b3 h12 h13 h23 n]
    simp only [List.countP_cons, List.countP_nil, oir_sym3 v1 v2 v3 b1 b2 b3 h12 h13 h23]
    rw [oir_step F hF v1 v2 v3 n _ _ _ h12 h13 h23, oir_ite_succ v1, oir_ite_succ v2,
      oir_ite_succ v3]
    omega

theorem oir_length_litRow (NT : ℕ) (ls : List Lit) : (litRow NT ls).length = NT := by
  simp [litRow]

theorem oir_getD_litRow (NT : ℕ) (ls : List Lit) {p : ℕ} (hp : p < NT) :
    (litRow NT ls).getD p zero = oir_sym ls p := by
  simp [oir_litRow_eq, hp]

theorem oir_sep_not_mem (NT : ℕ) (ls : List Lit) : sep ∉ litRow NT ls := by
  simp only [oir_litRow_eq, List.mem_map, not_exists, not_and]
  intro p _ h
  unfold oir_sym at h
  split_ifs at h

/-- A row of three literals on distinct variables `< NT`. -/
theorem oir_row (a : ℕ → Bool) (NT v1 v2 v3 : ℕ) (b1 b2 b3 : Bool) (h12 : v1 ≠ v2)
    (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) (h1 : v1 < NT) (h2 : v2 < NT) (h3 : v3 < NT) :
    ((litRow NT [(v1, b1), (v2, b2), (v3, b3)]).filter (· ≠ zero)).length = 3 ∧
      nTrue a (litRow NT [(v1, b1), (v2, b2), (v3, b3)]) =
        (oir_lv a (v1, b1)).toNat + (oir_lv a (v2, b2)).toNat + (oir_lv a (v3, b3)).toNat := by
  constructor
  · rw [oir_litRow_eq, ← List.countP_eq_length_filter, List.countP_map]
    have := oir_cnt (fun _ s => decide (s ≠ zero)) (fun _ => by simp) v1 v2 v3 b1 b2 b3
      h12 h13 h23 NT
    simp only [Function.comp_def]
    rw [this]
    cases b1 <;> cases b2 <;> cases b3 <;> simp [h1, h2, h3, oir_lsym]
  · unfold nTrue
    rw [oir_length_litRow]
    rw [List.countP_congr (q := fun p => litV a p (oir_sym [(v1, b1), (v2, b2), (v3, b3)] p))
      (fun p hp => by rw [oir_getD_litRow NT _ (List.mem_range.1 hp)])]
    rw [oir_cnt (litV a) (fun _ => rfl) v1 v2 v3 b1 b2 b3 h12 h13 h23 NT]
    cases b1 <;> cases b2 <;> cases b3 <;> simp [h1, h2, h3, oir_lsym, oir_lv, litV]

end Pnp.Karp.OneInThree
