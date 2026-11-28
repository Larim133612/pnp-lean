import Pnp.Karp.FlowShop
import Pnp.Karp.SeqRDRed

/-!
# Unary three-machine FLOW-SHOP: the scheduling core of the reduction

Abstract job lengths: items `i < n` are `(0, a i, 0)`, separators `n + k`, `k ≤ m`, are
`(if k = 0 then 0 else 2B, B, if k = m then 0 else 2B)`, deadline `(2m + 1) B`.
* `fsr_fwd`: a packing into `m` bins of capacity `B` gives a schedule;
* `fsr_bwd`: a schedule gives a packing.
-/

namespace Pnp.Karp.FlowShop

open Pnp.Karp.SeqRD

theorem fsr_noov_of_lt (N : ℕ) (t s : ℕ → ℕ)
    (h : ∀ i j, i < j → j < N → s i + t i ≤ s j ∨ s j + t j ≤ s i) : NoOv N t s := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact h i j hl hj
  · exact (h j i hl hi).symm

/-- (→) A packing gives a schedule. -/
theorem fsr_fwd (n m B : ℕ) (a f : ℕ → ℕ) (hf : ∀ i < n, f i < m)
    (hb : ∀ g < m, srr_ps f g a n ≤ B) (T1 T2 T3 : ℕ → ℕ)
    (hI : ∀ i < n, T1 i = 0 ∧ T2 i = a i ∧ T3 i = 0)
    (hS : ∀ k ≤ m, T1 (n + k) = (if k = 0 then 0 else 2 * B) ∧ T2 (n + k) = B ∧
      T3 (n + k) = (if k = m then 0 else 2 * B)) :
    ∃ s₁ s₂ s₃ : ℕ → ℕ,
      (∀ j < n + (m + 1), s₁ j + T1 j ≤ s₂ j ∧ s₂ j + T2 j ≤ s₃ j ∧
        s₃ j + T3 j ≤ (2 * m + 1) * B) ∧
      NoOv (n + (m + 1)) T1 s₁ ∧ NoOv (n + (m + 1)) T2 s₂ ∧ NoOv (n + (m + 1)) T3 s₃ := by
  have hmul : ∀ x y : ℕ, x ≤ y → x * B ≤ y * B := fun x y h => Nat.mul_le_mul_right _ h
  have hsucc : ∀ x : ℕ, (x + 1) * B = x * B + B := fun x => by ring
  have hD : (2 * m + 1) * B = 2 * (m * B) + B := by ring
  rw [hD]
  let s₁ : ℕ → ℕ := fun j => if j < n then 0 else 2 * ((j - n) * B) - 2 * B
  let s₂ : ℕ → ℕ := fun j =>
    if j < n then 2 * (f j * B) + B + srr_ps f (f j) a j else 2 * ((j - n) * B)
  let s₃ : ℕ → ℕ := fun j => if j < n then 2 * (m * B) + B else 2 * ((j - n) * B) + B
  have hpre : ∀ i < n, srr_ps f (f i) a i + a i ≤ B := fun i hi => by
    have h1 := srr_ps_succ f (f i) a i
    rw [if_pos rfl] at h1
    have h2 := srr_ps_mono f (f i) a (show i + 1 ≤ n by omega)
    have := hb (f i) (hf i hi)
    omega
  have e1 : ∀ i < n, s₁ i = 0 := fun i hi => by simp only [s₁, if_pos hi]
  have e2 : ∀ i < n, s₂ i = 2 * (f i * B) + B + srr_ps f (f i) a i := fun i hi => by
    simp only [s₂, if_pos hi]
  have e3 : ∀ i < n, s₃ i = 2 * (m * B) + B := fun i hi => by simp only [s₃, if_pos hi]
  have f1 : ∀ k, s₁ (n + k) = 2 * (k * B) - 2 * B := fun k => by
    simp only [s₁, if_neg (show ¬ n + k < n by omega), Nat.add_sub_cancel_left]
  have f2 : ∀ k, s₂ (n + k) = 2 * (k * B) := fun k => by
    simp only [s₂, if_neg (show ¬ n + k < n by omega), Nat.add_sub_cancel_left]
  have f3 : ∀ k, s₃ (n + k) = 2 * (k * B) + B := fun k => by
    simp only [s₃, if_neg (show ¬ n + k < n by omega), Nat.add_sub_cancel_left]
  have hfm : ∀ i < n, f i * B + B ≤ m * B := fun i hi => by
    have := hmul (f i + 1) m (hf i hi); rw [hsucc] at this; exact this
  refine ⟨s₁, s₂, s₃, fun j hj => ?_, fsr_noov_of_lt _ _ _ fun i j hij hj => ?_,
    fsr_noov_of_lt _ _ _ fun i j hij hj => ?_, fsr_noov_of_lt _ _ _ fun i j hij hj => ?_⟩
  · by_cases hjn : j < n
    · obtain ⟨h1, h2, h3⟩ := hI j hjn
      rw [h1, h2, h3, e1 j hjn, e2 j hjn, e3 j hjn]
      have := hpre j hjn; have := hfm j hjn
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
      have hk : k ≤ m := by omega
      obtain ⟨h1, h2, h3⟩ := hS k hk
      rw [h1, h2, h3, f1, f2, f3]
      have := hmul k m hk
      refine ⟨?_, by omega, ?_⟩
      · split_ifs with h0
        · omega
        · have := hmul 1 k (by omega); simp at this; omega
      · split_ifs with h0
        · omega
        · have := hmul (k + 1) m (by omega); rw [hsucc] at this; omega
  · -- machine 1
    by_cases hin : i < n
    · left; rw [e1 i hin, (hI i hin).1]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', j = n + k' := ⟨j - n, by omega⟩
      left
      rw [f1, f1, (hS k (by omega)).1]
      split_ifs with h0
      · subst h0; simp
      · have := hmul 1 k (by omega); simp at this
        have := hmul (k + 1) k' (by omega); rw [hsucc] at this
        omega
  · -- machine 2
    by_cases hjn : j < n
    · have hin : i < n := by omega
      rw [(hI i hin).2.1, (hI j hjn).2.1, e2 i hin, e2 j hjn]
      have := hpre i hin; have := hpre j hjn
      rcases lt_trichotomy (f i) (f j) with h | h | h
      · left
        have := hmul (f i + 1) (f j) h
        rw [hsucc] at this; omega
      · left
        have h1 := srr_ps_succ f (f i) a i
        rw [if_pos rfl] at h1
        have h2 := srr_ps_mono f (f i) a (show i + 1 ≤ j by omega)
        rw [← h]
        omega
      · right
        have := hmul (f j + 1) (f i) h
        rw [hsucc] at this; omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
      rw [(hS k (by omega)).2.1, f2]
      by_cases hin : i < n
      · rw [(hI i hin).2.1, e2 i hin]
        have := hpre i hin
        by_cases hg : k ≤ f i
        · right; have := hmul _ _ hg; omega
        · left
          have := hmul (f i + 1) k (by omega)
          rw [hsucc] at this; omega
      · obtain ⟨k', rfl⟩ : ∃ k', i = n + k' := ⟨i - n, by omega⟩
        rw [(hS k' (by omega)).2.1, f2]
        left
        have := hmul (k' + 1) k (by omega)
        rw [hsucc] at this; omega
  · -- machine 3
    by_cases hjn : j < n
    · have hin : i < n := by omega
      left; rw [(hI i hin).2.2, e3 i hin, e3 j hjn]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
      have hk : k ≤ m := by omega
      by_cases hin : i < n
      · right
        rw [e3 i hin, f3, (hS k hk).2.2]
        have := hmul k m hk
        split_ifs with h0
        · omega
        · have := hmul (k + 1) m (by omega); rw [hsucc] at this; omega
      · obtain ⟨k', rfl⟩ : ∃ k', i = n + k' := ⟨i - n, by omega⟩
        left
        rw [f3, f3, (hS k' (by omega)).2.2, if_neg (by omega)]
        have := hmul (k' + 1) k (by omega)
        rw [hsucc] at this; omega

end Pnp.Karp.FlowShop
