import Pnp.Karp.FlowShopRedA

/-!
# Unary three-machine FLOW-SHOP: the backward direction of the scheduling core

* `fsr_win`: a nonempty item runs on machine `2` inside a window `[(2g+1)B, (2g+2)B)`, `g < m`;
* `fsr_bwd`: a schedule gives a packing into `m` bins of capacity `B`.
-/

namespace Pnp.Karp.FlowShop

open Pnp.Karp.SeqRD

theorem fsr_cnt (S : Finset ℕ) (z c : ℕ) (T : ℕ → ℕ) (hT : ∀ k ∈ S, k ≠ z → T k = c) :
    (S.card - 1) * c ≤ ∑ k ∈ S.erase z, T k := by
  rw [Finset.sum_congr rfl (fun k hk => hT k (Finset.mem_of_mem_erase hk)
    (Finset.ne_of_mem_erase hk)), Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.pred_card_le_card_erase)

theorem fsr_win (n m B : ℕ) (T1 T2 T3 : ℕ → ℕ)
    (hS : ∀ k ≤ m, T1 (n + k) = (if k = 0 then 0 else 2 * B) ∧ T2 (n + k) = B ∧
      T3 (n + k) = (if k = m then 0 else 2 * B)) (s₁ s₂ s₃ : ℕ → ℕ)
    (hP : ∀ j < n + (m + 1), s₁ j + T1 j ≤ s₂ j ∧ s₂ j + T2 j ≤ s₃ j ∧
        s₃ j + T3 j ≤ (2 * m + 1) * B)
    (h1 : NoOv (n + (m + 1)) T1 s₁) (h2 : NoOv (n + (m + 1)) T2 s₂)
    (h3 : NoOv (n + (m + 1)) T3 s₃) (i : ℕ) (hi : i < n) (ha : 1 ≤ T2 i) :
    ∃ g < m, 2 * (g * B) + B ≤ s₂ i ∧ s₂ i + T2 i ≤ 2 * (g * B) + 2 * B := by
  rw [show (2 * m + 1) * B = 2 * (m * B) + B by ring] at hP
  have hxa : s₂ i + T2 i ≤ (2 * (m * B) + B) := by have := hP i (by omega); omega
  set Bef := (Finset.range (m + 1)).filter (fun k => s₂ (n + k) + B ≤ s₂ i) with hBef
  set Aft := (Finset.range (m + 1)).filter (fun k => ¬ s₂ (n + k) + B ≤ s₂ i) with hAft
  have hcard : Bef.card + Aft.card = m + 1 := by
    rw [hBef, hAft, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hAx : ∀ k ∈ Aft, s₂ i + T2 i ≤ s₂ (n + k) := by
    intro k hk
    simp only [hAft, Finset.mem_filter, Finset.mem_range] at hk
    have := h2 i (by omega) (n + k) (by omega) (by omega)
    rw [(hS k (by omega)).2.1] at this
    omega
  -- machine 1 bound
  have hb1 : (Bef.card - 1) * (2 * B) ≤ s₂ i - B := by
    refine le_trans (fsr_cnt Bef 0 (2 * B) (fun k => T1 (n + k)) fun k hk hk0 => ?_) ?_
    · simp only [hBef, Finset.mem_filter, Finset.mem_range] at hk
      rw [(hS k (by omega)).1, if_neg hk0]
    · refine srr_disj_sum _ (fun k => s₁ (n + k)) _ 0 _ (fun k hk => ?_) (fun k hk k' hk' hkk => ?_)
      · simp only [hBef, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk
        have := hP (n + k) (by omega)
        omega
      · simp only [hBef, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk hk'
        exact h1 (n + k) (by omega) (n + k') (by omega) (by omega)
  have hBx : 0 < Bef.card → B ≤ s₂ i := fun h => by
    obtain ⟨k, hk⟩ := Finset.card_pos.1 h
    simp only [hBef, Finset.mem_filter] at hk
    omega
  -- Aft is nonempty
  have hAne : Aft.Nonempty := by
    rw [← Finset.card_pos]
    by_contra hc
    have hBc : Bef.card = m + 1 := by omega
    have := hBx (by omega)
    rw [hBc, Nat.add_sub_cancel] at hb1
    have : 2 * (m * B) + B = m * (2 * B) + B := by ring
    omega
  have hAc : 0 < Aft.card := Finset.card_pos.2 hAne
  obtain ⟨k0, hk0⟩ := hAne
  have hlo : s₂ i + T2 i + B ≤ (2 * (m * B) + B) := by
    have := hAx k0 hk0
    simp only [hAft, Finset.mem_filter, Finset.mem_range] at hk0
    have := hP (n + k0) (by omega)
    rw [(hS k0 (by omega)).2.1] at this
    omega
  -- machine 3 bound
  have hb3 : (Aft.card - 1) * (2 * B) ≤ (2 * (m * B) + B) - (s₂ i + T2 i + B) := by
    refine le_trans (fsr_cnt Aft m (2 * B) (fun k => T3 (n + k)) fun k hk hkm => ?_) ?_
    · simp only [hAft, Finset.mem_filter, Finset.mem_range] at hk
      rw [(hS k (by omega)).2.2, if_neg hkm]
    · refine le_trans (srr_disj_sum _ (fun k => s₃ (n + k)) _ (s₂ i + T2 i + B) ((2 * (m * B) + B) - (s₂ i + T2 i + B))
        (fun k hk => ?_) (fun k hk k' hk' hkk => ?_)) le_rfl
      · have hA := hAx k (Finset.mem_of_mem_erase hk)
        simp only [hAft, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk
        have := hP (n + k) (by omega)
        rw [(hS k (by omega)).2.1] at this
        omega
      · simp only [hAft, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk hk'
        exact h3 (n + k) (by omega) (n + k') (by omega) (by omega)
  -- arithmetic
  generalize Bef.card = r at hcard hb1 hBx
  generalize Aft.card = r' at hcard hb3 hAc
  obtain ⟨e, rfl⟩ : ∃ e, r' = e + 1 := ⟨r' - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hb3
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have : (2 * (m * B) + B) = e * (2 * B) + B := by rw [show m = e by omega]; ring
    omega
  obtain ⟨g, rfl⟩ : ∃ g, r = g + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hb1
  have := hBx (by omega)
  have hm : m = g + e + 1 := by omega
  have e1 : (2 * (m * B) + B) = 2 * (g * B) + 2 * (e * B) + 3 * B := by rw [hm]; ring
  have e2 : g * (2 * B) = 2 * (g * B) := by ring
  have e3 : e * (2 * B) = 2 * (e * B) := by ring
  refine ⟨g, by omega, by omega, by omega⟩

/-- (←) A schedule gives a packing. -/
theorem fsr_bwd (n m B : ℕ) (a : ℕ → ℕ) (hm : n = 0 ∨ 1 ≤ m) (T1 T2 T3 : ℕ → ℕ)
    (hI : ∀ i < n, T1 i = 0 ∧ T2 i = a i ∧ T3 i = 0)
    (hS : ∀ k ≤ m, T1 (n + k) = (if k = 0 then 0 else 2 * B) ∧ T2 (n + k) = B ∧
      T3 (n + k) = (if k = m then 0 else 2 * B)) (s₁ s₂ s₃ : ℕ → ℕ)
    (hP : ∀ j < n + (m + 1), s₁ j + T1 j ≤ s₂ j ∧ s₂ j + T2 j ≤ s₃ j ∧
        s₃ j + T3 j ≤ (2 * m + 1) * B)
    (h1 : NoOv (n + (m + 1)) T1 s₁) (h2 : NoOv (n + (m + 1)) T2 s₂)
    (h3 : NoOv (n + (m + 1)) T3 s₃) :
    ∃ f : ℕ → ℕ, (∀ i < n, f i < m) ∧ ∀ g < m, srr_ps f g a n ≤ B := by
  have hex : ∀ i, ∃ g, i < n → g < m ∧
      (a i ≠ 0 → 2 * (g * B) + B ≤ s₂ i ∧ s₂ i + a i ≤ 2 * (g * B) + 2 * B) := by
    intro i
    by_cases hi : i < n
    · by_cases ha : a i = 0
      · exact ⟨0, fun _ => ⟨by omega, fun h => absurd ha h⟩⟩
      · obtain ⟨g, hg, hw⟩ := fsr_win n m B T1 T2 T3 hS s₁ s₂ s₃ hP h1 h2 h3 i hi
          (by rw [(hI i hi).2.1]; omega)
        rw [(hI i hi).2.1] at hw
        exact ⟨g, fun _ => ⟨hg, fun _ => hw⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hex
  refine ⟨f, fun i hi => (hf i hi).1, fun g _ => ?_⟩
  rw [srr_ps_fin, ← Finset.sum_filter_ne_zero]
  refine srr_disj_sum _ s₂ a (2 * (g * B) + B) B (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨⟨hi, rfl⟩, ha⟩ := hi
    have := (hf i hi).2 ha
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have := h2 i (by omega) j (by omega) hij
    rwa [(hI i hi.1.1).2.1, (hI j hj.1.1).2.1] at this

end Pnp.Karp.FlowShop
