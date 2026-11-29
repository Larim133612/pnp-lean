import Pnp.Karp.Ham

/-!
# RURAL POSTMAN reduction: the combinatorial core of the backward direction

`rr_core`: let `g : ℕ → ℕ` be `L`-periodic (the gadget sequence `τ_i / 2` of a closed walk of
length `L ≤ 2N`) with values `< N`, such that every `v < N` has an "internal" step
`g a = g (a+1) = v`, and every "change" step `g i ≠ g (i+1)` is an `adj`-edge.  Then there is a
Hamiltonian cycle for `adj` on `N ≥ 2` vertices.  Every value has an internal step and a change
step out of it, so `L = 2N` and both maps are bijections; hence internal and change steps
alternate, and `σ_k = g (2k + c)` is the cycle.
-/

namespace Pnp.Karp.RPP

open Pnp.Karp.Ham

theorem rr_mod_ne {L : ℕ} (hL : 2 ≤ L) (i : ℕ) : i % L ≠ (i + 1) % L := by
  rw [← Nat.mod_add_mod]
  have := Nat.mod_lt i (by omega : 0 < L)
  by_cases h : i % L + 1 < L
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show i % L + 1 = L by omega, Nat.mod_self]; omega

theorem rr_core {N L : ℕ} {g : ℕ → ℕ} {adj : ℕ → ℕ → Prop} (hN : 2 ≤ N) (hL : L ≤ 2 * N)
    (hg : ∀ i, g (i % L) = g i) (hlt : ∀ i, g i < N)
    (F1 : ∀ v < N, ∃ a < L, g a = v ∧ g (a + 1) = v)
    (hstep : ∀ i, g i ≠ g (i + 1) → adj (g i) (g (i + 1))) :
    ∃ σ, IsHamCycle N adj σ := by
  have hs1 : ∀ i, g (i % L + 1) = g (i + 1) := fun i => by rw [← hg, Nat.mod_add_mod, hg]
  have F2 : ∀ v < N, ∃ b < L, g b = v ∧ g (b + 1) ≠ v := by
    intro v hv
    by_contra h
    push Not at h
    obtain ⟨a, haL, ha1, -⟩ := F1 v hv
    have hall : ∀ k, g (a + k) = v := by
      intro k
      induction k with
      | zero => exact ha1
      | succ k ih =>
        have := h ((a + k) % L) (Nat.mod_lt _ (by omega)) (by rw [hg]; exact ih)
        rwa [hs1] at this
    obtain ⟨a', ha'L, ha'1, -⟩ := F1 (if v = 0 then 1 else 0) (by split_ifs <;> omega)
    have e := hall (a' + L - a)
    rw [show a + (a' + L - a) = a' % L + L by rw [Nat.mod_eq_of_lt ha'L]; omega,
      ← hg, Nat.add_mod_right, hg] at e
    rw [hg, ha'1] at e
    split_ifs at e <;> omega
  choose! fa hfaL hfa1 hfa2 using F1
  choose! fb hfbL hfb1 hfb2 using F2
  classical
  set I := (Finset.range L).filter (fun i => g i = g (i + 1)) with hI
  set C := (Finset.range L).filter (fun i => ¬ g i = g (i + 1)) with hC
  have hIC : I.card + C.card = L := by
    rw [hI, hC, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hsubI : (Finset.range N).image fa ⊆ I := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_range] at hv
    simp only [hI, Finset.mem_filter, Finset.mem_range]
    exact ⟨hfaL v hv, by rw [hfa1 v hv, hfa2 v hv]⟩
  have hsubC : (Finset.range N).image fb ⊆ C := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_range] at hv
    simp only [hC, Finset.mem_filter, Finset.mem_range]
    exact ⟨hfbL v hv, by rw [hfb1 v hv]; exact fun h => hfb2 v hv h.symm⟩
  have hcardA : ((Finset.range N).image fa).card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    rw [Finset.coe_range, Set.mem_Iio] at hx hy
    rw [← hfa1 x hx, ← hfa1 y hy, hxy]
  have hcardB : ((Finset.range N).image fb).card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    rw [Finset.coe_range, Set.mem_Iio] at hx hy
    rw [← hfb1 x hx, ← hfb1 y hy, hxy]
  have c1 := Finset.card_le_card hsubI
  have c2 := Finset.card_le_card hsubC
  have hL2 : L = 2 * N := by omega
  have eI := Finset.eq_of_subset_of_card_le hsubI (by omega)
  have eC := Finset.eq_of_subset_of_card_le hsubC (by omega)
  have U1 : ∀ i, g i = g (i + 1) → i % L = fa (g i) := by
    intro i h
    have hm : i % L ∈ I := by
      simp only [hI, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), by rw [hg, hs1]; exact h⟩
    rw [← eI] at hm
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range] at hv
    rw [← hv', ← hg, ← hv', hfa1 v hv]
  have U2 : ∀ i, g i ≠ g (i + 1) → i % L = fb (g i) := by
    intro i h
    have hm : i % L ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), by rw [hg, hs1]; exact h⟩
    rw [← eC] at hm
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range] at hv
    rw [← hv', ← hg, ← hv', hfb1 v hv]
  have A1 : ∀ i, g i = g (i + 1) → g (i + 1) ≠ g (i + 2) := by
    intro i h h'
    have e1 := U1 i h
    have e2 := U1 (i + 1) h'
    rw [← h] at e2
    exact rr_mod_ne (by omega) i (e1.trans e2.symm)
  have A2 : ∀ i, g i ≠ g (i + 1) → g (i + 1) = g (i + 2) := by
    intro i h
    by_contra h'
    have hu : g (i + 1) < N := hlt _
    have e1 := U2 (i + 1) h'
    have ha := A1 (fa (g (i + 1))) (by rw [hfa1 _ hu, hfa2 _ hu])
    have e2 := U2 _ ha
    rw [hfa2 _ hu] at e2
    have hm : i % L = fa (g (i + 1)) % L :=
      Nat.ModEq.add_right_cancel' 1 (e1.trans e2.symm)
    rw [Nat.mod_eq_of_lt (hfaL _ hu)] at hm
    apply h
    rw [← hg, hm, hfa1 _ hu]
  set c := if g 0 = g 1 then 0 else 1 with hcdef
  have hc1 : c ≤ 1 := by rw [hcdef]; split_ifs <;> omega
  have hc : g c = g (c + 1) := by
    rw [hcdef]; split_ifs with h
    · exact h
    · exact A2 0 h
  have hk : ∀ k, g (2 * k + c) = g (2 * k + c + 1) := by
    intro k
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      have := A2 _ (A1 _ ih)
      rw [show 2 * (k + 1) + c = 2 * k + c + 1 + 1 by ring]
      exact this
  have hnext : ∀ k, g (2 * k + c + 1) ≠ g (2 * k + c + 2) := fun k => A1 _ (hk k)
  refine ⟨(List.range N).map (fun k => g (2 * k + c)), ?_, ?_⟩
  · have hnd : ((List.range N).map (fun k => g (2 * k + c))).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      rw [List.mem_range] at hx hy
      have e1 := U1 _ (hk x)
      have e2 := U1 _ (hk y)
      rw [hxy, ← e2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1
      omega
    refine (hnd.subperm fun x hx => ?_).perm_of_length_le (by simp)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hlt _)
  · intro i hi
    rw [List.length_map, List.length_range] at hi
    rw [List.length_map, List.length_range,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt (i + 1) (by omega : 0 < N)),
      List.getElem_map, List.getElem_range]
    have e : g (2 * ((i + 1) % N) + c) = g (2 * i + c + 2) := by
      rw [← hg, ← hg (2 * i + c + 2), hL2, ← Nat.mul_mod_mul_left, Nat.mod_add_mod,
        show 2 * (i + 1) + c = 2 * i + c + 2 by ring]
    rw [e, hk i]
    exact hstep _ (hnext i)

end Pnp.Karp.RPP
