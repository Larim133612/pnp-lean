import Pnp.Karp.BalBipRedC

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: a balanced biclique gives a clique

`bcr_bwd` (`2 ≤ k ≤ n`): for a complete `K_{K,K}` on `A`, `B`, the set `S = [0, n) \ A` has at
most `k` elements (`A` holds at most `P` dummies), and the pair columns in `B` (at least `K - Q = c`
of them) are distinct edges `i < j` inside `S`.  Counting (`|S|.choose 2 ≥ c = k.choose 2`) gives
`|S| = k` and that every pair of `S` is an edge.
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin SatSym Pnp.Karp.Clique

theorem bcr_bwd (k : ℕ) (rows : List (List SatSym)) (hkn : k ≤ rows.length) (hk2 : 2 ≤ k)
    (A B : Finset ℕ) (hA : A.card = bcK rows.length k) (hB : B.card = bcK rows.length k)
    (hlt : ∀ a ∈ A, a < rows.length + (bcK rows.length k - (rows.length - k)))
    (hp : ∀ a ∈ A, ∀ b ∈ B, bcEnt rows (bcK rows.length k - k * (k - 1) / 2) a b) :
    ∃ S : Finset ℕ, k ≤ S.card ∧ (∀ i ∈ S, i < rows.length) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (rows.getD i []).getD j zero = pos := by
  have hKn : rows.length - k ≤ bcK rows.length k := le_max_left _ _
  have hKc : k * (k - 1) / 2 ≤ bcK rows.length k := le_max_right _ _
  have hc : k * (k - 1) / 2 = k.choose 2 := (Nat.choose_two_right k).symm
  have hc1 : 0 < k.choose 2 := Nat.choose_pos hk2
  generalize bcK rows.length k = K at hKn hKc hA hB hlt hp
  unfold bcEnt at hp
  generalize hn : rows.length = n at hkn hKn hlt hp ⊢
  rw [hc] at hKc hp
  -- the real vertices outside `A`
  let S := Finset.range n \ A
  have hSn : ∀ i ∈ S, i < n := fun i hi => Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have hSk : S.card ≤ k := by
    have h1 : A ⊆ (A ∩ Finset.range n) ∪ Finset.Ico n (n + (K - (n - k))) := by
      intro a ha
      by_cases h : a < n
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, Finset.mem_range.mpr h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hlt a ha⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico, hA] at h2
    have h3 : S.card = n - (A ∩ Finset.range n).card := by
      rw [Finset.card_sdiff, Finset.card_range]
    omega
  obtain ⟨a0, ha0⟩ : A.Nonempty := by
    rw [← Finset.card_pos]; omega
  -- the pair columns of `B`
  let Bp := B.filter (· < n * n)
  have hBp : k.choose 2 ≤ Bp.card := by
    have h1 : B ⊆ Bp ∪ Finset.Ico (n * n) (n * n + (K - k.choose 2)) := by
      intro b hb
      by_cases h : b < n * n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h⟩)
      · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ?_)
        rcases hp a0 ha0 b hb with h' | h'
        · exact absurd h'.1 h
        · exact h'
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico, hB] at h2
    omega
  let f : ℕ → ℕ × ℕ := fun b => (b / n, b % n)
  have hmaps : ∀ b ∈ Bp, f b ∈ bcPairs S := by
    intro b hb
    obtain ⟨hbB, hbn⟩ := Finset.mem_filter.mp hb
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hbn
      · exact h
    have hent : ∀ a ∈ A, a ≠ b / n ∧ a ≠ b % n := by
      intro a ha
      rcases hp a ha b hbB with h | h
      · exact ⟨h.2.2.2.1, h.2.2.2.2⟩
      · omega
    have hlt' : b / n < b % n := by
      rcases hp a0 ha0 b hbB with h | h
      · exact h.2.1
      · omega
    rw [bcr_mem_pairs]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ?_, fun h => (hent _ h).1 rfl⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn0), fun h => (hent _ h).2 rfl⟩,
      hlt'⟩
    exact (Nat.div_lt_iff_lt_mul hn0).mpr hbn
  have hinj : Set.InjOn f Bp := by
    intro b _ b' _ h
    simp only [f, Prod.mk.injEq] at h
    rw [← Nat.div_add_mod' b n, ← Nat.div_add_mod' b' n, h.1, h.2]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [bcr_card_pairs] at hcard
  have hSk' : k ≤ S.card := by
    by_contra h
    have := bcr_choose_lt S.card k (by omega) hk2
    omega
  have himg : Bp.image f = bcPairs S := by
    refine Finset.eq_of_subset_of_card_le (fun p hp' => ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp'
      exact hmaps b hb
    · rw [Finset.card_image_of_injOn hinj, bcr_card_pairs]
      have : S.card = k := le_antisymm hSk hSk'
      rw [this]; exact hBp
  have hedge : ∀ i ∈ S, ∀ j ∈ S, i < j → edge rows i j := by
    intro i hi j hj hij
    have hm : (i, j) ∈ Bp.image f := by
      rw [himg, bcr_mem_pairs]; exact ⟨hi, hj, hij⟩
    obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp hm
    simp only [f, Prod.mk.injEq] at hfb
    obtain ⟨hbB, hbn⟩ := Finset.mem_filter.mp hb
    rcases hp a0 ha0 b hbB with h | h
    · rw [← hfb.1, ← hfb.2]; exact h.2.2.1
    · omega
  refine ⟨S, hSk', hSn, fun i hi j hj hij => ?_⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (hedge i hi j hj h).1
  · exact (hedge j hj i hi h).2

end Pnp.Karp.BalBip
