import Pnp.Karp.BalBipRedB

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: a clique gives a balanced biclique

`bcr_fwd`: from a clique `S` with `k ≤ |S|` (`k ≤ n`) pick `T ⊆ S` with `|T| = k`; then
`A = ([0, n) \ T) ∪ [n, n + P)` and `B` = the edge columns of `T` plus all `Q` dummy columns form
a complete `K_{K,K}`.
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin SatSym Pnp.Karp.Clique

theorem bcr_fwd (k : ℕ) (rows : List (List SatSym)) (hkn : k ≤ rows.length) (S : Finset ℕ)
    (hk : k ≤ S.card) (hS : ∀ i ∈ S, i < rows.length)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (rows.getD i []).getD j zero = pos) :
    ∃ A B : Finset ℕ, A.card = bcK rows.length k ∧
      B.card = bcK rows.length k ∧
      (∀ a ∈ A, a < rows.length + (bcK rows.length k - (rows.length - k))) ∧
      ∀ a ∈ A, ∀ b ∈ B, bcEnt rows (bcK rows.length k - k * (k - 1) / 2) a b := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hk
  have hKn : rows.length - k ≤ bcK rows.length k := le_max_left _ _
  have hKc : k * (k - 1) / 2 ≤ bcK rows.length k := le_max_right _ _
  generalize bcK rows.length k = K at hKn hKc ⊢
  generalize hn : rows.length = n at hkn hS hp ⊢
  have hTn : ∀ i ∈ T, i < n := fun i hi => hS i (hTS hi)
  have hTr : T ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hTn i hi)
  refine ⟨(Finset.range n \ T) ∪ Finset.Ico n (n + (K - (n - k))),
    (bcPairs T).image (fun p => p.1 * n + p.2) ∪
      (Finset.range (K - k * (k - 1) / 2)).image (n * n + ·), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_sdiff_of_subset hTr, Finset.card_range, hT,
      Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]
      intro a ha hb
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
      have := (Finset.mem_Ico.mp hb).1
      omega
  · have hlt : ∀ p ∈ bcPairs T, p.1 * n + p.2 < n * n := by
      intro p hp'
      obtain ⟨h1, h2, -⟩ := (bcr_mem_pairs _ _).mp hp'
      have a1 := hTn _ h1
      have a2 := hTn _ h2
      nlinarith
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, bcr_card_pairs, hT,
      Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range,
      Nat.choose_two_right]
    · omega
    · intro p hp' q hq' h
      exact bcr_col_inj n p q (hTn _ ((bcr_mem_pairs _ _).mp hp').2.1)
        (hTn _ ((bcr_mem_pairs _ _).mp hq').2.1) h
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hb1
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hb2
      have := hlt p hp'
      omega
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · have := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
      omega
    · exact (Finset.mem_Ico.mp ha).2
  · intro a ha b hb
    unfold bcEnt
    rw [hn]
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hi, hj, hlt⟩ := (bcr_mem_pairs _ _).mp hij
      dsimp only at hi hj hlt ⊢
      have hin := hTn _ hi
      have hjn := hTn _ hj
      rw [bcr_div n i j hjn, bcr_mod n i j hjn]
      have hai : a ≠ i ∧ a ≠ j := by
        rcases Finset.mem_union.mp ha with ha | ha
        · have := (Finset.mem_sdiff.mp ha).2
          exact ⟨fun e => this (e ▸ hi), fun e => this (e ▸ hj)⟩
        · have := (Finset.mem_Ico.mp ha).1
          omega
      refine Or.inl ⟨by nlinarith, hlt, ⟨?_, ?_⟩, hai⟩
      · exact hp i (hTS hi) j (hTS hj) (Nat.ne_of_lt hlt)
      · exact hp j (hTS hj) i (hTS hi) (Nat.ne_of_gt hlt)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      have := Finset.mem_range.mp ht
      right; omega

end Pnp.Karp.BalBip
