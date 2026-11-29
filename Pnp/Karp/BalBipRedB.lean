import Pnp.Karp.BalBipRedA

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: counting pairs

* `bcPairs S`: the ordered pairs `(i, j)` of `S` with `i < j`; `bcr_card_pairs`: there are
  `|S|.choose 2` of them;
* `bcr_choose_lt`: `s.choose 2 < k.choose 2` for `s < k`, `2 ≤ k`;
* `bcr_col_inj`: the pair columns `i * n + j` (`j < n`) are pairwise distinct.
-/

namespace Pnp.Karp.BalBip

/-- The pairs `(i, j)` of `S` with `i < j`. -/
def bcPairs (S : Finset ℕ) : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 < p.2)

theorem bcr_mem_pairs (S : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ bcPairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
  simp [bcPairs, and_assoc]

theorem bcr_card_pairs (S : Finset ℕ) : (bcPairs S).card = S.card.choose 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp [bcPairs]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have heq : bcPairs (insert a s) = bcPairs s ∪ s.image (fun i => (i, a)) := by
      ext ⟨i, j⟩
      simp only [bcr_mem_pairs, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hi, hj, hij⟩
        rcases hj with rfl | hj
        · rcases hi with rfl | hi
          · exact absurd hij (lt_irrefl _)
          · exact Or.inr ⟨i, hi, rfl, rfl⟩
        · rcases hi with rfl | hi
          · exact absurd (hlt j hj) (not_lt.mpr hij.le)
          · exact Or.inl ⟨hi, hj, hij⟩
      · rintro (⟨hi, hj, hij⟩ | ⟨x, hx, rfl, rfl⟩)
        · exact ⟨Or.inr hi, Or.inr hj, hij⟩
        · exact ⟨Or.inr hx, Or.inl rfl, hlt x hx⟩
    have hdisj : Disjoint (bcPairs s) (s.image (fun i => (i, a))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at hx
      obtain ⟨-, hj, -⟩ := (bcr_mem_pairs _ _).mp h1
      exact ha (hx.2 ▸ hj)
    rw [heq, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
      Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

theorem bcr_choose_lt (s k : ℕ) (hs : s < k) (hk : 2 ≤ k) : s.choose 2 < k.choose 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [Nat.choose_zero_succ]
    exact Nat.choose_pos hk
  · have h1 : (s + 1).choose 2 = s.choose 2 + s := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    have h2 : (s + 1).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hs
    omega

theorem bcr_col_inj (n : ℕ) (p q : ℕ × ℕ) (hp : p.2 < n) (hq : q.2 < n)
    (h : p.1 * n + p.2 = q.1 * n + q.2) : p = q := by
  have h1 := bcr_div n p.1 p.2 hp
  have h2 := bcr_mod n p.1 p.2 hp
  rw [h, bcr_div n q.1 q.2 hq] at h1
  rw [h, bcr_mod n q.1 q.2 hq] at h2
  exact Prod.ext h1.symm h2.symm

end Pnp.Karp.BalBip
