import Mathlib

/-!
# One-processor bounds for weighted completion time with weight = length

For tasks `i < n` with length = weight `a i`, the tasks on processor `k` (`p i = k`):
* `wcl_lb`: if they do not overlap (start times `s`), then
  `S² + Σ a² ≤ 2 Σ a (s + a)`, where `S = Σ a` over these tasks;
* `wcl_s`, `wcl_dis`, `wcl_eq`: running them back to back in index order from time `0`
  achieves equality.
-/

namespace Pnp.Karp.WCT

open Finset

theorem wcl_pack (U : Finset ℕ) (a s : ℕ → ℕ) (t : ℕ) (hU : ∀ j ∈ U, s j + a j ≤ t)
    (hdis : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → s i + a i ≤ s j ∨ s j + a j ≤ s i) :
    ∑ j ∈ U, a j ≤ t := by
  have hc : ∑ j ∈ U, a j = (U.biUnion fun j => Ico (s j) (s j + a j)).card := by
    rw [card_biUnion]
    · simp
    · intro i hi j hj hij
      rcases hdis i hi j hj hij with h | h
      · exact Finset.disjoint_left.2 fun x hx hx' => by simp at hx hx'; omega
      · exact Finset.disjoint_left.2 fun x hx hx' => by simp at hx hx'; omega
  rw [hc]
  calc _ ≤ (range t).card := card_le_card (by
          intro x hx
          simp only [mem_biUnion, mem_Ico] at hx
          obtain ⟨j, hj, h1, h2⟩ := hx
          have := hU j hj
          simp; omega)
    _ = t := card_range t

theorem wcl_lb (n k : ℕ) (a s p : ℕ → ℕ)
    (hdis : ∀ i < n, ∀ j < n, i ≠ j → p i = k → p j = k →
      s i + a i ≤ s j ∨ s j + a j ≤ s i) :
    (∑ i ∈ (range n).filter (fun i => p i = k), a i) ^ 2 +
        ∑ i ∈ (range n).filter (fun i => p i = k), a i ^ 2 ≤
      2 * ∑ i ∈ (range n).filter (fun i => p i = k), a i * (s i + a i) := by
  set T := (range n).filter (fun i => p i = k) with hT
  have hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → s i + a i ≤ s j ∨ s j + a j ≤ s i := by
    intro i hi j hj hij
    simp only [hT, mem_filter, mem_range] at hi hj
    exact hdis i hi.1 j hj.1 hij hi.2 hj.2
  have hB : ∀ i ∈ T, ∑ j ∈ T, (if j ≠ i ∧ s j + a j ≤ s i then a j else 0) ≤ s i := by
    intro i _
    rw [← sum_filter]
    apply wcl_pack
    · intro j hj; exact (mem_filter.1 hj).2.2
    · intro x hx y hy; exact hd x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
  have hpt : ∀ i ∈ T, ∀ j ∈ T, a i * a j ≤ (if i = j then a i * a j else 0) +
      (if j ≠ i ∧ s j + a j ≤ s i then a i * a j else 0) +
      (if i ≠ j ∧ s i + a i ≤ s j then a i * a j else 0) := by
    intro i hi j hj
    generalize a i * a j = m
    by_cases h : i = j
    · simp [h]
    · rcases hd i hi j hj h with h1 | h1 <;> split_ifs <;> omega
  have hsw : ∑ i ∈ T, ∑ j ∈ T, (if i ≠ j ∧ s i + a i ≤ s j then a i * a j else 0) =
      ∑ i ∈ T, ∑ j ∈ T, (if j ≠ i ∧ s j + a j ≤ s i then a i * a j else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have hfac : ∑ i ∈ T, ∑ j ∈ T, (if j ≠ i ∧ s j + a j ≤ s i then a i * a j else 0) =
      ∑ i ∈ T, a i * ∑ j ∈ T, (if j ≠ i ∧ s j + a j ≤ s i then a j else 0) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  calc (∑ i ∈ T, a i) ^ 2 + ∑ i ∈ T, a i ^ 2
      = ∑ i ∈ T, ∑ j ∈ T, a i * a j + ∑ i ∈ T, a i ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ((if i = j then a i * a j else 0) +
          (if j ≠ i ∧ s j + a j ≤ s i then a i * a j else 0) +
          (if i ≠ j ∧ s i + a i ≤ s j then a i * a j else 0)) + ∑ i ∈ T, a i ^ 2 := by
        gcongr with i hi j hj
        exact hpt i hi j hj
    _ = 2 * ∑ i ∈ T, a i ^ 2 + 2 * ∑ i ∈ T, a i *
          ∑ j ∈ T, (if j ≠ i ∧ s j + a j ≤ s i then a j else 0) := by
        simp only [sum_add_distrib]
        rw [hsw, hfac]
        have : ∑ i ∈ T, ∑ j ∈ T, (if i = j then a i * a j else 0) = ∑ i ∈ T, a i ^ 2 := by
          refine sum_congr rfl fun i hi => ?_
          rw [sum_ite_eq, if_pos hi, sq]
        rw [this]; ring
    _ ≤ 2 * ∑ i ∈ T, a i ^ 2 + 2 * ∑ i ∈ T, a i * s i := by
        gcongr with i hi
        exact hB i hi
    _ = 2 * ∑ i ∈ T, a i * (s i + a i) := by
        rw [← mul_add, ← sum_add_distrib]
        congr 1; refine sum_congr rfl fun i _ => ?_; ring

/-- Back-to-back start times in index order on each processor. -/
def wcl_s (a p : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ (range i).filter (fun j => p j = p i), a j

theorem wcl_lt (a p : ℕ → ℕ) (i j : ℕ) (hij : i < j) (hp : p i = p j) :
    wcl_s a p i + a i ≤ wcl_s a p j := by
  unfold wcl_s
  rw [hp, add_comm, ← sum_insert (s := (range i).filter (fun l => p l = p j)) (by simp)]
  apply sum_le_sum_of_subset
  intro x hx
  simp only [mem_insert, mem_filter, mem_range] at hx ⊢
  rcases hx with rfl | hx
  · exact ⟨hij, hp⟩
  · exact ⟨by omega, hx.2⟩

theorem wcl_dis (a p : ℕ → ℕ) (i j : ℕ) (hij : i ≠ j) (hp : p i = p j) :
    wcl_s a p i + a i ≤ wcl_s a p j ∨ wcl_s a p j + a j ≤ wcl_s a p i := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Or.inl (wcl_lt a p i j h hp)
  · exact Or.inr (wcl_lt a p j i h hp.symm)

theorem wcl_eq (n k : ℕ) (a p : ℕ → ℕ) :
    (∑ i ∈ (range n).filter (fun i => p i = k), a i) ^ 2 +
        ∑ i ∈ (range n).filter (fun i => p i = k), a i ^ 2 =
      2 * ∑ i ∈ (range n).filter (fun i => p i = k), a i * (wcl_s a p i + a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · have hn : n ∉ (range n).filter (fun i => p i = k) := by simp
      rw [sum_insert hn, sum_insert hn, sum_insert hn]
      have hw : wcl_s a p n = ∑ i ∈ (range n).filter (fun i => p i = k), a i := by
        unfold wcl_s; rw [h]
      rw [hw, mul_add 2 _ (∑ i ∈ _, _), ← ih]
      ring
    · exact ih
end Pnp.Karp.WCT
