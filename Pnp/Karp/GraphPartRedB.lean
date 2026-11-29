import Pnp.Karp.GraphPartRedA

/-!
# GRAPH PARTITIONING: counting the cut pairs of the complete graph

For a class map `c` on `[0, N)` with class sizes `sz c N p = #{q < N | c q = c p}`:

* `gpr_two_D`: twice the number of pairs `p < q < N` with `c p ≠ c q` is `Σ_{p < N} (N - sz p)`
  (ordered pairs, by symmetry);
* `gpr_low`: if every class has at most `B` vertices this is at least `N (N - B)`, with equality
  only if `N - sz p = N - B` for every `p < N`.
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The size of the class of `p` in `[0, N)`. -/
def sz (c : ℕ → ℕ) (N p : ℕ) : ℕ := ((Finset.range N).filter (fun u => c u = c p)).card

theorem gpr_lsum (f : ℕ → ℕ) (N : ℕ) : ((List.range N).map f).sum = ∑ p ∈ Finset.range N, f p := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem gpr_pairs_count (g : ℕ → ℕ → Bool) (N : ℕ) :
    (pairsL 0 N).countP (fun x => g x.1 x.2) =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, if p < q ∧ g p q = true then 1 else 0 := by
  unfold pairsL
  rw [List.countP_flatMap]
  simp only [Function.comp_def, List.countP_map, List.countP_filter, zero_add]
  rw [gpr_lsum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.countP_eq_length_filter]
  have := gpr_len_filter (fun q => p < q ∧ g p q = true) N
  rw [Finset.card_filter] at this
  rw [← this]
  congr 2
  funext q
  simp [Bool.and_comm]

theorem gpr_two_D (c : ℕ → ℕ) (N : ℕ) :
    2 * (pairsL 0 N).countP (fun x => decide (c x.1 ≠ c x.2)) =
      ∑ p ∈ Finset.range N, (N - sz c N p) := by
  rw [gpr_pairs_count (fun u v => decide (c u ≠ c v))]
  simp only [decide_eq_true_eq]
  have hsym : (∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, if p < q ∧ c p ≠ c q then 1 else 0) =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, if q < p ∧ c p ≠ c q then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : c p = c q <;> simp [h, eq_comm]
  rw [two_mul]
  conv_lhs => rw [hsym]
  nth_rewrite 2 [← hsym]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  have hN : ∑ q ∈ Finset.range N, ((if q < p ∧ c p ≠ c q then 1 else 0) +
      (if p < q ∧ c p ≠ c q then 1 else 0)) + sz c N p = N := by
    rw [sz, Finset.card_filter, ← Finset.sum_add_distrib]
    rw [show N = ∑ q ∈ Finset.range N, 1 by simp]
    refine Finset.sum_congr (by simp) fun q _ => ?_
    by_cases h : c q = c p
    · simp [h]
    · have h' : c p ≠ c q := fun e => h e.symm
      have : q ≠ p := fun e => h (by rw [e])
      rcases Nat.lt_or_gt_of_ne this with hq | hq
      · simp [h, h', hq, show ¬ p < q by omega]
      · simp [h, h', hq, show ¬ q < p by omega]
  omega

theorem gpr_sz_le (c : ℕ → ℕ) (N p : ℕ) : sz c N p ≤ N := by
  unfold sz
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem gpr_sz_pos (c : ℕ → ℕ) {N p : ℕ} (hp : p < N) : 1 ≤ sz c N p := by
  unfold sz
  exact Finset.card_pos.mpr ⟨p, by simp [hp]⟩

theorem gpr_low (c : ℕ → ℕ) (N B : ℕ) (h : ∀ p < N, sz c N p ≤ B) :
    N * (N - B) ≤ ∑ p ∈ Finset.range N, (N - sz c N p) ∧
      (∑ p ∈ Finset.range N, (N - sz c N p) = N * (N - B) → ∀ p < N, N - sz c N p = N - B) := by
  have hle : ∀ p ∈ Finset.range N, N - B ≤ N - sz c N p := by
    intro p hp
    have := h p (by simpa using hp)
    omega
  have hs : ∑ p ∈ Finset.range N, (N - B) = N * (N - B) := by simp
  refine ⟨hs ▸ Finset.sum_le_sum hle, fun he p hp => ?_⟩
  rw [← hs] at he
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 he.symm p (by simpa using hp)).symm

end Pnp.Karp.GraphPart
