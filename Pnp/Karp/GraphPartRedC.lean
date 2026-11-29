import Pnp.Karp.GraphPartRedB

/-!
# GRAPH PARTITIONING: the groups of the items

Vertex `q < N` lies in the group `grpOf I q` (the item `i` with `oᵢ ≤ q < oᵢ + aᵢ`,
`oᵢ = off I i` the prefix sums).

* `gpr_unSum_count`: `unSum I h j` counts the vertices whose group is mapped to `j` by `h`;
* `gpr_grpL_same`: the doubled pairs join vertices of the same group;
* `gpr_const_grp`: a class map not splitting any doubled pair is constant on the groups;
* `gpr_unSum_congr`: `unSum` only depends on which items are mapped to the given group.
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The group (item) of vertex `v`. -/
def grpOf : List (List SatSym) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, v => if v < r.length then 0 else grpOf rs (v - r.length) + 1

/-- The first vertex of group `i`. -/
def off (I : List (List SatSym)) (i : ℕ) : ℕ := ((I.take i).map List.length).sum

theorem gpr_unSum_count (j : ℕ) : ∀ (I : List (List SatSym)) (h : ℕ → ℕ),
    (List.range (I.map List.length).sum).countP (fun q => decide (h (grpOf I q) = j)) =
      unSum I h j
  | [], _ => by simp [unSum]
  | r :: rs, h => by
    have ih := gpr_unSum_count j rs (fun i => h (i + 1))
    simp only [List.map_cons, List.sum_cons, unSum]
    rw [List.range_add, List.countP_append, List.countP_map, ← ih]
    congr 1
    · have hc : ∀ q ∈ List.range r.length, decide (h (grpOf (r :: rs) q) = j) = decide (h 0 = j) := by
        intro q hq
        rw [List.mem_range] at hq
        simp [grpOf, hq]
      rw [List.countP_congr (q := fun _ => decide (h 0 = j)) (fun q hq => by rw [hc q hq])]
      by_cases hj : h 0 = j
      · simp [hj]
      · simp [hj]
    · congr 1
      funext q
      simp [grpOf]

theorem gpr_grpOf_lt : ∀ (I : List (List SatSym)) (q : ℕ), q < (I.map List.length).sum →
    grpOf I q < I.length
  | [], q, h => by simp at h
  | r :: rs, q, h => by
    simp only [List.map_cons, List.sum_cons] at h
    unfold grpOf
    split
    · simp
    · have := gpr_grpOf_lt rs (q - r.length) (by omega)
      simp; omega

theorem gpr_grpL_same : ∀ (o : ℕ) (I : List (List SatSym)) (x : ℕ × ℕ), x ∈ grpL o I →
    grpOf I (x.1 - o) = grpOf I (x.2 - o)
  | _, [], x, h => by simp [grpL] at h
  | o, r :: rs, x, h => by
    rw [grpL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p, q, hpq, hq, rfl⟩ := gpr_pairsL_mem h
      simp [grpOf, show p < r.length by omega, hq]
    · have ih := gpr_grpL_same _ rs x h
      have hm := gpr_grpL_mem _ rs x h
      simp only [grpOf, show ¬ x.1 - o < r.length by omega, show ¬ x.2 - o < r.length by omega,
        if_false]
      rw [show x.1 - o - r.length = x.1 - (o + r.length) by omega,
        show x.2 - o - r.length = x.2 - (o + r.length) by omega, ih]

theorem gpr_const_grp (c : ℕ → ℕ) : ∀ (o : ℕ) (I : List (List SatSym)),
    (∀ x ∈ grpL o I, c x.1 = c x.2) →
    ∀ q < (I.map List.length).sum, c (o + q) = c (o + off I (grpOf I q))
  | _, [], _, q, h => by simp at h
  | o, r :: rs, hc, q, hq => by
    simp only [List.map_cons, List.sum_cons] at hq
    by_cases hr : q < r.length
    · simp only [grpOf, hr, if_true, off, List.take_zero, List.map_nil, List.sum_nil, add_zero]
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp
      · have := hc (o + 0, o + q) (by rw [grpL]; exact List.mem_append_left _ (gpr_mem_pairsL hq0 hr))
        simpa using this.symm
    · have ih := gpr_const_grp c (o + r.length) rs
        (fun x hx => hc x (by rw [grpL]; exact List.mem_append_right _ hx)) (q - r.length) (by omega)
      simp only [grpOf, hr, if_false, off, List.take_succ_cons, List.map_cons, List.sum_cons]
      unfold off at ih
      rw [show o + q = o + r.length + (q - r.length) by omega, ih, Nat.add_assoc]

theorem gpr_off_lt : ∀ (I : List (List SatSym)), (∀ r ∈ I, 0 < r.length) →
    ∀ i < I.length, off I i < (I.map List.length).sum
  | [], _, i, h => by simp at h
  | r :: rs, hp, i, hi => by
    have h0 := hp r (by simp)
    simp only [List.map_cons, List.sum_cons]
    rcases i with _ | i
    · simp [off]; omega
    · have := gpr_off_lt rs (fun r' hr' => hp r' (by simp [hr'])) i (by simpa using hi)
      simp only [off, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem gpr_unSum_congr : ∀ (I : List (List SatSym)) (f f' : ℕ → ℕ) (g g' : ℕ),
    (∀ i < I.length, (f i = g ↔ f' i = g')) → unSum I f g = unSum I f' g'
  | [], _, _, _, _, _ => rfl
  | r :: rs, f, f', g, g', h => by
    simp only [unSum]
    rw [gpr_unSum_congr rs _ _ g g' fun i hi => h (i + 1) (by simp; omega)]
    have := h 0 (by simp)
    by_cases h1 : f 0 = g
    · simp [h1, this.1 h1]
    · simp [h1, show ¬ f' 0 = g' from fun e => h1 (this.2 e)]

end Pnp.Karp.GraphPart
