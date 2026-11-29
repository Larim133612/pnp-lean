import Pnp.Karp.BalBip

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: rows and entries of the reduction instance

* `bcr_flat`: the pair-column part of `bcRow` as a single map over `range (n * n)`;
* `bcr_entry`: the entry `(u, b)` of the instance is `pos` iff `b` is an edge column `i * n + j`
  (`i < j`, `{i, j}` an edge, `u ∉ {i, j}`) or a dummy column;
* `bcr_clauses`: the rows of `BCW k rows`;
* `bcr_lang`: `BCLang (BCW k rows)` restated with these entries.
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin SatSym Pnp.Karp.Clique

theorem bcr_div (n i j : ℕ) (hj : j < n) : (i * n + j) / n = i := by
  have hn : 0 < n := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]

theorem bcr_mod (n i j : ℕ) (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem bcr_flat {α : Type} (f : ℕ → ℕ → α) (n : ℕ) : ∀ m : ℕ,
    (List.range m).flatMap (fun i => (List.range n).map (f i)) =
      (List.range (m * n)).map (fun b => f (b / n) (b % n))
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, bcr_flat f n m, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < n := List.mem_range.mp hj
    simp only [Function.comp, Nat.add_comm (m * n) j]
    rw [Nat.add_comm, bcr_div n m j hj', bcr_mod n m j hj']

/-- The entry predicate of the instance. -/
def bcEnt (rows : List (List SatSym)) (Q u b : ℕ) : Prop :=
  (b < rows.length * rows.length ∧ b / rows.length < b % rows.length ∧
      edge rows (b / rows.length) (b % rows.length) ∧ u ≠ b / rows.length ∧
      u ≠ b % rows.length) ∨
    (rows.length * rows.length ≤ b ∧ b < rows.length * rows.length + Q)

theorem bcr_entry (rows : List (List SatSym)) (Q u b : ℕ) :
    (bcRow rows Q u).getD b zero = pos ↔ bcEnt rows Q u b := by
  unfold bcRow bcEnt
  rw [bcr_flat (fun i j => if i < j ∧ edge rows i j ∧ u ≠ i ∧ u ≠ j then pos else zero)]
  simp only [List.getD_eq_getElem?_getD]
  by_cases hb : b < rows.length * rows.length
  · rw [List.getElem?_append_left (by simpa using hb)]
    simp only [List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]
    constructor
    · intro h
      left
      refine ⟨hb, ?_⟩
      by_contra hc
      rw [if_neg hc] at h
      cases h
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · rw [if_pos h]
      · omega
  · rw [List.getElem?_append_right (by simpa using hb)]
    simp only [List.length_map, List.length_range, List.getElem?_replicate]
    by_cases hq : b - rows.length * rows.length < Q
    · simp only [hq, if_true, Option.getD_some, true_iff]
      right; omega
    · simp only [hq, if_false, Option.getD_none]
      constructor
      · intro h; cases h
      · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> omega

theorem bcr_row_sep (rows : List (List SatSym)) (Q u : ℕ) : sep ∉ bcRow rows Q u := by
  unfold bcRow
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_replicate, not_or,
    not_exists, not_and]
  refine ⟨fun i _ j _ h => ?_, fun _ h => by cases h⟩
  split at h <;> cases h

theorem bcr_clauses (k : ℕ) (rows : List (List SatSym)) :
    clauses (BCW k rows) = List.replicate (bcK rows.length k) zero ::
      (List.range (rows.length + (bcK rows.length k - (rows.length - k)))).map
        (bcRow rows (bcK rows.length k - k * (k - 1) / 2)) := by
  refine clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨u, _, rfl⟩
  · simp [List.mem_replicate]
  · exact bcr_row_sep _ _ _

theorem bcr_getD_row (rows : List (List SatSym)) (Q m a : ℕ) (h : a < m) :
    ((List.range m).map (bcRow rows Q)).getD a [] = bcRow rows Q a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some]

theorem bcr_lang (k : ℕ) (rows : List (List SatSym)) :
    BCLang (BCW k rows) ↔ ∃ A B : Finset ℕ, A.card = bcK rows.length k ∧
      B.card = bcK rows.length k ∧
      (∀ a ∈ A, a < rows.length + (bcK rows.length k - (rows.length - k))) ∧
      ∀ a ∈ A, ∀ b ∈ B, bcEnt rows (bcK rows.length k - k * (k - 1) / 2) a b := by
  unfold BCLang
  rw [bcr_clauses]
  simp only [List.length_replicate, List.length_map, List.length_range]
  constructor
  · rintro ⟨A, B, hA, hB, hlt, hp⟩
    refine ⟨A, B, hA, hB, hlt, fun a ha b hb => ?_⟩
    have := hp a ha b hb
    rw [bcr_getD_row _ _ _ _ (hlt a ha)] at this
    exact (bcr_entry _ _ _ _).mp this
  · rintro ⟨A, B, hA, hB, hlt, hp⟩
    refine ⟨A, B, hA, hB, hlt, fun a ha b hb => ?_⟩
    rw [bcr_getD_row _ _ _ _ (hlt a ha)]
    exact (bcr_entry _ _ _ _).mpr (hp a ha b hb)

end Pnp.Karp.BalBip
