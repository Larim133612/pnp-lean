import Pnp.Karp.IndMatch
import Pnp.Karp.CliqueRed

/-!
# INDUCED MATCHING: the rows of `IMI` and their adjacency

`imr_clauses`: the rows of `IMI x` (for `clauses x = kr :: rows`) are `kr :: imR rows`;
`imr_tAdj`: `a, b` are adjacent in `imR rows` iff both are `< n` and adjacent in `rows`,
or one is the pendant `n + u` of the other `u < n`.
-/

namespace Pnp.Karp.IndMatch
open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.POKnap
open Pnp.Karp.Clique (clauses_flatMap sep_not_mem_clauses)

/-- The rows of the new graph. -/
def imR (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (imRow rows) ++ List.replicate rows.length []

theorem imr_len (rows : List (List SatSym)) : (imR rows).length = 2 * rows.length := by
  simp [imR]; omega

theorem imr_row (rows : List (List SatSym)) (a : ℕ) :
    (imR rows).getD a [] = if a < rows.length then imRow rows a else [] := by
  simp only [imR, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_map, List.length_range]
  split_ifs with h
  · simp [h]
  · simp [List.getElem?_replicate]; split_ifs <;> rfl

theorem imr_ent (rows : List (List SatSym)) (a b : ℕ) :
    ent (imR rows) a b = if a < rows.length ∧ b < rows.length then ent rows a b
      else if a < rows.length ∧ b = rows.length + a then pos else zero := by
  unfold ent
  rw [imr_row]
  by_cases ha : a < rows.length
  · rw [if_pos ha]
    by_cases hb : b < 2 * rows.length
    · rw [List.getD_eq_getElem _ _ (by simpa [imRow] using hb)]
      simp only [imRow, List.getElem_map, List.getElem_range, ent]
      split_ifs <;> simp_all <;> omega
    · rw [List.getD_eq_default _ _ (by simp [imRow]; omega)]
      rw [if_neg (by omega), if_neg (by omega)]
  · simp [ha]

theorem imr_tAdj (rows : List (List SatSym)) (a b : ℕ) :
    tAdj (imR rows) a b ↔ (a < rows.length ∧ b < rows.length ∧ tAdj rows a b) ∨
      (a < rows.length ∧ b = rows.length + a) ∨ (b < rows.length ∧ a = rows.length + b) := by
  unfold tAdj
  rw [imr_ent, imr_ent]
  constructor
  · rintro ⟨hne, h⟩
    rcases h with h | h
    · split_ifs at h with h1 h2
      · exact Or.inl ⟨h1.1, h1.2, hne, Or.inl h⟩
      · exact Or.inr (Or.inl h2)
    · split_ifs at h with h1 h2
      · exact Or.inl ⟨h1.2, h1.1, hne, Or.inr h⟩
      · exact Or.inr (Or.inr h2)
  · rintro (⟨h1, h2, hne, h⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · refine ⟨hne, ?_⟩
      rw [if_pos ⟨h1, h2⟩, if_pos ⟨h2, h1⟩]; exact h
    · refine ⟨by omega, Or.inl ?_⟩
      rw [if_neg (by omega), if_pos ⟨h1, rfl⟩]
    · refine ⟨by omega, Or.inr ?_⟩
      rw [if_neg (by omega), if_pos ⟨h1, rfl⟩]

theorem imr_sep (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses x = kr :: rows) : ∀ c ∈ kr :: imR rows, sep ∉ c := by
  have hs := sep_not_mem_clauses x
  rw [h] at hs
  intro c hc
  simp only [imR, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | ⟨-, rfl⟩
  · exact hs _ (by simp)
  · simp only [imRow, List.mem_map, not_exists, not_and]
    intro p _ hp
    split_ifs at hp with h1 h2
    · unfold ent at hp
      by_cases hu : u < rows.length
      · have hr : rows.getD u [] ∈ rows := by
          rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem _
        have := hs _ (List.mem_cons_of_mem _ hr)
        by_cases hp' : p < (rows.getD u []).length
        · rw [List.getD_eq_getElem _ _ hp'] at hp
          exact this (hp ▸ List.getElem_mem _)
        · rw [List.getD_eq_default _ _ (by omega)] at hp; cases hp
      · rw [List.getD_eq_default rows [] (by omega)] at hp; simp at hp
    all_goals cases hp
  · exact List.not_mem_nil

theorem imr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) : clauses (IMI x) = kr :: imR rows := by
  have : IMI x = (kr :: imR rows).flatMap (· ++ [sep]) := by
    simp only [IMI, h, imR]
  rw [this]
  exact clauses_flatMap _ (imr_sep x kr rows h)

end Pnp.Karp.IndMatch
