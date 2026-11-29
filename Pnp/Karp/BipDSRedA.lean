import Pnp.Karp.BipDS
import Pnp.Karp.DomSetRed

/-!
# Bipartite DOMINATING SET: the rows of `BDI` and their adjacency

`bdr_clauses`: the rows of `BDI x` (for `clauses x = kr :: rows`) are the budget
`zero^(k+1)` and `bdrR rows`; `bdr_ent`: entry `(a, b)` of `bdrR rows` is `pos` iff
`a < n ≤ b < 2n` and `b - n = a ∨ dAdj rows a (b - n)`, or `a = 2n` and `b < n ∨ b = 2n + 1`.
-/

namespace Pnp.Karp.BipDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.Clique

/-- The `x`-row. -/
def bdrX (n : ℕ) : List SatSym := List.replicate n pos ++ List.replicate n zero ++ [zero, pos]

/-- The rows of the bipartite graph. -/
def bdrR (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (bdRow rows) ++ List.replicate rows.length [] ++
    [bdrX rows.length, []]

/-- The edge relation (one direction) of the new graph. -/
def bdrE (rows : List (List SatSym)) (a b : ℕ) : Prop :=
  (a < rows.length ∧ rows.length ≤ b ∧ b < 2 * rows.length ∧
      (b - rows.length = a ∨ dAdj rows a (b - rows.length))) ∨
    (a = 2 * rows.length ∧ (b < rows.length ∨ b = 2 * rows.length + 1))

theorem bdr_len (rows : List (List SatSym)) : (bdrR rows).length = 2 * rows.length + 2 := by
  simp [bdrR]; omega

theorem bdr_row (rows : List (List SatSym)) (a : ℕ) :
    (bdrR rows).getD a [] = if a < rows.length then bdRow rows a
      else if a = 2 * rows.length then bdrX rows.length else [] := by
  simp only [bdrR, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append, List.getElem?_append]
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
  split_ifs <;>
    simp [List.getElem?_replicate, List.getElem?_cons, *] <;>
    (try split_ifs) <;> (try simp) <;> omega

theorem bdr_bdRow (rows : List (List SatSym)) (u b : ℕ) :
    (bdRow rows u).getD b zero = pos ↔ b < 2 * rows.length ∧ rows.length ≤ b ∧
      (b - rows.length = u ∨ dAdj rows u (b - rows.length)) := by
  by_cases hb : b < 2 * rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa [bdRow] using hb)]
    simp only [bdRow, List.getElem_map, List.getElem_range, dAdj]
    split_ifs with h <;> simp_all
  · rw [List.getD_eq_default _ _ (by simp [bdRow]; omega)]; simp [hb]

theorem bdr_bdrX (n b : ℕ) : (bdrX n).getD b zero = pos ↔ b < n ∨ b = 2 * n + 1 := by
  simp only [bdrX, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append, List.getElem?_append]
  simp only [List.length_append, List.length_replicate]
  split_ifs <;>
    simp [List.getElem?_replicate, List.getElem?_cons, *] <;>
    (try split_ifs) <;> (try simp) <;> omega

theorem bdr_ent (rows : List (List SatSym)) (a b : ℕ) :
    ((bdrR rows).getD a []).getD b zero = pos ↔ bdrE rows a b := by
  rw [bdr_row, bdrE]
  split_ifs with h1 h2
  · rw [bdr_bdRow]; constructor
    · rintro ⟨h3, h4, h5⟩; exact Or.inl ⟨h1, h4, h3, h5⟩
    · rintro (⟨-, h4, h3, h5⟩ | ⟨h, -⟩)
      · exact ⟨h3, h4, h5⟩
      · omega
  · rw [bdr_bdrX]; constructor
    · intro h; exact Or.inr ⟨h2, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · exact h
  · simp only [List.getD_nil]; constructor
    · intro h; cases h
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega

end Pnp.Karp.BipDS
