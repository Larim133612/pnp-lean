import Pnp.Karp.SplitDS
import Pnp.Karp.CliqueRed
import Pnp.Karp.POKnapRed

/-!
# Split DOMINATING SET: the rows of `SDI` and their entries

`sdr_clauses`: the rows of `SDI x` (for `clauses x = kr :: rows`) are the budget
`zero^(k+1)` and `sdrR rows`; `sdr_ent`: entry `(a, b)` of `sdrR rows` is `pos` iff `sdrE`.
-/

namespace Pnp.Karp.SplitDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.TFIS

/-- The rows of the split graph. -/
def sdrR (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (sdRow rows.length) ++ [sdZ rows] ++
    (List.range (rows.length * rows.length)).map (sdP rows) ++ [[]]

/-- The entries (one direction) of the split graph. -/
def sdrE (rows : List (List SatSym)) (a b : ℕ) : Prop :=
  (a < rows.length ∧ b ≤ rows.length ∧ b ≠ a) ∨
  (a = rows.length ∧ (b = rows.length + 1 + rows.length * rows.length ∨
    (rows.length + 1 ≤ b ∧ b < rows.length + 1 + rows.length * rows.length ∧
      ¬ tE rows (b - (rows.length + 1))))) ∨
  (rows.length < a ∧ a < rows.length + 1 + rows.length * rows.length ∧ b < rows.length ∧
    tE rows (a - (rows.length + 1)) ∧
    (b = (a - (rows.length + 1)) / rows.length ∨ b = (a - (rows.length + 1)) % rows.length))

theorem sdr_len (rows : List (List SatSym)) :
    (sdrR rows).length = rows.length + 2 + rows.length * rows.length := by
  simp [sdrR]; omega

theorem sdr_getD_map {α : Type*} (m : ℕ) (f : ℕ → α) (d : α) (b : ℕ) :
    ((List.range m).map f).getD b d = if b < m then f b else d := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem sdr_row (rows : List (List SatSym)) (a : ℕ) :
    (sdrR rows).getD a [] = if a < rows.length then sdRow rows.length a
      else if a = rows.length then sdZ rows
      else if a < rows.length + 1 + rows.length * rows.length then
        sdP rows (a - (rows.length + 1)) else [] := by
  have hA : ((List.range rows.length).map (sdRow rows.length)).length = rows.length := by simp
  have hP : ((List.range (rows.length * rows.length)).map (sdP rows)).length =
    rows.length * rows.length := by simp
  simp only [sdrR]
  split_ifs with h1 h2 h3
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by omega), sdr_getD_map, if_pos h1]
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by omega), hA, h2, Nat.sub_self]; rfl
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega),
      sdr_getD_map, List.length_append, hA, List.length_singleton, if_pos (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, hA, hP, List.length_singleton]
    rcases Nat.lt_or_ge a (rows.length + 1 + rows.length * rows.length + 1) with h | h
    · rw [show a - (rows.length + 1 + rows.length * rows.length) = 0 by omega]; rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem sdr_sdRow (n u b : ℕ) : (sdRow n u).getD b zero = pos ↔ b ≤ n ∧ b ≠ u := by
  rw [sdRow, sdr_getD_map]
  split_ifs <;> simp_all <;> omega

theorem sdr_sdZ (rows : List (List SatSym)) (b : ℕ) :
    (sdZ rows).getD b zero = pos ↔ (b = rows.length + 1 + rows.length * rows.length ∨
    (rows.length + 1 ≤ b ∧ b < rows.length + 1 + rows.length * rows.length ∧
      ¬ tE rows (b - (rows.length + 1)))) := by
  rw [sdZ, sdr_getD_map]
  split_ifs with h1 h2 <;> simp only [reduceCtorEq, true_iff, false_iff]
  · exact h2
  · exact h2
  · omega

theorem sdr_sdP (rows : List (List SatSym)) (p b : ℕ) :
    (sdP rows p).getD b zero = pos ↔ b < rows.length ∧ tE rows p ∧
      (b = p / rows.length ∨ b = p % rows.length) := by
  rw [sdP, sdr_getD_map]
  split_ifs with h1 h2 <;> simp only [reduceCtorEq, true_iff, false_iff]
  · exact ⟨h1, h2⟩
  · exact fun h => h2 h.2
  · exact fun h => h1 h.1

theorem sdr_ent (rows : List (List SatSym)) (a b : ℕ) :
    ((sdrR rows).getD a []).getD b zero = pos ↔ sdrE rows a b := by
  rw [sdr_row, sdrE]
  split_ifs with h1 h2 h3
  · rw [sdr_sdRow]; constructor
    · intro h; exact Or.inl ⟨h1, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      all_goals omega
  · rw [sdr_sdZ]; constructor
    · intro h; exact Or.inr (Or.inl ⟨h2, h⟩)
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · omega
      · exact h
      · omega
  · rw [sdr_sdP]; constructor
    · rintro ⟨hb, ht, he⟩; exact Or.inr (Or.inr ⟨by omega, h3, hb, ht, he⟩)
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hb, ht, he⟩)
      · omega
      · omega
      · exact ⟨hb, ht, he⟩
  · simp only [List.getD_nil, reduceCtorEq, false_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩) <;> omega

theorem sdr_sep (rows : List (List SatSym)) (k : ℕ) :
    ∀ c ∈ List.replicate k zero :: sdrR rows, sep ∉ c := by
  intro c hc
  simp only [sdrR, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ((⟨u, -, rfl⟩ | rfl) | ⟨p, -, rfl⟩) | rfl
  · simp [List.mem_replicate]
  · simp only [sdRow, List.mem_map, not_exists, not_and]
    intro v _ h; split at h <;> cases h
  · simp only [sdZ, List.mem_map, not_exists, not_and]
    intro v _ h; split at h <;> cases h
  · simp only [sdP, List.mem_map, not_exists, not_and]
    intro v _ h; split at h <;> cases h
  · exact List.not_mem_nil

theorem sdr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) :
    clauses (SDI x) = List.replicate (kr.length + 1) zero :: sdrR rows := by
  have : SDI x = (List.replicate (kr.length + 1) zero :: sdrR rows).flatMap (· ++ [sep]) := by
    simp only [SDI, h, sdrR]
  rw [this]
  exact Pnp.Karp.Clique.clauses_flatMap _ (sdr_sep rows _)

end Pnp.Karp.SplitDS
