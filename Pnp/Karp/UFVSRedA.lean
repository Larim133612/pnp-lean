import Pnp.Karp.UFVS
import Pnp.Karp.CliqueRed

/-!
# UNDIRECTED FEEDBACK VERTEX SET reduction: the graph `ufRows rows`

Entries and adjacency of the reduction graph: original vertices `[0, n)`, triangle vertices
`n + p` (`p < n²`).
-/

namespace Pnp.Karp.UFVS

open Pnp.CookLevin SatSym Pnp.Karp.HamComp

theorem ufr_getD_of_le (l : List SatSym) (v : ℕ) (h : l.length ≤ v) : l.getD v zero = zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem ufr_length (rows : List (List SatSym)) :
    (ufRows rows).length = rows.length + rows.length * rows.length := by
  simp [ufRows]

theorem ufr_row_orig (rows : List (List SatSym)) (u : ℕ) (hu : u < rows.length) :
    (ufRows rows).getD u [] = (rows.getD u []).take rows.length := by
  have hu' : u < (rows.map (·.take rows.length)).length := by simpa using hu
  simp only [ufRows, List.getD_eq_getElem?_getD, List.getElem?_append_left hu']
  simp [hu]

theorem ufr_row_tri (rows : List (List SatSym)) (p : ℕ) (hp : p < rows.length * rows.length) :
    (ufRows rows).getD (rows.length + p) [] = triRow rows p := by
  simp [ufRows, List.getD_eq_getElem?_getD, hp]

theorem ufr_tRow_length (n i j : ℕ) : (tRow n i j).length = n := by simp [tRow]

theorem ufr_row_len (rows : List (List SatSym)) (u : ℕ) :
    ((ufRows rows).getD u []).length ≤ rows.length := by
  by_cases hu : u < rows.length
  · rw [ufr_row_orig rows u hu]; simp
  by_cases hp : u - rows.length < rows.length * rows.length
  · have : u = rows.length + (u - rows.length) := by omega
    rw [this, ufr_row_tri rows _ hp]
    unfold triRow; split_ifs <;> simp [ufr_tRow_length]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ufr_length]; omega)]; simp

theorem ufr_ent_ge (rows : List (List SatSym)) (u v : ℕ) (hv : rows.length ≤ v) :
    ((ufRows rows).getD u []).getD v zero = zero :=
  ufr_getD_of_le _ _ (le_trans (ufr_row_len rows u) hv)

theorem ufr_ent_orig (rows : List (List SatSym)) (u v : ℕ) (hu : u < rows.length)
    (hv : v < rows.length) : ((ufRows rows).getD u []).getD v zero = ent rows u v := by
  rw [ufr_row_orig rows u hu]; unfold ent
  simp [List.getD_eq_getElem?_getD, hv]

theorem ufr_ent_tri (rows : List (List SatSym)) (p v : ℕ) (hp : p < rows.length * rows.length)
    (hv : v < rows.length) : ((ufRows rows).getD (rows.length + p) []).getD v zero =
      if p / rows.length ≠ p % rows.length ∧ ent rows (p / rows.length) (p % rows.length) = pos ∧
        (v = p / rows.length ∨ v = p % rows.length) then pos else zero := by
  rw [ufr_row_tri rows p hp]; unfold triRow
  by_cases hc : p / rows.length ≠ p % rows.length ∧
      ent rows (p / rows.length) (p % rows.length) = pos
  · rw [if_pos hc]
    simp only [tRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
      Option.map_some, Option.getD_some]
    by_cases h : v = p / rows.length ∨ v = p % rows.length
    · rw [if_pos h, if_pos ⟨hc.1, hc.2, h⟩]
    · rw [if_neg h, if_neg (fun e => h e.2.2)]
  · rw [if_neg hc, if_neg (fun e => hc ⟨e.1, e.2.1⟩)]; simp

theorem ufr_adj_symm (M : List (List SatSym)) (u v : ℕ) : adjM M u v ↔ adjM M v u := by
  unfold adjM; exact or_comm

theorem ufr_adj_orig (rows : List (List SatSym)) (u v : ℕ) (hu : u < rows.length)
    (hv : v < rows.length) :
    adjM (ufRows rows) u v ↔ ent rows u v = pos ∨ ent rows v u = pos := by
  unfold adjM; rw [ufr_ent_orig rows u v hu hv, ufr_ent_orig rows v u hv hu]

theorem ufr_adj_tri (rows : List (List SatSym)) (a p : ℕ) (ha : a < rows.length)
    (hp : p < rows.length * rows.length) :
    adjM (ufRows rows) a (rows.length + p) ↔
      (p / rows.length ≠ p % rows.length ∧ ent rows (p / rows.length) (p % rows.length) = pos ∧
        (a = p / rows.length ∨ a = p % rows.length)) := by
  unfold adjM
  rw [ufr_ent_ge rows a _ (by omega), ufr_ent_tri rows p a hp ha]
  constructor
  · rintro (h | h)
    · cases h
    · split_ifs at h with hc
      · exact hc
  · intro h; right; rw [if_pos h]

theorem ufr_adj_tt (rows : List (List SatSym)) (p q : ℕ) :
    ¬ adjM (ufRows rows) (rows.length + p) (rows.length + q) := by
  unfold adjM
  rw [ufr_ent_ge rows _ _ (by omega), ufr_ent_ge rows _ _ (by omega)]
  simp

end Pnp.Karp.UFVS
