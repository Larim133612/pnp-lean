import Pnp.Karp.PCS
import Pnp.Karp.CliqueRed

/-!
# PRECEDENCE CONSTRAINED SCHEDULING: the rows and entries of `pcsTasks rows J`
-/

namespace Pnp.Karp.PCS

open Pnp.CookLevin SatSym Pnp.Karp.POKnap

theorem pr_getD_rep2 (a b i : ℕ) :
    (List.replicate a zero ++ List.replicate b pos).getD i zero = pos ↔ a ≤ i ∧ i < a + b := by
  by_cases h1 : i < a
  · rw [List.getD_append _ _ _ _ (by simpa using h1), List.getD_replicate _ h1]
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate]
    by_cases h2 : i - a < b
    · rw [List.getD_replicate _ h2]; simp only [true_iff]; omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      constructor
      · intro h; cases h
      · intro h; omega

theorem pr_getD_tRow (n u v i : ℕ) :
    (tRow n u v).getD i zero = pos ↔ i < n ∧ (i = u ∨ i = v) := by
  unfold tRow
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with h' <;> simp [h, h']
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp [h]

theorem pr_getD_nil (i : ℕ) : ([] : List SatSym).getD i zero = zero := by simp

theorem pr_len (rows : List (List SatSym)) (J : ℕ) :
    (pcsTasks rows J).length = rows.length + rows.length * rows.length + (pM rows.length - c1 rows.length J)
      + (pM rows.length - c2 rows.length J) + (pM rows.length - c3 rows.length J) := by
  simp [pcsTasks]; omega

/-- The rows of `pcsTasks`: `pr_row j = (pcsTasks rows J).getD j []`. -/
theorem pr_row_vert (rows : List (List SatSym)) (J j : ℕ) (hj : j < rows.length) :
    (pcsTasks rows J).getD j [] = [] := by
  unfold pcsTasks; dsimp only
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_replicate _ hj]

theorem pr_row_pair (rows : List (List SatSym)) (J p : ℕ) (hp : p < rows.length * rows.length) :
    (pcsTasks rows J).getD (rows.length + p) [] = pairRow rows J p := by
  unfold pcsTasks; dsimp only
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using hp)]
  simp

theorem pr_row_x1 (rows : List (List SatSym)) (J k : ℕ) (hk : k < pM rows.length - c1 rows.length J) :
    (pcsTasks rows J).getD (rows.length + rows.length * rows.length + k) [] = [] := by
  unfold pcsTasks; dsimp only
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range]
  rw [List.getD_replicate _ (by omega)]

theorem pr_row_x2 (rows : List (List SatSym)) (J k : ℕ) (hk : k < pM rows.length - c2 rows.length J) :
    (pcsTasks rows J).getD (rows.length + rows.length * rows.length +
      (pM rows.length - c1 rows.length J) + k) [] =
      List.replicate (rows.length + rows.length * rows.length) zero ++
        List.replicate (pM rows.length - c1 rows.length J) pos := by
  unfold pcsTasks; dsimp only
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range]
  rw [List.getD_replicate _ (by omega)]

theorem pr_row_x3 (rows : List (List SatSym)) (J k : ℕ) (hk : k < pM rows.length - c3 rows.length J) :
    (pcsTasks rows J).getD (rows.length + rows.length * rows.length +
      (pM rows.length - c1 rows.length J) + (pM rows.length - c2 rows.length J) + k) [] =
      List.replicate (rows.length + rows.length * rows.length + (pM rows.length - c1 rows.length J)) zero ++
        List.replicate (pM rows.length - c2 rows.length J) pos := by
  unfold pcsTasks; dsimp only
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range]
  rw [List.getD_replicate _ (by omega)]

theorem pr_noSep (rows : List (List SatSym)) (J : ℕ) : ∀ c ∈ pcsTasks rows J, sep ∉ c := by
  intro c hc
  simp only [pcsTasks, List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hc
  rcases hc with (((⟨_, rfl⟩ | ⟨p, _, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · simp
  · unfold pairRow
    split_ifs
    · simp only [tRow, List.mem_map, not_exists, not_and]
      intro k _ h; split_ifs at h
    · simp [List.mem_replicate]
  · simp
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]

theorem pr_clauses (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) (h : kr.length ≤ rows.length) :
    clauses (PCSI x) = List.replicate (pM rows.length) zero :: [zero, zero, zero] ::
      pcsTasks rows kr.length := by
  unfold PCSI; rw [hx]; dsimp only
  rw [if_neg (by omega)]
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · simp [List.mem_replicate]
  · simp
  · exact pr_noSep rows _ c hc

theorem pr_clauses_no : clauses pcsNo = [[], [], [zero]] := by decide

end Pnp.Karp.PCS
