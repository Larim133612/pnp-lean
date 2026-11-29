import Pnp.Karp.RPP

/-!
# RURAL POSTMAN reduction: the matrix of `RPPI w`

`rr_clauses`: the rows of `RPPI w`; `rr_isReq`, `rr_isEdge`: required edges are the pairs
`{2v, 2v+1}`, edges join distinct vertices of the same pair or of adjacent pairs.
-/

namespace Pnp.Karp.RPP

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham

theorem rr_sep_rRow (w : List SatSym) (a : ℕ) : sep ∉ rRow w a := by
  simp only [rRow, List.mem_map, List.mem_range, not_exists, not_and]
  intro b _; split_ifs <;> simp

theorem rr_sep_br (w : List SatSym) :
    sep ∉ (if 3 ≤ (clauses w).length then List.replicate (2 * (clauses w).length) zero else []) := by
  split_ifs <;> simp [List.mem_replicate]

theorem rr_clauses (w : List SatSym) :
    clauses (RPPI w) =
      (if 3 ≤ (clauses w).length then List.replicate (2 * (clauses w).length) zero else []) ::
        (List.range (2 * (clauses w).length)).map (rRow w) := by
  refine clauses_flatMap _ fun c hc => ?_
  rcases List.mem_cons.1 hc with rfl | hc
  · exact rr_sep_br w
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc
    exact rr_sep_rRow w u

theorem rr_ent (w : List SatSym) {a b : ℕ} (ha : a < 2 * (clauses w).length)
    (hb : b < 2 * (clauses w).length) :
    ent ((List.range (2 * (clauses w).length)).map (rRow w)) a b =
      if a / 2 = b / 2 then (if a = b then zero else pos)
      else if Ham.ent w (a / 2) (b / 2) = pos ∨ Ham.ent w (b / 2) (a / 2) = pos then neg
      else zero := by
  unfold ent
  have hr : ((List.range (2 * (clauses w).length)).map (rRow w)).getD a [] = rRow w a := by
    rw [List.getD_eq_getElem _ _ (by simpa using ha)]; simp
  rw [hr]
  have hl : b < (rRow w a).length := by simpa [rRow] using hb
  rw [List.getD_eq_getElem _ _ hl]
  simp only [rRow, List.getElem_map, List.getElem_range]

theorem rr_isReq (w : List SatSym) {a b : ℕ} (ha : a < 2 * (clauses w).length)
    (hb : b < 2 * (clauses w).length) :
    isReq ((List.range (2 * (clauses w).length)).map (rRow w)) a b ↔ a ≠ b ∧ a / 2 = b / 2 := by
  unfold isReq
  rw [rr_ent w ha hb, rr_ent w hb ha]
  by_cases h1 : a / 2 = b / 2
  · have h2 : b / 2 = a / 2 := h1.symm
    by_cases h3 : a = b
    · subst h3; simp only [ne_eq, not_true_eq_false, false_and]
    · have h4 : b ≠ a := fun h => h3 h.symm
      rw [if_pos h1, if_pos h2, if_neg h3, if_neg h4]
      exact ⟨fun _ => ⟨h3, h1⟩, fun _ => ⟨h3, Or.inl rfl⟩⟩
  · have h2 : ¬ b / 2 = a / 2 := fun h => h1 h.symm
    simp only [h1, h2, if_false, and_false, iff_false, not_and]
    intro _; split_ifs <;> decide

theorem rr_adjU_symm (w : List SatSym) (u v : ℕ) : adjU w u v ↔ adjU w v u := by
  unfold adjU; tauto

theorem rr_isEdge (w : List SatSym) {a b : ℕ} (ha : a < 2 * (clauses w).length)
    (hb : b < 2 * (clauses w).length) :
    isEdge ((List.range (2 * (clauses w).length)).map (rRow w)) a b ↔
      a ≠ b ∧ (a / 2 = b / 2 ∨ adjU w (a / 2) (b / 2)) := by
  unfold isEdge
  rw [rr_ent w ha hb, rr_ent w hb ha]
  have hs : (Ham.ent w (b / 2) (a / 2) = pos ∨ Ham.ent w (a / 2) (b / 2) = pos) ↔
      adjU w (a / 2) (b / 2) := by unfold adjU; tauto
  have hs' : (Ham.ent w (a / 2) (b / 2) = pos ∨ Ham.ent w (b / 2) (a / 2) = pos) ↔
      adjU w (a / 2) (b / 2) := Iff.rfl
  by_cases h1 : a / 2 = b / 2
  · have h2 : b / 2 = a / 2 := h1.symm
    by_cases h3 : a = b
    · subst h3; simp only [ne_eq, not_true_eq_false, false_and]
    · have h4 : b ≠ a := fun h => h3 h.symm
      rw [if_pos h1, if_pos h2, if_neg h3, if_neg h4]
      exact ⟨fun _ => ⟨h3, Or.inl h1⟩, fun _ => ⟨h3, Or.inl rfl⟩⟩
  · have h2 : ¬ b / 2 = a / 2 := fun h => h1 h.symm
    simp only [h1, h2, if_false, false_or]
    by_cases h5 : adjU w (a / 2) (b / 2)
    · rw [if_pos (hs'.2 h5), if_pos (hs.2 h5)]; simp [h5, show a ≠ b from fun h => h1 (h ▸ rfl)]
    · rw [if_neg (fun h => h5 (hs'.1 h)), if_neg (fun h => h5 (hs.1 h))]; simp [h5]

end Pnp.Karp.RPP
