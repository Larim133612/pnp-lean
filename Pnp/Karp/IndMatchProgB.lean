import Pnp.Karp.IndMatchProgA
import Pnp.Karp.BipDSProg

/-!
# INDUCED MATCHING, the reduction program (part B): the printed instance

`imp_IMI2 x` is the word printed by the program: as `IMI x`, but the bound row is
`zero ^ |kr|` and the entries are `pos`/`zero` (an entry `(u, v)`, `v < n`, of `rows` other than
`pos` is printed as `zero`).  `imp_iff2`: `IMLang (imp_IMI2 x) ↔ IMLang (IMI x)` (same bound,
same number of rows, same `pos` entries); `imp_IMI2_eq`: the closed form in printing order.
-/

namespace Pnp.Karp.IndMatch

open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.BipDS Pnp.Karp.Ham
open Pnp.Karp.Clique (clauses_flatMap isPos)

/-- Row `u` of the printed graph. -/
def imp_row2 (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  imp_seg1 rows u 0 rows.length ++ imp_seg2 u 0 rows.length

/-- The rows of the printed graph. -/
def imp_R2 (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (imp_row2 rows) ++ List.replicate rows.length []

/-- The word printed by the reduction program. -/
def imp_IMI2 (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate kr.length zero :: imp_R2 rows).flatMap (· ++ [sep])

theorem imp_R2_len (rows : List (List SatSym)) : (imp_R2 rows).length = 2 * rows.length := by
  simp [imp_R2]; omega

theorem imp_R2_row (rows : List (List SatSym)) (a : ℕ) :
    (imp_R2 rows).getD a [] = if a < rows.length then imp_row2 rows a else [] := by
  simp only [imp_R2, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_map, List.length_range]
  split_ifs with h
  · simp [h]
  · simp [List.getElem?_replicate]; split_ifs <;> rfl

theorem imp_R2_pos (rows : List (List SatSym)) (a b : ℕ) :
    POKnap.ent (imp_R2 rows) a b = pos ↔
      (a < rows.length ∧ b < rows.length ∧ POKnap.ent rows a b = pos) ∨
      (a < rows.length ∧ b = rows.length + a) := by
  unfold POKnap.ent
  rw [imp_R2_row]
  by_cases ha : a < rows.length
  · rw [if_pos ha]
    by_cases hb : b < 2 * rows.length
    · rw [List.getD_eq_getElem _ _ (by simp [imp_row2, imp_seg1, imp_seg2]; omega)]
      simp only [imp_row2, List.getElem_append, imp_seg1, imp_seg2, List.length_map,
        List.length_range']
      by_cases hb' : b < rows.length
      · rw [dif_pos hb']
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add,
          Nat.one_mul, UFVS.ufp_dp_sym, imp_a, UFVS.ufp_isPos]
        constructor
        · intro h; exact Or.inl ⟨ha, hb', h⟩
        · rintro (⟨-, -, h⟩ | ⟨-, h⟩)
          · exact h
          · omega
      · rw [dif_neg hb']
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add,
          Nat.one_mul, UFVS.ufp_dp_sym, decide_eq_true_eq]
        constructor
        · intro h; exact Or.inr ⟨ha, by omega⟩
        · rintro (⟨-, h, -⟩ | ⟨-, h⟩) <;> omega
    · rw [List.getD_eq_default _ _ (by simp [imp_row2, imp_seg1, imp_seg2]; omega)]
      constructor
      · intro h; cases h
      · rintro (⟨-, h, -⟩ | ⟨-, h⟩) <;> omega
  · rw [if_neg ha]; simp [ha]

theorem imp_imR_pos (rows : List (List SatSym)) (a b : ℕ) :
    POKnap.ent (imR rows) a b = pos ↔
      (a < rows.length ∧ b < rows.length ∧ POKnap.ent rows a b = pos) ∨
      (a < rows.length ∧ b = rows.length + a) := by
  rw [imr_ent]
  split_ifs with h1 h2
  · constructor
    · intro h; exact Or.inl ⟨h1.1, h1.2, h⟩
    · rintro (⟨-, -, h⟩ | ⟨-, h⟩)
      · exact h
      · omega
  · simp only [true_iff]; exact Or.inr h2
  · simp only [reduceCtorEq, false_iff, not_or, not_and]
    exact ⟨fun h h' _ => h1 ⟨h, h'⟩, fun h h' => h2 ⟨h, h'⟩⟩

theorem imp_tAdj (rows : List (List SatSym)) (a b : ℕ) :
    tAdj (imp_R2 rows) a b ↔ tAdj (imR rows) a b := by
  unfold tAdj
  rw [imp_R2_pos, imp_R2_pos, imp_imR_pos, imp_imR_pos]

theorem imp_sep (rows : List (List SatSym)) (k : ℕ) :
    ∀ c ∈ List.replicate k zero :: imp_R2 rows, sep ∉ c := by
  intro c hc
  simp only [imp_R2, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | ⟨-, rfl⟩
  · simp [List.mem_replicate]
  · simp only [imp_row2, imp_seg1, imp_seg2, List.mem_append, List.mem_map, not_or,
      not_exists, not_and]
    constructor <;> intro p _ h <;> simp [dp_sym] at h <;> split at h <;> cases h
  · exact List.not_mem_nil

/-- The printed word is an equivalent instance. -/
theorem imp_iff2 (x : List SatSym) : IMLang (imp_IMI2 x) ↔ IMLang (IMI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have h1 : imp_IMI2 x = [] := by simp only [imp_IMI2, hx]
    have h2 : IMI x = [] := by simp only [IMI, hx]
    rw [h1, h2]
  have h1 : clauses (imp_IMI2 x) = List.replicate kr.length zero :: imp_R2 rows := by
    have : imp_IMI2 x = (List.replicate kr.length zero :: imp_R2 rows).flatMap (· ++ [sep]) := by
      simp only [imp_IMI2, hx]
    rw [this]; exact clauses_flatMap _ (imp_sep rows _)
  unfold IMLang
  rw [h1, imr_clauses hx]
  simp only [List.length_replicate, imp_R2_len, imr_len, imp_tAdj]

/-! ## The closed form -/

/-- The printed word for `kr :: rows`. -/
def imp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (List.replicate kr.length zero ++ [sep]) ++
    (imp_oRows rows 0 rows.length ++ List.replicate rows.length sep)

theorem imp_IMI2_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) : imp_IMI2 w = imp_out kr rows := by
  unfold imp_IMI2
  rw [h]
  simp only [imp_R2, List.flatMap_cons, List.flatMap_append, List.flatMap_map, bdp_flatMap_rep,
    imp_out, imp_oRows, List.nil_append, bdp_rep1]
  have e : (List.range rows.length).flatMap (fun u => imp_row2 rows u ++ [sep]) =
      (List.range' 0 rows.length).flatMap (imp_oRow rows) := by
    rw [List.range_eq_range']
    refine List.flatMap_congr fun u _ => ?_
    rw [imp_row2, imp_oRow]
  rw [e]

end Pnp.Karp.IndMatch
