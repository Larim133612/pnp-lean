import Pnp.Karp.ConnVCRed
import Pnp.Karp.UFVSProg
import Pnp.Karp.BipDSProg

/-!
# CONNECTED VERTEX COVER, the reduction program (part A): the printed word

The program prints `cvp_T (clauses x)`: the header `zero ^ (k+1)`, the `n` rows printed in full
length `n` (`UFVS.ufp_oRow`, entries `pos` exactly where `rows` has `pos` in `[0, n)`), the row
`pos ^ n zero pos` and the empty row.  Every entry is `pos` exactly when the corresponding entry
of `CVI x` is (`cvp_ent`), so `CVCLang (cvp_T (clauses x)) ↔ CVCLang (CVI x)` (`cvp_lang`).
-/

namespace Pnp.Karp.ConnVC

open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.Clique Pnp.Karp.Ham

/-- The printed matrix. -/
def cvp_M (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (UFVS.ufp_oRow rows rows.length) ++ [cvrZ rows.length, []]

/-- The printed tail: the row `pos ^ n zero pos` and the empty row. -/
def cvp_tailw (n : ℕ) : List SatSym := (List.replicate n [pos]).flatten ++ [zero, pos, sep, sep]

/-- The printed word for `kr :: rows`. -/
def cvp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (zero :: (List.replicate kr.length zero ++ [sep])) ++
    (UFVS.ufp_oRows rows 0 rows.length ++ cvp_tailw rows.length)

/-- The printed word of the rows. -/
def cvp_T : List (List SatSym) → List SatSym
  | [] => []
  | kr :: rows => cvp_out kr rows

theorem cvp_out_eq (kr : List SatSym) (rows : List (List SatSym)) :
    cvp_out kr rows = (List.replicate (kr.length + 1) zero :: cvp_M rows).flatMap (· ++ [sep]) := by
  simp only [cvp_out, cvp_M, cvp_tailw, UFVS.ufp_oRows, cvrZ, List.flatMap_cons,
    List.flatMap_append, List.flatMap_map, BipDS.bdp_rep1, List.flatMap_nil,
    List.range_eq_range']
  simp [List.replicate_succ, List.append_assoc]

theorem cvp_sep (k : ℕ) (rows : List (List SatSym)) :
    ∀ c ∈ List.replicate k zero :: cvp_M rows, sep ∉ c := by
  intro c hc
  simp only [cvp_M, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | rfl | rfl
  · simp [List.mem_replicate]
  · simp [UFVS.ufp_oRow, UFVS.ufp_sep_sym]
  · simp [cvrZ, List.mem_replicate]
  · simp

theorem cvp_clauses (kr : List SatSym) (rows : List (List SatSym)) :
    clauses (cvp_out kr rows) = List.replicate (kr.length + 1) zero :: cvp_M rows := by
  rw [cvp_out_eq]; exact clauses_flatMap _ (cvp_sep _ rows)

theorem cvp_len (rows : List (List SatSym)) : (cvp_M rows).length = rows.length + 2 := by
  simp [cvp_M]

theorem cvp_ent (rows : List (List SatSym)) (a b : ℕ) :
    Pnp.Karp.POKnap.ent (cvp_M rows) a b = pos ↔ cvrE rows a b := by
  unfold Pnp.Karp.POKnap.ent cvp_M
  rw [UFVS.ufp_getD_append]
  simp only [List.length_map, List.length_range]
  split_ifs with ha
  · rw [UFVS.ufp_map_rangeL, if_pos ha, UFVS.ufp_oRow_iff, cvrE]
    constructor
    · rintro ⟨hb, h⟩; exact Or.inl ⟨ha, hb, h⟩
    · rintro (⟨-, hb, h⟩ | ⟨h, -⟩)
      · exact ⟨hb, h⟩
      · omega
  · rw [cvrE]
    by_cases h2 : a = rows.length
    · subst h2
      simp only [Nat.sub_self]
      rw [show [cvrZ rows.length, []].getD 0 [] = cvrZ rows.length from rfl, cvr_cvrZ]
      constructor
      · intro h; exact Or.inr ⟨by trivial, h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · omega
        · exact h
    · have : [cvrZ rows.length, []].getD (a - rows.length) [] = [] := by
        obtain ⟨m, hm⟩ : ∃ m, a - rows.length = m + 1 := ⟨a - rows.length - 1, by omega⟩
        rw [hm]; cases m <;> rfl
      rw [this, List.getD_nil]
      constructor
      · intro h; cases h
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega

theorem cvp_tAdj (rows : List (List SatSym)) : tAdj (cvp_M rows) = tAdj (cvrR rows) := by
  funext a b
  apply propext
  unfold tAdj
  rw [cvp_ent, cvp_ent, cvr_ent, cvr_ent]

/-- **The printed word is equivalent to the reduction instance.** -/
theorem cvp_lang (x : List SatSym) : CVCLang (cvp_T (clauses x)) ↔ CVCLang (CVI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have : CVI x = [] := by simp only [CVI, hx]
    rw [this]; rfl
  · simp only [cvp_T]
    unfold CVCLang
    rw [cvp_clauses, cvr_clauses hx]
    simp only
    rw [cvp_len, cvr_len, cvp_tAdj]

end Pnp.Karp.ConnVC
