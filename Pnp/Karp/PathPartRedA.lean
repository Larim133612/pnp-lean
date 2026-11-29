import Pnp.Karp.PathPart
import Pnp.Karp.PartTriRedE

/-!
# PARTITION INTO PATHS OF LENGTH 2: entries and neighbourhoods of `ppRows N rs`

Helpers for `PathPartRed`.  `ppr_R N i r k b` lists the `pos` entries of row `k` of the gadget
`PathPart.gad N i r`, `ppr_ent` the `pos` entries of the whole matrix, and the `ppr_nb*` lemmas
the neighbourhoods of the vertex kinds (with `g = N + 9 i`, corner `cc < 3`):

* element `e < N` (`ppr_nbE`): the ports `g + 3cc` with `e` the `cc`-th element of triple `i`;
* port `g + 3cc` (`ppr_nbP`): its leaf, its core and its element;
* leaf `g + 3cc + 1` (`ppr_nbL`): its port only;
* core `g + 3cc + 2` (`ppr_nbQ`): its port and the cores `g + 2, g + 5, g + 8`.

The positive adjacencies used by the forward direction are `ppr_pe_el`, `ppr_pe_pl`,
`ppr_pe_core`.  Row/length lemmas reuse those of `Pnp/Karp/PartTriRedB.lean`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PathPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.PartTri

theorem ppr_lit1 (j : ℕ) : [pos].getD j zero = pos ↔ j = 0 := by
  rcases j with _ | j <;> simp

theorem ppr_lit4 (j : ℕ) : [zero, zero, pos, pos].getD j zero = pos ↔ j = 2 ∨ j = 3 := by
  rcases j with _ | _ | _ | _ | j <;> simp

theorem ppr_lit7 (j : ℕ) : [zero, zero, zero, zero, zero, pos, pos].getD j zero = pos ↔
    j = 5 ∨ j = 6 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp

theorem ppr_gad_len (N i : ℕ) (r : List SatSym) : (PathPart.gad N i r).length = 9 := by
  simp [PathPart.gad]

theorem ppr_len (N : ℕ) (rs : List (List SatSym)) :
    (ppRows N rs).length = N + 9 * rs.length := by
  unfold ppRows
  rw [List.length_append, List.length_replicate]
  congr 1
  induction rs.length with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append]; simp [ppr_gad_len] at ih ⊢; rw [ih]; ring

theorem ppr_row_lo (N : ℕ) (rs : List (List SatSym)) (a : ℕ) (ha : a < N) :
    (ppRows N rs).getD a [] = [] := by
  unfold ppRows
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, ha]

theorem ppr_row_hi (N : ℕ) (rs : List (List SatSym)) (i k : ℕ) (hi : i < rs.length) (hk : k < 9) :
    (ppRows N rs).getD (N + 9 * i + k) [] = (PathPart.gad N i (rs.getD i [])).getD k [] := by
  unfold ppRows
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_replicate, show N + 9 * i + k - N = 9 * i + k by omega]
  exact ptr_flat _ (fun j => ppr_gad_len _ _ _) _ _ _ hi hk

theorem ppr_row_out (N : ℕ) (rs : List (List SatSym)) (a : ℕ) (ha : N + 9 * rs.length ≤ a) :
    (ppRows N rs).getD a [] = [] := by
  rw [List.getD_eq_default _ _ (by rw [ppr_len]; omega)]

/-- The entries `pos` of row `k` of gadget `i`. -/
def ppr_R (N i : ℕ) (r : List SatSym) : ℕ → ℕ → Prop
  | 0, b => b < N ∧ ptr_S r 0 b
  | 1, b => b = N + 9 * i
  | 2, b => b = N + 9 * i
  | 3, b => b < N ∧ ptr_S r 1 b
  | 4, b => b = N + 9 * i + 3
  | 5, b => b = N + 9 * i + 2 ∨ b = N + 9 * i + 3
  | 6, b => b < N ∧ ptr_S r 2 b
  | 7, b => b = N + 9 * i + 6
  | 8, b => b = N + 9 * i + 5 ∨ b = N + 9 * i + 6
  | _, _ => False

theorem ppr_gad_ent (N i : ℕ) (r : List SatSym) (hr : r.length = N) (k b : ℕ) (hk : k < 9) :
    ((PathPart.gad N i r).getD k []).getD b zero = pos ↔ ppr_R N i r k b := by
  interval_cases k <;> simp only [PathPart.gad, List.getD_cons_zero, List.getD_cons_succ, ppr_R]
  · rw [ptr_gZ, ptr_selS N 0 r hr]
  · rw [ptr_gZL]; split
    · rw [ppr_lit1]; omega
    · simp; omega
  · rw [ptr_gZL]; split
    · rw [ppr_lit1]; omega
    · simp; omega
  · rw [ptr_gZ, ptr_selS N 1 r hr]
  · rw [ptr_gZL]; split
    · rw [ppr_lit1]; omega
    · simp; omega
  · rw [ptr_gZL]; split
    · rw [ppr_lit4]; omega
    · simp; omega
  · rw [ptr_gZ, ptr_selS N 2 r hr]
  · rw [ptr_gZL]; split
    · rw [ppr_lit1]; omega
    · simp; omega
  · rw [ptr_gZL]; split
    · rw [ppr_lit7]; omega
    · simp; omega

/-- The relation `ent = pos` of the instance. -/
def ppr_E (N : ℕ) (rs : List (List SatSym)) (a b : ℕ) : Prop :=
  ∃ i < rs.length, ∃ k < 9, a = N + 9 * i + k ∧ ppr_R N i (rs.getD i []) k b

theorem ppr_ent (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N) (a b : ℕ) :
    ent (ppRows N rs) a b = pos ↔ ppr_E N rs a b := by
  unfold ent
  by_cases ha : a < N
  · rw [ppr_row_lo N rs a ha]
    simp only [List.getD_nil, reduceCtorEq, false_iff]
    rintro ⟨i, -, k, -, h, -⟩; omega
  by_cases ha' : N + 9 * rs.length ≤ a
  · rw [ppr_row_out N rs a ha']
    simp only [List.getD_nil, reduceCtorEq, false_iff]
    rintro ⟨i, hi, k, hk, h, -⟩; omega
  obtain ⟨i, k, hi, hk, rfl⟩ : ∃ i k, i < rs.length ∧ k < 9 ∧ a = N + 9 * i + k :=
    ⟨(a - N) / 9, (a - N) % 9, by omega, by omega, by omega⟩
  rw [ppr_row_hi N rs i k hi hk,
    ppr_gad_ent N i _ (hrs _ (Steiner.str_mem rs i hi)) k b hk]
  constructor
  · intro h; exact ⟨i, hi, k, hk, rfl, h⟩
  · rintro ⟨i', hi', k', hk', he, h⟩
    obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = k := by omega
    exact h

theorem ppr_clauses (N : ℕ) (rs : List (List SatSym)) : clauses (PPW N rs) = ppRows N rs := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [ppRows, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with hc | ⟨i, -, hc⟩
  · rw [List.eq_of_mem_replicate hc]; simp
  · simp only [PathPart.gad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [zr, List.mem_replicate, ptr_selP_sep]

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N)
include hrs

theorem ppr_adj (a b : ℕ) : Adj (ppRows N rs) a b ↔ ppr_E N rs a b ∨ ppr_E N rs b a := by
  unfold Adj; rw [ppr_ent N rs hrs, ppr_ent N rs hrs]

theorem ppr_nbE (e b : ℕ) (he : e < N) (h : Adj (ppRows N rs) e b) :
    ∃ i < rs.length, ∃ cc < 3, b = N + 9 * i + 3 * cc ∧ ptr_S (rs.getD i []) cc e := by
  rcases (ppr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he', hR⟩ | ⟨i', hi', k', hk', rfl, hR⟩
  · omega
  · interval_cases k' <;> simp only [ppr_R] at hR
    · exact ⟨i', hi', 0, by omega, by omega, hR.2⟩
    · omega
    · omega
    · exact ⟨i', hi', 1, by omega, by omega, hR.2⟩
    · omega
    · omega
    · exact ⟨i', hi', 2, by omega, by omega, hR.2⟩
    · omega
    · omega

theorem ppr_nbP (i cc b : ℕ) (hc : cc < 3) (h : Adj (ppRows N rs) (N + 9 * i + 3 * cc) b) :
    b = N + 9 * i + 3 * cc + 1 ∨ b = N + 9 * i + 3 * cc + 2 ∨
      (b < N ∧ ptr_S (rs.getD i []) cc b) := by
  rcases (ppr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', he, hR⟩
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = 3 * cc := by omega
    interval_cases cc <;> simp only [ppr_R] at hR <;> exact Or.inr (Or.inr hR)
  · subst he
    interval_cases k' <;> simp only [ppr_R] at hR <;> omega

theorem ppr_nbL (i cc b : ℕ) (hc : cc < 3) (h : Adj (ppRows N rs) (N + 9 * i + 3 * cc + 1) b) :
    b = N + 9 * i + 3 * cc := by
  rcases (ppr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', he, hR⟩
  · interval_cases k' <;> simp only [ppr_R] at hR <;> omega
  · subst he
    interval_cases k' <;> simp only [ppr_R] at hR <;> omega

theorem ppr_nbQ (i cc b : ℕ) (hc : cc < 3) (h : Adj (ppRows N rs) (N + 9 * i + 3 * cc + 2) b) :
    b = N + 9 * i + 3 * cc ∨ b = N + 9 * i + 2 ∨ b = N + 9 * i + 5 ∨ b = N + 9 * i + 8 := by
  rcases (ppr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', he, hR⟩
  · interval_cases k' <;> simp only [ppr_R] at hR <;> omega
  · subst he
    interval_cases k' <;> simp only [ppr_R] at hR <;> omega

theorem ppr_pe_el (i cc e : ℕ) (hi : i < rs.length) (hc : cc < 3) (he : e < N)
    (hS : ptr_S (rs.getD i []) cc e) : Adj (ppRows N rs) (N + 9 * i + 3 * cc) e := by
  refine (ppr_adj N rs hrs _ _).2 (Or.inl ⟨i, hi, 3 * cc, by omega, by omega, ?_⟩)
  interval_cases cc <;> simp only [ppr_R] <;> exact ⟨he, hS⟩

theorem ppr_pe_pl (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3) :
    Adj (ppRows N rs) (N + 9 * i + 3 * cc) (N + 9 * i + 3 * cc + 1) ∧
    Adj (ppRows N rs) (N + 9 * i + 3 * cc) (N + 9 * i + 3 * cc + 2) := by
  refine ⟨(ppr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc + 1, by omega, by omega, ?_⟩),
    (ppr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc + 2, by omega, by omega, ?_⟩)⟩ <;>
  interval_cases cc <;> simp [ppr_R]

theorem ppr_pe_core (i : ℕ) (hi : i < rs.length) :
    Adj (ppRows N rs) (N + 9 * i + 5) (N + 9 * i + 2) ∧
    Adj (ppRows N rs) (N + 9 * i + 5) (N + 9 * i + 8) :=
  ⟨(ppr_adj N rs hrs _ _).2 (Or.inl ⟨i, hi, 5, by omega, rfl, by simp [ppr_R]⟩),
    (ppr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 8, by omega, rfl, by simp [ppr_R]⟩)⟩

end

end Pnp.Karp.PathPart
