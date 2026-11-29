import Pnp.Karp.ConnVC
import Pnp.Karp.CliqueRed

/-!
# CONNECTED VERTEX COVER: correctness of the reduction from VERTEX COVER

`vc_iff_cvc`: `VCLang x ↔ CVCLang (CVI x)`.  The rows of `CVI x` are `zero^(k+1)` and
`cvrR rows` (`cvr_clauses`): the graph truncated to `[0, n)`, a universal vertex `z = n` and a
pendant `z' = n + 1` (`cvr_adj`).

* (→) `C ∪ {z}`; walks `[u, z, v]` (or shorter when `u = z` or `v = z`);
* (←) `z` or `z'` lies in the cover, so `C ∩ [0, n)` has at most `k` vertices and covers.
-/

namespace Pnp.Karp.ConnVC

open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.VertexCover

/-- The row of the universal vertex `z = n`. -/
def cvrZ (n : ℕ) : List SatSym := List.replicate n pos ++ [zero, pos]

/-- The rows of the reduction graph. -/
def cvrR (rows : List (List SatSym)) : List (List SatSym) :=
  rows.map (·.take rows.length) ++ [cvrZ rows.length, []]

/-- One direction of the edge relation of the new graph. -/
def cvrE (rows : List (List SatSym)) (a b : ℕ) : Prop :=
  (a < rows.length ∧ b < rows.length ∧ (rows.getD a []).getD b zero = pos) ∨
    (a = rows.length ∧ (b < rows.length ∨ b = rows.length + 1))

theorem cvr_len (rows : List (List SatSym)) : (cvrR rows).length = rows.length + 2 := by
  simp [cvrR]

theorem cvr_row (rows : List (List SatSym)) (a : ℕ) :
    (cvrR rows).getD a [] = if a < rows.length then (rows.getD a []).take rows.length
      else if a = rows.length then cvrZ rows.length else [] := by
  simp only [cvrR, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_map]
  split_ifs <;> simp [List.getElem?_cons, *] <;> (try split_ifs) <;> (try simp) <;> omega

theorem cvr_cvrZ (n b : ℕ) : (cvrZ n).getD b zero = pos ↔ b < n ∨ b = n + 1 := by
  simp only [cvrZ, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_replicate]
  split_ifs <;>
    simp [List.getElem?_replicate, List.getElem?_cons, *] <;>
    (try split_ifs) <;> (try simp) <;> omega

theorem cvr_ent (rows : List (List SatSym)) (a b : ℕ) :
    Pnp.Karp.POKnap.ent (cvrR rows) a b = pos ↔ cvrE rows a b := by
  unfold Pnp.Karp.POKnap.ent
  rw [cvr_row, cvrE]
  split_ifs with h1 h2
  · by_cases hb : b < rows.length
    · have : ((rows.getD a []).take rows.length).getD b zero = (rows.getD a []).getD b zero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, hb]
      rw [this]; constructor
      · intro h; exact Or.inl ⟨h1, hb, h⟩
      · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
        · exact h
        · omega
    · have : ((rows.getD a []).take rows.length).getD b zero = zero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, hb]
      rw [this]; constructor
      · intro h; cases h
      · rintro (⟨-, h, -⟩ | ⟨h, -⟩) <;> omega
  · rw [cvr_cvrZ]; constructor
    · intro h; exact Or.inr ⟨h2, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · exact h
  · simp only [List.getD_nil]; constructor
    · intro h; cases h
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega

theorem cvr_adj (rows : List (List SatSym)) (a b : ℕ) :
    tAdj (cvrR rows) a b ↔ a ≠ b ∧ (cvrE rows a b ∨ cvrE rows b a) := by
  unfold tAdj; rw [cvr_ent, cvr_ent]

theorem cvr_sep (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) :
    ∀ c ∈ List.replicate (kr.length + 1) zero :: cvrR rows, sep ∉ c := by
  have hs := Pnp.Karp.Clique.sep_not_mem_clauses x
  rw [hx] at hs
  intro c hc
  simp only [cvrR, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ⟨l, hl, rfl⟩ | rfl | rfl
  · simp [List.mem_replicate]
  · exact fun e => hs l (List.mem_cons_of_mem _ hl) (List.mem_of_mem_take e)
  · simp [cvrZ, List.mem_replicate]
  · simp

theorem cvr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (hx : clauses x = kr :: rows) :
    clauses (CVI x) = List.replicate (kr.length + 1) zero :: cvrR rows := by
  have : CVI x = (List.replicate (kr.length + 1) zero :: cvrR rows).flatMap (· ++ [sep]) := by
    simp only [CVI, hx, cvrR, cvrZ]
  rw [this]
  exact Pnp.Karp.Clique.clauses_flatMap _ (cvr_sep x kr rows hx)

/-- **VERTEX COVER ≤ CONNECTED VERTEX COVER**: correctness of the instance `CVI x`. -/
theorem vc_iff_cvc (x : List SatSym) : VCLang x ↔ CVCLang (CVI x) := by
  classical
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : CVI x = [] := by simp only [CVI, hx]
    rw [hB]; unfold VCLang CVCLang; rw [hx]; simp [clauses, clausesAux]
  unfold VCLang CVCLang
  rw [cvr_clauses hx, hx]
  simp only [List.length_replicate, cvr_len]
  set n := rows.length with hn
  constructor
  · rintro ⟨C, hCk, hC, hvc⟩
    have hzu : ∀ u < n, tAdj (cvrR rows) u n ∧ tAdj (cvrR rows) n u := fun u hu =>
      ⟨(cvr_adj rows u n).2 ⟨by omega, Or.inr (Or.inr ⟨rfl, Or.inl hu⟩)⟩,
        (cvr_adj rows n u).2 ⟨by omega, Or.inl (Or.inr ⟨rfl, Or.inl hu⟩)⟩⟩
    have hCi : ∀ u ∈ insert n C, u ≤ n := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact le_rfl
      · have := hC u hu; omega
    refine ⟨insert n C, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_, ?_⟩
    · intro u hu; have := hCi u hu; omega
    · intro u _ v _ huv
      rw [cvr_adj] at huv
      obtain ⟨hne, h⟩ := huv
      by_cases hu : u = n
      · exact Or.inl (hu ▸ Finset.mem_insert_self _ _)
      by_cases hv : v = n
      · exact Or.inr (hv ▸ Finset.mem_insert_self _ _)
      rcases h with (⟨hu', hv', he⟩ | ⟨h, -⟩) | (⟨hv', hu', he⟩ | ⟨h, -⟩)
      · rcases hvc u hu' v hv' hne he with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr (Finset.mem_insert_of_mem h)
      · omega
      · rcases hvc v hv' u hu' (Ne.symm hne) he with h | h
        · exact Or.inr (Finset.mem_insert_of_mem h)
        · exact Or.inl (Finset.mem_insert_of_mem h)
      · omega
    · intro u hu v hv
      have hun := hCi u hu
      have hvn := hCi v hv
      have hz := Finset.mem_insert_self n C
      by_cases h1 : u = n
      · subst h1
        by_cases h2 : v = n
        · subst h2
          exact ⟨[n], rfl, rfl, by simp [hz], by simp⟩
        · refine ⟨[n, v], rfl, rfl, ?_, ?_⟩
          · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> assumption
          · simp [(hzu v (by omega)).2]
      · by_cases h2 : v = n
        · subst h2
          refine ⟨[u, n], rfl, rfl, ?_, ?_⟩
          · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> assumption
          · simp [(hzu u (by omega)).1]
        · refine ⟨[u, n, v], rfl, rfl, ?_, ?_⟩
          · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          · simp [(hzu u (by omega)).1, (hzu v (by omega)).2]
  · rintro ⟨C, hCk, hC, hvc, -⟩
    obtain ⟨z, hz, hz2⟩ : ∃ z ∈ C, n ≤ z := by
      rcases hvc n (by omega) (n + 1) (by omega)
          ((cvr_adj rows n (n + 1)).2 ⟨by omega, Or.inl (Or.inr ⟨rfl, Or.inr rfl⟩)⟩) with h | h
      · exact ⟨_, h, le_rfl⟩
      · exact ⟨_, h, by omega⟩
    refine ⟨C.filter (· < n), ?_, ?_, ?_⟩
    · have hsub : C.filter (· < n) ⊆ C.erase z := by
        intro a ha
        rw [Finset.mem_filter] at ha
        exact Finset.mem_erase.2 ⟨by omega, ha.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz] at this
      omega
    · intro i hi; exact (Finset.mem_filter.1 hi).2
    · intro i hi j hj hij he
      rcases hvc i (by omega) j (by omega)
          ((cvr_adj rows i j).2 ⟨hij, Or.inl (Or.inl ⟨hi, hj, he⟩)⟩) with h | h
      · exact Or.inl (Finset.mem_filter.2 ⟨h, hi⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨h, hj⟩)

end Pnp.Karp.ConnVC
