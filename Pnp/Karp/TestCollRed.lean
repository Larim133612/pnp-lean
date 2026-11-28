import Pnp.Karp.TestColl
import Pnp.Karp.SetCoverRed

/-!
# MINIMUM TEST COLLECTION: the instance `TCI w` is a yes-instance iff the 3DM instance `DMI w` is

We go through the SET COVER instance `SCI w` of M46/M85 (`x3c_iff_sc`): the triple rows of
`DMI w` have a perfect matching iff some `≤ q` of them cover `[0, 3q)`.

* A cover `S` by `≤ q` triples together with `tA q`, `tB q` separates all pairs: `tA`, `tB`
  separate elements of different classes `W ∪ {w₀}`, `X ∪ {x₀}`, `Y ∪ {y₀}`; two distinct
  elements of the same class, one of them `p < 3q`, are separated by a chosen triple containing
  `p` (a triple contains one element of each block and none of `w₀, x₀, y₀`).
* Conversely `(w₀, y₀)` is separated only by `tA`, `(x₀, y₀)` only by `tB`, so at most `q`
  triples are chosen, and `p ∈ W` (resp. `X`, `Y`) is separated from `w₀` (resp. `x₀`, `y₀`)
  only by a chosen triple containing `p`.
-/

namespace Pnp.Karp.TestColl

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM
  Pnp.Karp.SetCover

theorem tcr_tA_getD (q p : ℕ) : (tA q).getD p zero = pos ↔ (p < q ∨ p = 3 * q) := by
  rw [List.getD_eq_getElem?_getD]
  unfold tA
  by_cases h1 : p < q
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [h1]
  by_cases h2 : p < 3 * q
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [List.getElem?_replicate_of_lt (by omega)]; simp; omega
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate]
    by_cases h3 : p = 3 * q
    · subst h3; rw [show 3 * q - (q + 2 * q) = 0 by omega]; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; simp; omega

theorem tcr_tB_getD (q p : ℕ) :
    (tB q).getD p zero = pos ↔ ((q ≤ p ∧ p < 2 * q) ∨ p = 3 * q + 1) := by
  rw [List.getD_eq_getElem?_getD]
  unfold tB
  by_cases h1 : p < q
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp [h1]; omega
  by_cases h2 : p < 2 * q
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [List.getElem?_replicate_of_lt (by omega)]; simp; omega
  by_cases h3 : p < 3 * q
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate]
    rw [List.getElem?_replicate_of_lt (by omega)]; simp; omega
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate]
    by_cases h4 : p = 3 * q
    · subst h4; rw [show 3 * q - (q + q + q) = 0 by omega]; simp; omega
    by_cases h5 : p = 3 * q + 1
    · subst h5; rw [show 3 * q + 1 - (q + q + q) = 1 by omega]; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; simp; omega

theorem tcr_sep_free (w : List SatSym) :
    ∀ c ∈ List.replicate (3 * qB w + 3) zero :: List.replicate (qB w + 2) zero :: tA (qB w) ::
      tB (qB w) :: triRows w, sep ∉ c := by
  intro c hc
  simp only [List.mem_cons, triRows, List.mem_map] at hc
  rcases hc with rfl | rfl | rfl | rfl | ⟨t, _, rfl⟩
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · simp [tA, List.mem_replicate]
  · simp [tB, List.mem_replicate]
  · exact dr_sep_triRow _ _

theorem tcr_clauses (w : List SatSym) :
    clauses (TCI w) = List.replicate (3 * qB w + 3) zero :: List.replicate (qB w + 2) zero ::
      tA (qB w) :: tB (qB w) :: triRows w :=
  clauses_flatMap _ (tcr_sep_free w)

/-- A triple row contains only points `p < 3q`; for in-range rows it is the triple. -/
theorem tcr_tri_getD (w : List SatSym) (j p : ℕ) :
    ((triRows w).getD j []).getD p zero = pos ↔
      ∃ h : j < (tris w).length, (p = ((tris w)[j]).1 ∨ p = qB w + ((tris w)[j]).2.1 ∨
        p = 2 * qB w + ((tris w)[j]).2.2) := by
  by_cases hj : j < (tris w).length
  · have hr : (triRows w).getD j [] = triRow (qB w) (tris w)[j] := by
      simp [triRows, List.getD_eq_getElem?_getD, hj]
    obtain ⟨h1, h2, h3⟩ := dr_tris_lt w _ (List.getElem_mem hj)
    rw [hr, dr_triRow_getD _ _ h1 h2 h3]
    exact ⟨fun h => ⟨hj, h⟩, fun ⟨_, h⟩ => h⟩
  · have hr : (triRows w).getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [triRows]; omega)]; rfl
    rw [hr]; simp [hj]

theorem tcr_tri_lt (w : List SatSym) (j p : ℕ)
    (h : ((triRows w).getD j []).getD p zero = pos) : p < 3 * qB w := by
  obtain ⟨hj, h⟩ := (tcr_tri_getD w j p).1 h
  obtain ⟨h1, h2, h3⟩ := dr_tris_lt w _ (List.getElem_mem hj)
  omega

/-- Two points of the same class contained in the same triple are equal. -/
theorem tcr_tri_eq (w : List SatSym) (j p p' : ℕ)
    (h : ((triRows w).getD j []).getD p zero = pos)
    (h' : ((triRows w).getD j []).getD p' zero = pos)
    (hA : (p < qB w ∨ p = 3 * qB w) ↔ (p' < qB w ∨ p' = 3 * qB w))
    (hB : ((qB w ≤ p ∧ p < 2 * qB w) ∨ p = 3 * qB w + 1) ↔
      ((qB w ≤ p' ∧ p' < 2 * qB w) ∨ p' = 3 * qB w + 1)) : p = p' := by
  obtain ⟨hj, h⟩ := (tcr_tri_getD w j p).1 h
  obtain ⟨_, h'⟩ := (tcr_tri_getD w j p').1 h'
  obtain ⟨h1, h2, h3⟩ := dr_tris_lt w _ (List.getElem_mem hj)
  generalize (tris w)[j] = t at *
  omega

/-- The rows of `TCI w` after the header and budget. -/
abbrev tcr_rows (w : List SatSym) : List (List SatSym) := tA (qB w) :: tB (qB w) :: triRows w

theorem tcr_rows_len (w : List SatSym) : (tcr_rows w).length = (triRows w).length + 2 := by
  simp

theorem tcr_sc_to_tc (w : List SatSym) (S : Finset ℕ) (hS : S.card ≤ qB w)
    (hSl : ∀ i ∈ S, i < (triRows w).length)
    (hcov : ∀ p < 3 * qB w, ∃ i ∈ S, ((triRows w).getD i []).getD p zero = pos) :
    TCLang (TCI w) := by
  set q := qB w with hq
  refine ⟨_, _, _, tcr_clauses w, insert 0 (insert 1 (S.image (· + 2))), ?_, ?_, ?_⟩
  · simp only [List.length_replicate]
    have := Finset.card_insert_le 0 (insert 1 (S.image (· + 2)))
    have := Finset.card_insert_le 1 (S.image (· + 2))
    have := Finset.card_image_le (s := S) (f := (· + 2))
    omega
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_image] at hi
    simp only [List.length_cons]
    rcases hi with rfl | rfl | ⟨j, hj, rfl⟩
    · omega
    · omega
    · have := hSl j hj; omega
  · simp only [List.length_replicate]
    -- the case `p < 3q`
    have key : ∀ p < 3 * q, ∀ p' < 3 * q + 3, p ≠ p' →
        ∃ i ∈ insert 0 (insert 1 (S.image (· + 2))),
          ¬(((tcr_rows w).getD i []).getD p zero = pos ↔
            ((tcr_rows w).getD i []).getD p' zero = pos) := by
      intro p hp p' _ hne
      by_cases hA : (p < q ∨ p = 3 * q) ↔ (p' < q ∨ p' = 3 * q)
      · by_cases hB : ((q ≤ p ∧ p < 2 * q) ∨ p = 3 * q + 1) ↔
            ((q ≤ p' ∧ p' < 2 * q) ∨ p' = 3 * q + 1)
        · obtain ⟨j, hj, hpj⟩ := hcov p hp
          refine ⟨j + 2, by simp [hj], ?_⟩
          simp only [List.getD_cons_succ]
          intro hiff
          exact hne (tcr_tri_eq w j p p' hpj (hiff.1 hpj) hA hB)
        · refine ⟨1, by simp, ?_⟩
          simp only [List.getD_cons_succ, List.getD_cons_zero, tcr_tB_getD]
          exact hB
      · refine ⟨0, by simp, ?_⟩
        simp only [List.getD_cons_zero, tcr_tA_getD]
        exact hA
    intro p hp p' hp' hne
    by_cases h1 : p < 3 * q
    · exact key p h1 p' hp' hne
    by_cases h2 : p' < 3 * q
    · obtain ⟨i, hi, h⟩ := key p' h2 p hp (Ne.symm hne)
      exact ⟨i, hi, fun hh => h hh.symm⟩
    -- both among `w₀, x₀, y₀`: `tA` or `tB` separates
    by_cases h3 : p = 3 * q ∨ p' = 3 * q
    · refine ⟨0, by simp, ?_⟩
      simp only [List.getD_cons_zero, tcr_tA_getD]
      omega
    · refine ⟨1, by simp, ?_⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero, tcr_tB_getD]
      omega

theorem tcr_tc_to_sc (w : List SatSym) (h : TCLang (TCI w)) :
    ∃ S : Finset ℕ, S.card ≤ qB w ∧ (∀ i ∈ S, i < (triRows w).length) ∧
      ∀ p < 3 * qB w, ∃ i ∈ S, ((triRows w).getD i []).getD p zero = pos := by
  obtain ⟨u, kr, rs, hc, S, hS, hSl, hsep⟩ := h
  rw [tcr_clauses] at hc
  obtain ⟨rfl, hc'⟩ := List.cons.inj hc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
  set q := qB w with hq
  simp only [List.length_replicate] at hS hsep
  -- the separator of two points `≥ 3q` that are not separated by `tA` is `tB`, etc.
  have hrow : ∀ i p, ((tA q :: tB q :: triRows w).getD i []).getD p zero = pos ↔
      (i = 0 ∧ (p < q ∨ p = 3 * q)) ∨ (i = 1 ∧ ((q ≤ p ∧ p < 2 * q) ∨ p = 3 * q + 1)) ∨
        (2 ≤ i ∧ ((triRows w).getD (i - 2) []).getD p zero = pos) := by
    intro i p
    rcases i with _ | _ | j
    · simp only [List.getD_cons_zero, tcr_tA_getD]; simp
    · simp only [List.getD_cons_succ, List.getD_cons_zero, tcr_tB_getD]; simp
    · simp
  have hnot : ∀ i p, 3 * q ≤ p → ¬((triRows w).getD (i - 2) []).getD p zero = pos :=
    fun i p hp hh => by have := tcr_tri_lt w _ _ hh; omega
  have h0 : 0 ∈ S := by
    obtain ⟨i, hi, h⟩ := hsep (3 * q) (by omega) (3 * q + 2) (by omega) (by omega)
    rw [hrow, hrow] at h
    simp only [hnot i (3 * q) (by omega), hnot i (3 * q + 2) (by omega), and_false,
      or_false] at h
    by_contra hn
    have : i ≠ 0 := fun e => hn (e ▸ hi)
    omega
  have h1 : 1 ∈ S := by
    obtain ⟨i, hi, h⟩ := hsep (3 * q + 1) (by omega) (3 * q + 2) (by omega) (by omega)
    rw [hrow, hrow] at h
    simp only [hnot i (3 * q + 1) (by omega), hnot i (3 * q + 2) (by omega), and_false,
      or_false] at h
    by_contra hn
    have : i ≠ 1 := fun e => hn (e ▸ hi)
    omega
  refine ⟨((S.erase 0).erase 1).image (· - 2), ?_, ?_, ?_⟩
  · have := Finset.card_image_le (s := (S.erase 0).erase 1) (f := (· - 2))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, h1⟩),
      Finset.card_erase_of_mem h0] at this
    omega
  · intro j hj
    simp only [Finset.mem_image, Finset.mem_erase] at hj
    obtain ⟨i, ⟨hi1, hi0, hi⟩, rfl⟩ := hj
    have := hSl i hi
    simp only [List.length_cons] at this
    omega
  · intro p hp
    -- the partner of `p` in its class
    obtain ⟨p', hp'1, hp'2, hpA, hpB⟩ : ∃ p', 3 * q ≤ p' ∧ p' < 3 * q + 3 ∧
        ((p < q ∨ p = 3 * q) ↔ (p' < q ∨ p' = 3 * q)) ∧
        (((q ≤ p ∧ p < 2 * q) ∨ p = 3 * q + 1) ↔ ((q ≤ p' ∧ p' < 2 * q) ∨ p' = 3 * q + 1)) := by
      by_cases ha : p < q
      · exact ⟨3 * q, by omega, by omega, by omega, by omega⟩
      by_cases hb : p < 2 * q
      · exact ⟨3 * q + 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨3 * q + 2, by omega, by omega, by omega, by omega⟩
    obtain ⟨i, hi, h⟩ := hsep p (by omega) p' hp'2 (by omega)
    rw [hrow, hrow] at h
    simp only [hnot i p' hp'1, and_false, or_false] at h
    by_cases hm : ((triRows w).getD (i - 2) []).getD p zero = pos
    · simp only [hm, and_true] at h
      refine ⟨i - 2, Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hi⟩⟩,
        rfl⟩, hm⟩ <;> omega
    · simp only [hm, and_false, or_false] at h
      omega

theorem tcr_sc_iff_tc (w : List SatSym) : SCLang (SCI w) ↔ TCLang (TCI w) := by
  constructor
  · rintro ⟨u, kr, rs, hc, S, hS, hSl, hcov⟩
    rw [sr_clauses] at hc
    obtain ⟨rfl, hc'⟩ := List.cons.inj hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
    simp only [List.length_replicate] at hS hcov
    exact tcr_sc_to_tc w S hS hSl hcov
  · intro h
    obtain ⟨S, hS, hSl, hcov⟩ := tcr_tc_to_sc w h
    exact ⟨_, _, _, sr_clauses w, S, by simpa using hS, hSl, by simpa using hcov⟩

/-- **3DM ≤ MINIMUM TEST COLLECTION** on the reduction instances. -/
theorem dm_iff_tc (w : List SatSym) : DMLang (DMI w) ↔ TCLang (TCI w) :=
  ((dm_iff_covT w).trans (x3c_iff_covT w).symm).trans ((x3c_iff_sc w).trans (tcr_sc_iff_tc w))

end Pnp.Karp.TestColl
