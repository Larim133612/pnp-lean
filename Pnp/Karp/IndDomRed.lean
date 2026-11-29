import Pnp.Karp.IndDom
import Pnp.Karp.DomSetRed

/-!
# INDEPENDENT DOMINATING SET: correctness of the reduction from SAT

`sat_iff_ids`: the DOMINATING SET instance `DSI w` works.  (⇐) via `DomSet.sat_iff_ds`;
(⇒) the dominating set `{3j + (if a j then 0 else 1)}` of `sat_iff_ds` is independent: two
of its vertices lie in different triangles, and triangle rows are `pos` only in the own triangle.
-/

namespace Pnp.Karp.IndDom

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.HittingSet
  Pnp.Karp.DomSet

/-- Two vertices of the chosen set in the same triangle are equal. -/
theorem idr_same {a : ℕ → Bool} {j k : ℕ}
    (h : (3 * j + if a j then 0 else 1) / 3 = (3 * k + if a k then 0 else 1) / 3) :
    (3 * j + if a j then 0 else 1) = (3 * k + if a k then 0 else 1) := by
  have : j = k := by split at h <;> split at h <;> omega
  subst this; rfl

/-- **SAT ≤ INDEPENDENT DOMINATING SET**: correctness of the instance `DSI w`. -/
theorem sat_iff_ids (w : List SatSym) : SATLang w ↔ IDSLang (DSI w) := by
  constructor
  · intro hs
    rw [clauses_sat_iff] at hs
    unfold IDSLang
    rw [dsr_clauses]
    obtain ⟨a, ha⟩ := hs
    refine ⟨_, _, rfl, (Finset.range (NV w)).image fun j => 3 * j + if a j then 0 else 1,
      ?_, ?_, ?_, ?_⟩
    · simpa using (Finset.card_image_le).trans (Finset.card_range (NV w)).le
    · intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      have := Finset.mem_range.1 hj
      rw [dsr_len]; split <;> omega
    · intro v hv
      right
      rw [dsr_len] at hv
      by_cases hv3 : v < 3 * NV w
      · refine ⟨_, Finset.mem_image.2 ⟨v / 3, Finset.mem_range.2 (by omega), rfl⟩, Or.inl ?_⟩
        rw [dsr_row_tri w (by split <;> omega), dsr_tri_getD]
        split <;> omega
      · obtain ⟨i, rfl⟩ : ∃ i, v = 3 * NV w + i := ⟨v - 3 * NV w, by omega⟩
        have hi : i < (clauses w).length := by omega
        obtain ⟨j, hj, hl⟩ := ha _ (List.getElem_mem hi)
        have hjN : j < NV w := lt_trans hj (hsr_len_lt w (List.getElem_mem hi))
        cases h : (clauses w)[i].getD j zero <;> rw [h] at hl <;> simp only [litTrue] at hl
        · refine ⟨3 * j, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjN, by simp [hl]⟩, Or.inr ?_⟩
          rw [dsr_row_cl w hi, dsr_trp_getD]; left; refine ⟨by omega, ?_⟩
          rw [show 3 * j / 3 = j by omega, h]
        · refine ⟨3 * j + 1, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjN, by simp [hl]⟩,
            Or.inr ?_⟩
          rw [dsr_row_cl w hi, dsr_trp_getD]; right; refine ⟨by omega, ?_⟩
          rw [show (3 * j + 1) / 3 = j by omega, h]
    · intro u hu v hv huv hadj
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
      have hj' := Finset.mem_range.1 hj
      have hk' := Finset.mem_range.1 hk
      rcases hadj with hadj | hadj
      · rw [dsr_row_tri w (by split <;> omega), dsr_tri_getD] at hadj
        exact huv (idr_same hadj.2.symm)
      · rw [dsr_row_tri w (by split <;> omega), dsr_tri_getD] at hadj
        exact huv (idr_same hadj.2)
  · rintro ⟨kr, rows, he, D, hcard, hlt, hdom, -⟩
    exact (sat_iff_ds w).2 ⟨kr, rows, he, D, hcard, hlt, hdom⟩

end Pnp.Karp.IndDom
