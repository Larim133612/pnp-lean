import Pnp.Karp.IndMatchRedA

/-!
# INDUCED MATCHING: correctness of the reduction from INDEPENDENT SET

`is_iff_im`: `ISLang x ↔ IMLang (IMI x)`.

* (→) `S ↦ {(u, n + u) | u ∈ S}`;
* (←) `E ↦ E.image Prod.fst` (first ends are `< n`, pairwise distinct, non-adjacent).
-/

namespace Pnp.Karp.IndMatch
open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.POKnap Pnp.Karp.IndSet

/-- **INDEPENDENT SET ≤ INDUCED MATCHING**: correctness of the instance `IMI x`. -/
theorem is_iff_im (x : List SatSym) : ISLang x ↔ IMLang (IMI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hI : IMI x = [] := by simp only [IMI, hx]
    unfold ISLang IMLang
    rw [hx, hI]; rfl
  unfold ISLang IMLang
  rw [imr_clauses hx, hx]
  simp only [imr_len]
  set n := rows.length with hn
  constructor
  · rintro ⟨S, hcard, hlt, hind⟩
    refine ⟨S.image fun u => (u, n + u), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]; exact hcard
    · intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      have := hlt u hu
      exact ⟨by simp only; omega, by simp only; omega,
        (imr_tAdj rows _ _).2 (Or.inr (Or.inl ⟨this, rfl⟩))⟩
    · intro e he f hf hef
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      have huv : u ≠ v := fun h => hef (h ▸ rfl)
      have hu' := hlt u hu
      have hv' := hlt v hv
      intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rw [imr_tAdj]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · refine ⟨huv, ?_⟩
        rintro (⟨-, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
        · rcases h with h | h
          · exact hind _ hu _ hv huv h
          · exact hind _ hv _ hu (Ne.symm huv) h
        all_goals omega
      all_goals exact ⟨by omega, by omega⟩
  · rintro ⟨E, hcard, hedge, hind⟩
    have hfst : ∀ e ∈ E, e.1 < n := by
      intro e he
      obtain ⟨h1, -, h3⟩ := hedge e he
      rcases (imr_tAdj rows _ _).1 h3 with h | h | h <;> omega
    have hinj : Set.InjOn Prod.fst (E : Set (ℕ × ℕ)) := by
      intro e he f hf h
      by_contra hne
      exact (hind e he f hf hne e.1 (by simp) f.1 (by simp)).1 h
    refine ⟨E.image Prod.fst, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj]; exact hcard
    · intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      exact hfst e he
    · intro i hi j hj hij hpos
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hj
      have hef : e ≠ f := fun h => hij (h ▸ rfl)
      refine (hind e he f hf hef e.1 (by simp) f.1 (by simp)).2 ?_
      exact (imr_tAdj rows _ _).2 (Or.inl ⟨hfst e he, hfst f hf, hij, Or.inl hpos⟩)

end Pnp.Karp.IndMatch
