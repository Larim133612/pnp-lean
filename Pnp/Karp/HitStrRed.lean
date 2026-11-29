import Pnp.Karp.HitStr

/-!
# HITTING STRING: correctness of the reduction from SAT

`sat_iff_hs : SATLang w ↔ HSLang (HSI w)`.
-/

namespace Pnp.Karp.HitStr

open Pnp.CookLevin SatSym Pnp.Karp.Ham

theorem hsx_clause_lt (w : List SatSym) {c : List SatSym} (hc : c ∈ clauses w) :
    c.length < NV w := by
  have h : List.Sublist (c ++ [sep]) (Pnp.Karp.Clique.trunc w) := by
    unfold Pnp.Karp.Clique.trunc
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
  have := h.length_le
  simp at this
  unfold NV; omega

/-- Padding by `zero` does not change `getD _ zero`. -/
theorem hsx_getD_pad (c : List SatSym) (m i : ℕ) :
    (c ++ List.replicate m zero).getD i zero = c.getD i zero := by
  by_cases hi : i < c.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
  · have h1 : c.getD i zero = zero := List.getD_eq_default _ _ (by omega)
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_replicate]
    split_ifs <;> rfl

/-- For `|c| ≤ n`, `x` hits the padded row iff it satisfies the clause `c`. -/
theorem hsx_hits_pad (x : ℕ → Bool) (c : List SatSym) (n : ℕ) (hn : c.length ≤ n) :
    hits n x (c ++ List.replicate (n - c.length) zero) ↔ ClauseSat x c := by
  unfold hits ClauseSat
  simp only [hsx_getD_pad]
  constructor
  · rintro ⟨i, -, h⟩
    by_cases hi : i < c.length
    · refine ⟨i, hi, ?_⟩
      revert h; cases c.getD i zero <;> simp [litTrue]
    · exfalso
      rw [List.getD_eq_default _ _ (by omega)] at h
      simp at h
  · rintro ⟨i, hi, h⟩
    refine ⟨i, by omega, ?_⟩
    revert h; cases c.getD i zero <;> simp [litTrue]

theorem hsx_clauses (w : List SatSym) :
    clauses (HSI w) = List.replicate (NV w) zero ::
      (clauses w).map fun c => c ++ List.replicate (NV w - c.length) zero := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨d, hd, rfl⟩
  · simp
  · simp only [List.mem_append, List.mem_replicate, not_or]
    exact ⟨Pnp.Karp.Clique.sep_not_mem_clauses w d hd, by simp⟩

theorem sat_iff_hs (w : List SatSym) : SATLang w ↔ HSLang (HSI w) := by
  unfold HSLang
  rw [hsx_clauses, clauses_sat_iff]
  simp only [List.length_replicate, List.forall_mem_map]
  have hp : ∀ x : ℕ → Bool, (∀ c ∈ clauses w,
      hits (NV w) x (c ++ List.replicate (NV w - c.length) zero)) ↔ ∀ c ∈ clauses w, ClauseSat x c :=
    fun x => forall₂_congr fun c hc => hsx_hits_pad x c _ (hsx_clause_lt w hc).le
  simp only [hp]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun c hc => ?_, a, ha⟩
    have := hsx_clause_lt w hc
    simp; omega
  · rintro ⟨-, a, ha⟩; exact ⟨a, ha⟩

end Pnp.Karp.HitStr
