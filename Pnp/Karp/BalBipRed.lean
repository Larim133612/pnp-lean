import Pnp.Karp.BalBipRedD

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: correctness of the reduction from CLIQUE

* `bcr_generic`: `CliqueLang x ↔ BCLang (bcT x)` for every word `x` (forward: `bcr_fwd`; backward:
  `bcr_bwd` for `k ≥ 2`, any `k`-subset of `[0, n)` for `k ≤ 1`; `n < k`: both sides false);
* `sat_iff_bc`: `SATLang w ↔ BCLang (BCI w)`, composing with `sat_iff_clique` (M35).
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin SatSym Pnp.Karp.Clique

theorem bcr_generic (x : List SatSym) : CliqueLang x ↔ BCLang (bcT x) := by
  unfold CliqueLang bcT
  generalize clauses x = c
  rcases c with _ | ⟨kr, rows⟩
  · simp [BCLang, clauses, clausesAux]
  dsimp only
  by_cases hlt : rows.length < kr.length
  · rw [if_pos hlt]
    have hc : clauses [zero, sep] = [[zero]] := rfl
    unfold BCLang; rw [hc]; dsimp only
    constructor
    · rintro ⟨S, hk, hS, -⟩
      have : S ⊆ Finset.range rows.length := fun i hi => Finset.mem_range.mpr (hS i hi)
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      omega
    · rintro ⟨A, -, hA, -, hlt', -⟩
      obtain ⟨a, ha⟩ : A.Nonempty := by rw [← Finset.card_pos, hA]; simp
      exact absurd (hlt' a ha) (by simp)
  · rw [if_neg hlt, bcr_lang]
    have hkn : kr.length ≤ rows.length := by omega
    constructor
    · rintro ⟨S, hk, hS, hp⟩
      exact bcr_fwd _ rows hkn S hk hS hp
    · rintro ⟨A, B, hA, hB, hlt', hp⟩
      by_cases hk2 : 2 ≤ kr.length
      · exact bcr_bwd _ rows hkn hk2 A B hA hB hlt' hp
      · refine ⟨Finset.range kr.length, by simp, fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · have := Finset.mem_range.mp hi; omega
        · have := Finset.mem_range.mp hi
          have := Finset.mem_range.mp hj
          omega

/-- **SAT ↔ BALANCED COMPLETE BIPARTITE SUBGRAPH** of the reduction instance. -/
theorem sat_iff_bc (w : List SatSym) : SATLang w ↔ BCLang (BCI w) :=
  (sat_iff_clique w).trans (bcr_generic (G w))

end Pnp.Karp.BalBip
