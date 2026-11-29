import Pnp.Karp.BipHPath
import Pnp.Karp.HPathRed

/-!
# bipartite HAMILTONIAN PATH: correctness of the instance `hpI`

`bham_iff_bhpath`: `w ∈ BHamLang ↔ hpI w ∈ BHPathLang`.  The Hamiltonian part is
`uham_iff_uhpath`; a 2-colouring `c` of `w` extends to `hpI w` by colouring the copy `n` as `0`
and the pendants `n + 1`, `n + 2` with the other colour, and a 2-colouring of `hpI w`
restricts to `w`.
-/

namespace Pnp.Karp.BipHPath

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.BipHam

/-- The extension of a colouring `c` of `w` to `hpI w`. -/
def bpr_c (w : List SatSym) (c : ℕ → Bool) (u : ℕ) : Bool :=
  if u < (clauses w).length then c u else if u = (clauses w).length then c 0 else !c 0

theorem bpr_col (w : List SatSym) (h0 : 0 < (clauses w).length) (c : ℕ → Bool)
    (hc : ∀ u < (clauses w).length, ∀ v < (clauses w).length, adjU w u v → c u ≠ c v)
    {u v : ℕ} (h : hpE w u v = true) : bpr_c w c u ≠ bpr_c w c v := by
  unfold hpE at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [decide_eq_true_eq] at h
    unfold bpr_c; rw [if_pos h1.1, if_pos h1.2]
    exact hc u h1.1 v h1.2 h
  · simp only [decide_eq_true_eq] at h
    unfold bpr_c; rw [if_neg (by omega), if_pos h2.1, if_pos h2.2]
    exact hc 0 h0 v h2.2 h.2
  · simp only [decide_eq_true_eq] at h
    subst h3 h
    unfold bpr_c; rw [if_neg (by omega), if_neg (by omega), if_pos h0]
    cases c 0 <;> simp
  · simp only [decide_eq_true_eq] at h
    subst h4 h
    unfold bpr_c; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    cases c 0 <;> simp

/-- **Correctness of `hpI`** for bipartite HAMILTONIAN CYCLE → bipartite HAMILTONIAN PATH. -/
theorem bham_iff_bhpath (w : List SatSym) : BHamLang w ↔ BHPathLang (hpI w) := by
  unfold BHamLang BHPathLang
  rw [← uham_iff_uhpath]
  by_cases h : 3 ≤ (clauses w).length
  · rw [hr_length w h]
    constructor
    · rintro ⟨⟨c, hc⟩, hu⟩
      refine ⟨⟨bpr_c w c, fun u hu v hv huv => ?_⟩, hu⟩
      rcases (hr_adj w h hu hv).1 huv with e | e
      · exact bpr_col w (by omega) c hc e
      · exact (bpr_col w (by omega) c hc e).symm
    · rintro ⟨⟨c, hc⟩, hu⟩
      exact ⟨⟨c, fun u hu v hv huv => hc u (by omega) v (by omega)
        ((hr_adj w h (by omega) (by omega)).2 ((hr_B_lt w hu hv).2 huv))⟩, hu⟩
  · exact iff_of_false (fun hw => h hw.2.1) (fun hw => h hw.2.1)

end Pnp.Karp.BipHPath
