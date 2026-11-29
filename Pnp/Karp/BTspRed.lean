import Pnp.Karp.BTsp
import Pnp.Karp.TspRed

/-!
# BOTTLENECK TRAVELING SALESMAN: correctness of the reduction from HAMILTONIAN CYCLE

The budget row of `tspI w` is empty (`bv [] = 0`), and a sum of naturals is `≤ 0` iff every
summand is `≤ 0`, so `TSPLang (tspI w) ↔ BTSPLang (tspI w)`; conclude with `Tsp.uham_iff_tsp`.
-/

namespace Pnp.Karp.BTsp

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Tsp

theorem btr_tsp_iff (w : List SatSym) : TSPLang (tspI w) ↔ BTSPLang (tspI w) := by
  unfold TSPLang BTSPLang
  rw [tr_clauses]
  constructor
  · rintro ⟨Bd, M, he, h3, σ, hp, hc⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    refine ⟨[], _, rfl, h3, σ, hp, fun i hi => ?_⟩
    unfold tourCost at hc
    rw [show bv [] = 0 from rfl, tr_sum_zero] at hc
    exact (hc i hi).le
  · rintro ⟨Bd, M, he, h3, σ, hp, hc⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    refine ⟨[], _, rfl, h3, σ, hp, ?_⟩
    unfold tourCost
    rw [show bv [] = 0 from rfl, tr_sum_zero]
    intro i hi
    have := hc i hi
    rw [show bv [] = 0 from rfl] at this
    omega

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → BOTTLENECK TSP. -/
theorem uham_iff_btsp (w : List SatSym) : UHamLang w ↔ BTSPLang (tspI w) :=
  (uham_iff_tsp w).trans (btr_tsp_iff w)

end Pnp.Karp.BTsp
