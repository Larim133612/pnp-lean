import Pnp.Karp.TwoFlowRedD

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW: correctness of the reduction from SAT

`sat_iff_tc`: `SATLang w ↔ TCLang (tcI w)`.  Helper files: `TwoFlowRedA` (vertex arithmetic,
neighbourhoods, encoding), `TwoFlowRedB` (backward direction), `TwoFlowRedC`/`TwoFlowRedD`
(forward direction).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin

theorem sat_iff_tc (w : List SatSym) : SATLang w ↔ TCLang (tcI w) := by
  rw [clauses_sat_iff]
  refine ⟨fun ⟨a, ha⟩ => tcr_fwd w a ha, fun h => ?_⟩
  obtain ⟨f, g, hc, hf, hg⟩ := (tcr_lang w).1 h
  exact tcr_bwd hc hf hg

end Pnp.Karp.TwoFlow
