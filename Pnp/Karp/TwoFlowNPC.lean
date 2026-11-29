import Pnp.Karp.TwoFlowRed
import Pnp.Karp.TwoFlowProg
import Pnp.Karp.TwoFlowNP

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete (official definitions)

`TCLang` (`Pnp/Karp/TwoFlow.lean`, Garey–Johnson ND38, unit capacities, `R₁ = 1` in the
reduction) is NP-complete:

* `tc_in_np` (`Pnp/Karp/TwoFlowNP.lean`): membership in NP (the certificate gives the two flows
  as `0/1` matrices);
* `sat_iff_tc` (`Pnp/Karp/TwoFlowRed.lean`): correctness of the reduction `tcI` from SAT
  (Even–Itai–Shamir: commodity 1 picks one lane per variable, commodity 2 one true literal per
  clause);
* `sat_le_tc_of` (`Pnp/Karp/TwoFlowProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin

/-- **SAT ≤ₚ DIRECTED TWO-COMMODITY INTEGRAL FLOW**. -/
theorem sat_le_tc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang TCLang :=
  sat_le_tc_of sat_iff_tc

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete** (official definitions). -/
theorem tc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) TCLang :=
  Pnp.Karp.np_complete_of_sat_reduces tc_in_np sat_le_tc

end Pnp.Karp.TwoFlow
