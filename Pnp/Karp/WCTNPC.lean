import Pnp.Karp.WCTRed
import Pnp.Karp.WCTProg
import Pnp.Karp.WCTNP
import Pnp.Karp.ThreePartUNPC

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is strongly NP-complete (unary, official
definitions)

`WCTLang` (`Pnp/Karp/WCT.lean`: Garey–Johnson SS13 with every number in unary, the number of
processors part of the instance) is NP-complete, hence NP-complete in the strong sense.

* `wct_in_np` (`Pnp/Karp/WCTNP.lean`): membership in NP (certificate: processors and start
  times, normalised so that all tasks end by `K + Σ ℓ`);
* `sat_iff_wct` (`Pnp/Karp/WCTRed.lean`): via unary 3-PARTITION (M64) and the generic
  transformer `wctT` (tasks with weight = length, `m` processors, `K = (m B² + Σ a²) / 2`),
  using the one-processor bounds of `Pnp/Karp/WCTLB.lean` and `msr_all_eq` (M69);
* `sat_le_wct_of` (`Pnp/Karp/WCTProg.lean`): the reduction program `wctT ∘ tpup_F ∘ DMI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.WCT

open Pnp.CookLevin

/-- **SAT ≤ₚ unary SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME**. -/
theorem sat_le_wct :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang WCTLang :=
  sat_le_wct_of sat_iff_wct

/-- **SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is strongly NP-complete**: the unary
version is NP-complete for the official definitions. -/
theorem wct_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) WCTLang :=
  Pnp.Karp.np_complete_of_sat_reduces wct_in_np sat_le_wct

end Pnp.Karp.WCT
