import Pnp.Karp.JobShopRed
import Pnp.Karp.JobShopProg
import Pnp.Karp.JobShopNP

/-!
# Two-processor JOB-SHOP SCHEDULING is strongly NP-complete (official definitions)

`JSLang` (`Pnp/Karp/JobShop.lean`, Garey–Johnson SS18 with `m = 2`, numbers in unary) is
NP-complete; since all numbers are unary this is NP-completeness in the strong sense.

* `js_in_np` (`Pnp/Karp/JobShopNP.lean`): membership in NP (certificate: the start times);
* `sat_iff_js` (`Pnp/Karp/JobShopRed.lean`): via unary BIN PACKING / 3-PARTITION;
* `sat_le_js_of` (`Pnp/Karp/JobShopProg.lean`): the reduction program `jsT ∘ TPUI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.JobShop

open Pnp.CookLevin

/-- **SAT ≤ₚ unary two-processor JOB-SHOP**. -/
theorem sat_le_js :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang JSLang :=
  sat_le_js_of sat_iff_js

/-- **Unary two-processor JOB-SHOP SCHEDULING is NP-complete** (official definitions). -/
theorem js_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) JSLang :=
  Pnp.Karp.np_complete_of_sat_reduces js_in_np sat_le_js

end Pnp.Karp.JobShop
