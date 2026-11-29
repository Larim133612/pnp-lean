import Pnp.Karp.KMedianRed
import Pnp.Karp.KMedianProg
import Pnp.Karp.KMedianNP
import Pnp.Karp.Basic

/-!
# MINIMUM K-MEDIAN (unit lengths) is NP-complete (official definitions)

`KMLang` (`Pnp/Karp/KMedian.lean`, Garey–Johnson ND51 with all edge lengths `1`) is
NP-complete:

* `km_in_np` (`Pnp/Karp/KMedianNP.lean`): membership in NP;
* `sat_iff_km` (`Pnp/Karp/KMedianRed.lean`): `KMI w` is `DSI w` with `B = n - K`;
* `sat_le_km_of` (`Pnp/Karp/KMedianProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.KMedian

open Pnp.CookLevin

/-- **SAT ≤ₚ MINIMUM K-MEDIAN**. -/
theorem sat_le_km :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang KMLang :=
  sat_le_km_of sat_iff_km

/-- **MINIMUM K-MEDIAN (unit lengths) is NP-complete** (official definitions). -/
theorem km_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) KMLang :=
  Pnp.Karp.np_complete_of_sat_reduces km_in_np sat_le_km

end Pnp.Karp.KMedian
