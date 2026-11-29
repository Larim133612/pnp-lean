import Pnp.Karp.KCenterRed
import Pnp.Karp.KCenterProg
import Pnp.Karp.KCenterNP
import Pnp.Karp.Basic

/-!
# MINIMUM K-CENTER (unit lengths) is NP-complete (official definitions)

`KCLang` (`Pnp/Karp/KCenter.lean`, Garey–Johnson ND50 with all edge lengths `1`) is
NP-complete:

* `kc_in_np` (`Pnp/Karp/KCenterNP.lean`): membership in NP;
* `sat_iff_kc` (`Pnp/Karp/KCenterRed.lean`): `KCI w` is `DSI w` with `B = 1`;
* `sat_le_kc_of` (`Pnp/Karp/KCenterProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.KCenter

open Pnp.CookLevin

/-- **SAT ≤ₚ MINIMUM K-CENTER**. -/
theorem sat_le_kc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang KCLang :=
  sat_le_kc_of sat_iff_kc

/-- **MINIMUM K-CENTER (unit lengths) is NP-complete** (official definitions). -/
theorem kc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) KCLang :=
  Pnp.Karp.np_complete_of_sat_reduces kc_in_np sat_le_kc

end Pnp.Karp.KCenter
