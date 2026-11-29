import Pnp.Karp.HamNPC
import Pnp.Karp.RPPRed
import Pnp.Karp.RPPProg
import Pnp.Karp.RPPNP

/-!
# RURAL POSTMAN (unit lengths) is NP-complete (official definitions)

`RPPLang` (`Pnp/Karp/RPP.lean`, Garey–Johnson ND27, unit lengths) is NP-complete:

* `rpp_in_np` (`Pnp/Karp/RPPNP.lean`): membership in NP;
* `uham_iff_rpp` (`Pnp/Karp/RPPRed.lean`): one required edge per vertex;
* `uham_le_rpp_of` (`Pnp/Karp/RPPProg.lean`): the reduction program;
* HAMILTONIAN CYCLE is NP-complete and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.RPP

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN CYCLE ≤ₚ RURAL POSTMAN**. -/
theorem uham_le_rpp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang RPPLang :=
  uham_le_rpp_of uham_iff_rpp

/-- **RURAL POSTMAN (unit lengths) is NP-complete** (official definitions). -/
theorem rpp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) RPPLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete rpp_in_np uham_le_rpp

end Pnp.Karp.RPP
