import Pnp.Karp.PathPartRed
import Pnp.Karp.PathPartProg
import Pnp.Karp.PathPartNP
import Pnp.Karp.ThreeDMNPC

/-!
# PARTITION INTO PATHS OF LENGTH 2 is NP-complete (official definitions)

`PPLang` (`Pnp/Karp/PathPart.lean`, Garey–Johnson GT13) is NP-complete.

* `pp_in_np` (`Pnp/Karp/PathPartNP.lean`): membership in NP (certificate: a vertex ordering);
* `sat_iff_pp` (`Pnp/Karp/PathPartRed.lean`): via X3C (M46) and the nine-vertex gadget per triple;
* `sat_le_pp_of` (`Pnp/Karp/PathPartProg.lean`): the reduction program `ppT ∘ X3I`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.PathPart

open Pnp.CookLevin

/-- **SAT ≤ₚ PARTITION INTO PATHS OF LENGTH 2**. -/
theorem sat_le_pp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang PPLang :=
  sat_le_pp_of sat_iff_pp

/-- **PARTITION INTO PATHS OF LENGTH 2 is NP-complete** (official definitions). -/
theorem pp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) PPLang :=
  Pnp.Karp.np_complete_of_sat_reduces pp_in_np sat_le_pp

end Pnp.Karp.PathPart
