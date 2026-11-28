import Pnp.Karp.OneInThreeRed
import Pnp.Karp.OneInThreeProg
import Pnp.Karp.OneInThreeNP

/-!
# ONE-IN-THREE 3SAT is NP-complete (official definitions)

`OILang` (`Pnp/Karp/OneInThree.lean`, Garey–Johnson LO4) is NP-complete:

* `oi_in_np` (`Pnp/Karp/OneInThreeNP.lean`): membership in NP;
* `sat_iff_oi` (`Pnp/Karp/OneInThreeRed.lean`): correctness of `oiI = oiT ∘ red` (Schaefer's
  gadget applied to the 3-SAT instance of M34);
* `sat_le_oi_of` (`Pnp/Karp/OneInThreeProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.OneInThree

open Pnp.CookLevin

/-- **SAT ≤ₚ ONE-IN-THREE 3SAT**. -/
theorem sat_le_oi :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang OILang :=
  sat_le_oi_of sat_iff_oi

/-- **ONE-IN-THREE 3SAT is NP-complete** (official definitions). -/
theorem oi_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) OILang :=
  Pnp.Karp.np_complete_of_sat_reduces oi_in_np sat_le_oi

end Pnp.Karp.OneInThree
