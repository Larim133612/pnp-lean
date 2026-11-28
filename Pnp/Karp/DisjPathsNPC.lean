import Pnp.Karp.DisjPathsRed
import Pnp.Karp.DisjPathsProg
import Pnp.Karp.DisjPathsNP

/-!
# DISJOINT CONNECTING PATHS is NP-complete (official definitions)

`DPLang` (`Pnp/Karp/DisjPaths.lean`, Garey–Johnson ND40) is NP-complete:

* `dp_in_np` (`Pnp/Karp/DisjPathsNP.lean`): membership in NP;
* `sat_iff_dp` (`Pnp/Karp/DisjPathsRed.lean`): correctness of the reduction `dpI` from SAT;
* `sat_le_dp_of` (`Pnp/Karp/DisjPathsProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.DisjPaths

open Pnp.CookLevin

/-- **SAT ≤ₚ DISJOINT CONNECTING PATHS**. -/
theorem sat_le_dp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang DPLang :=
  sat_le_dp_of sat_iff_dp

/-- **DISJOINT CONNECTING PATHS is NP-complete** (official definitions). -/
theorem dp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) DPLang :=
  Pnp.Karp.np_complete_of_sat_reduces dp_in_np sat_le_dp

end Pnp.Karp.DisjPaths
