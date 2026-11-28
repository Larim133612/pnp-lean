import Pnp.Karp.PathForbRed
import Pnp.Karp.PathForbProg
import Pnp.Karp.PathForbNP

/-!
# PATH WITH FORBIDDEN PAIRS is NP-complete (official definitions)

`PFLang` (`Pnp/Karp/PathForb.lean`, Garey–Johnson GT54) is NP-complete:

* `pf_in_np` (`Pnp/Karp/PathForbNP.lean`): membership in NP;
* `sat_iff_pf` (`Pnp/Karp/PathForbRed.lean`): correctness of the reduction `pfI` from SAT;
* `sat_le_pf_of` (`Pnp/Karp/PathForbProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.PathForb

open Pnp.CookLevin

/-- **SAT ≤ₚ PATH WITH FORBIDDEN PAIRS**. -/
theorem sat_le_pf :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang PFLang :=
  sat_le_pf_of sat_iff_pf

/-- **PATH WITH FORBIDDEN PAIRS is NP-complete** (official definitions). -/
theorem pf_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) PFLang :=
  Pnp.Karp.np_complete_of_sat_reduces pf_in_np sat_le_pf

end Pnp.Karp.PathForb
