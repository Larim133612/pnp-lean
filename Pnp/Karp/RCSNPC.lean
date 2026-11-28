import Pnp.Karp.RCSRed
import Pnp.Karp.RCSProg
import Pnp.Karp.RCSNP
import Pnp.Karp.ThreePartUNPC

/-!
# RESOURCE CONSTRAINED SCHEDULING is strongly NP-complete (unary encoding, official definitions)

`RCSLang` (`Pnp/Karp/RCS.lean`: Garey–Johnson SS10 with unit-length tasks, one resource, every
number in unary) is NP-complete, hence NP-complete in the strong sense.

* `rcs_in_np` (`Pnp/Karp/RCSNP.lean`): membership in NP;
* `sat_iff_rcs` (`Pnp/Karp/RCSRed.lean`): via unary 3-PARTITION (M64) and the generic
  transformer `rcsT` (`P = 3`, bound `B`, deadline `m`);
* `sat_le_rcs_of` (`Pnp/Karp/RCSProg.lean`): the reduction program `rcsT ∘ tpup_F ∘ DMI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.RCS

open Pnp.CookLevin

/-- **SAT ≤ₚ unary RESOURCE CONSTRAINED SCHEDULING**. -/
theorem sat_le_rcs :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang RCSLang :=
  sat_le_rcs_of sat_iff_rcs

/-- **RESOURCE CONSTRAINED SCHEDULING is strongly NP-complete** (unit tasks, one resource):
the unary version is NP-complete for the official definitions. -/
theorem rcs_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) RCSLang :=
  Pnp.Karp.np_complete_of_sat_reduces rcs_in_np sat_le_rcs

end Pnp.Karp.RCS
