import Pnp.Karp.TestCollRed
import Pnp.Karp.TestCollProg
import Pnp.Karp.TestCollNP
import Pnp.Karp.ThreeDMNPC

/-!
# MINIMUM TEST COLLECTION is NP-complete (official definitions)

`TCLang` (`Pnp/Karp/TestColl.lean`) is NP-complete:

* `tc_in_np` (`Pnp/Karp/TestCollNP.lean`): membership in NP;
* `dm_iff_tc` (`Pnp/Karp/TestCollRed.lean`): the 3DM instance `DMI w` of a formula has a perfect
  matching iff the test collection instance `TCI w` has `q + 2` separating tests; with
  `sat_iff_dm` (M46) the formula is satisfiable iff `TCI w ∈ TCLang`;
* `sat_le_tc_of` (`Pnp/Karp/TestCollProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.TestColl

open Pnp.CookLevin Pnp.Karp.ThreeDM

/-- The MINIMUM TEST COLLECTION reduction is correct. -/
theorem sat_iff_tc (w : List SatSym) : SATLang w ↔ TCLang (TCI w) :=
  (sat_iff_dm w).trans (dm_iff_tc w)

/-- **SAT ≤ₚ MINIMUM TEST COLLECTION** (official polynomial-time many-one reducibility). -/
theorem sat_le_tc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang TCLang :=
  sat_le_tc_of sat_iff_tc

/-- **MINIMUM TEST COLLECTION is NP-complete** for the official definitions
(`Millennium.NondeterministicPolynomialTimeComplete`). -/
theorem tc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) TCLang :=
  Pnp.Karp.np_complete_of_sat_reduces tc_in_np sat_le_tc

end Pnp.Karp.TestColl
