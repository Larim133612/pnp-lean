import Pnp.Karp.MinCutBRed
import Pnp.Karp.MinCutBProg
import Pnp.Karp.MinCutBNP

/-!
# MINIMUM CUT INTO BOUNDED SETS is NP-complete (official definitions)

`MBLang` (`Pnp/Karp/MinCutB.lean`, Garey–Johnson ND17, unit weights) is NP-complete.

* `mb_in_np` (`Pnp/Karp/MinCutBNP.lean`): membership in NP (certificate: the partition);
* `sat_iff_mb` (`Pnp/Karp/MinCutBRed.lean`): via MAX CUT (M56), complement of `G` plus isolated
  vertices;
* `sat_le_mb_of` (`Pnp/Karp/MinCutBProg.lean`): the reduction program `mbT ∘ MCI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.MinCutB

open Pnp.CookLevin

/-- **SAT ≤ₚ MINIMUM CUT INTO BOUNDED SETS**. -/
theorem sat_le_mb :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang MBLang :=
  sat_le_mb_of sat_iff_mb

/-- **MINIMUM CUT INTO BOUNDED SETS is NP-complete** (official definitions). -/
theorem mb_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MBLang :=
  Pnp.Karp.np_complete_of_sat_reduces mb_in_np sat_le_mb

end Pnp.Karp.MinCutB
