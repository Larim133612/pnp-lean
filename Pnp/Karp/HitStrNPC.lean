import Pnp.Karp.HitStrRed
import Pnp.Karp.HitStrProg
import Pnp.Karp.HitStrNP

/-!
# HITTING STRING is NP-complete (official definitions)

`HSLang` (`Pnp/Karp/HitStr.lean`, Garey–Johnson SR12) is NP-complete:

* `hs_in_np` (`Pnp/Karp/HitStrNP.lean`): membership in NP (certificate: the string `x`);
* `sat_iff_hs` (`Pnp/Karp/HitStrRed.lean`): clauses are hitting-string rows;
* `sat_le_hs_of` (`Pnp/Karp/HitStrProg.lean`): the reduction program (pad each clause to `NV`);
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.HitStr

open Pnp.CookLevin

/-- **SAT ≤ₚ HITTING STRING**. -/
theorem sat_le_hs :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang HSLang :=
  sat_le_hs_of sat_iff_hs

/-- **HITTING STRING is NP-complete** (official definitions). -/
theorem hs_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) HSLang :=
  Pnp.Karp.np_complete_of_sat_reduces hs_in_np sat_le_hs

end Pnp.Karp.HitStr
