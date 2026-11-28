import Pnp.Karp.SetSplitRed
import Pnp.Karp.SetSplitProg
import Pnp.Karp.SetSplitNP

/-!
# SET SPLITTING is NP-complete (official definitions)

`SSLang` (`Pnp/Karp/SetSplit.lean`, Garey–Johnson SP4) is NP-complete.

* `ss_in_np` (`Pnp/Karp/SetSplitNP.lean`): membership in NP (certificate: the partition);
* `sat_iff_ss` (`Pnp/Karp/SetSplitRed.lean`): via NAE-3SAT (M60);
* `sat_le_ss_of` (`Pnp/Karp/SetSplitProg.lean`): the reduction program `ssT ∘ naeI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.SetSplit

open Pnp.CookLevin

/-- **SAT ≤ₚ SET SPLITTING**. -/
theorem sat_le_ss :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang SSLang :=
  sat_le_ss_of sat_iff_ss

/-- **SET SPLITTING is NP-complete** (official definitions). -/
theorem ss_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) SSLang :=
  Pnp.Karp.np_complete_of_sat_reduces ss_in_np sat_le_ss

end Pnp.Karp.SetSplit
