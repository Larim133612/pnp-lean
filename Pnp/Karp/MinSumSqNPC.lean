import Pnp.Karp.MinSumSqRed
import Pnp.Karp.MinSumSqProg
import Pnp.Karp.MinSumSqNP
import Pnp.Karp.ThreePartUNPC

/-!
# MINIMUM SUM OF SQUARES is strongly NP-complete (unary encoding, official definitions)

`MSSLang` (`Pnp/Karp/MinSumSq.lean`: Garey–Johnson SP19 with every number in unary) is
NP-complete, hence NP-complete in the strong sense.

* `mss_in_np` (`Pnp/Karp/MinSumSqNP.lean`): membership in NP;
* `sat_iff_mss` (`Pnp/Karp/MinSumSqRed.lean`): via unary 3-PARTITION (M64) and the generic
  transformer `mssT` (`K = m`, `J = m B²`; `Σ (s_g - B)² = Σ s_g² - m B²`);
* `sat_le_mss_of` (`Pnp/Karp/MinSumSqProg.lean`): the reduction program `mssT ∘ tpup_F ∘ DMI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.MinSumSq

open Pnp.CookLevin

/-- **SAT ≤ₚ unary MINIMUM SUM OF SQUARES**. -/
theorem sat_le_mss :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang MSSLang :=
  sat_le_mss_of sat_iff_mss

/-- **MINIMUM SUM OF SQUARES is strongly NP-complete**: the unary version is NP-complete for
the official definitions. -/
theorem mss_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MSSLang :=
  Pnp.Karp.np_complete_of_sat_reduces mss_in_np sat_le_mss

end Pnp.Karp.MinSumSq
