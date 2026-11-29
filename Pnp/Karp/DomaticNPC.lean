import Pnp.Karp.DomaticRed
import Pnp.Karp.DomaticProg
import Pnp.Karp.DomaticNP

/-!
# DOMATIC NUMBER is NP-complete (official definitions)

`DomLang` (`Pnp/Karp/Domatic.lean`, Garey–Johnson GT3) is NP-complete.

* `dm_in_np` (`Pnp/Karp/DomaticNP.lean`): membership in NP (certificate: the class map);
* `sat_iff_dm` (`Pnp/Karp/DomaticRed.lean`): via 3-COLORING (M36): clique + one vertex per pair;
* `sat_le_dm_of` (`Pnp/Karp/DomaticProg.lean`): the reduction program `dmT ∘ Color.G`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.Domatic

open Pnp.CookLevin

/-- **SAT ≤ₚ DOMATIC NUMBER**. -/
theorem sat_le_dm :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang DomLang :=
  sat_le_dm_of sat_iff_dm

/-- **DOMATIC NUMBER is NP-complete** (official definitions). -/
theorem dm_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) DomLang :=
  Pnp.Karp.np_complete_of_sat_reduces dm_in_np sat_le_dm

end Pnp.Karp.Domatic
