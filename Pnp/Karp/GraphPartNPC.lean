import Pnp.Karp.GraphPartRed
import Pnp.Karp.GraphPartProg
import Pnp.Karp.GraphPartNP

/-!
# GRAPH PARTITIONING is strongly NP-complete (official definitions)

`GPLang` (`Pnp/Karp/GraphPart.lean`, Garey–Johnson ND14, all numbers in unary) is NP-complete.

* `gp_in_np` (`Pnp/Karp/GraphPartNP.lean`): membership in NP (certificate: the class map);
* `sat_iff_gp` (`Pnp/Karp/GraphPartRed.lean`): via unary 3-PARTITION (M64), complete graph plus
  doubled group pairs;
* `sat_le_gp_of` (`Pnp/Karp/GraphPartProg.lean`): the reduction program `gpT ∘ TPUI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin

/-- **SAT ≤ₚ GRAPH PARTITIONING**. -/
theorem sat_le_gp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang GPLang :=
  sat_le_gp_of sat_iff_gp

/-- **GRAPH PARTITIONING is strongly NP-complete** (official definitions). -/
theorem gp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) GPLang :=
  Pnp.Karp.np_complete_of_sat_reduces gp_in_np sat_le_gp

end Pnp.Karp.GraphPart
