import Pnp.Karp.CommonSubRed
import Pnp.Karp.CommonSubProg
import Pnp.Karp.CommonSubNP

/-!
# LARGEST COMMON SUBGRAPH is NP-complete (official definitions)

`CSLang` (`Pnp/Karp/CommonSub.lean`, Garey–Johnson GT49) is NP-complete.

* `cs_in_np` (`Pnp/Karp/CommonSubNP.lean`): membership in NP (certificate: the map and the edges);
* `sat_iff_cs` (`Pnp/Karp/CommonSubRed.lean`): via CLIQUE (M35), `G₂ = K_k` plus isolated
  vertices, `K = k(k-1)/2`;
* `sat_le_cs_of` (`Pnp/Karp/CommonSubProg.lean`): the reduction program `csT ∘ G`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.CommonSub

open Pnp.CookLevin

/-- **SAT ≤ₚ LARGEST COMMON SUBGRAPH**. -/
theorem sat_le_cs :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang CSLang :=
  sat_le_cs_of sat_iff_cs

/-- **LARGEST COMMON SUBGRAPH is NP-complete** (official definitions). -/
theorem cs_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) CSLang :=
  Pnp.Karp.np_complete_of_sat_reduces cs_in_np sat_le_cs

end Pnp.Karp.CommonSub
