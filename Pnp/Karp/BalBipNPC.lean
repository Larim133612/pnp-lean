import Pnp.Karp.BalBipRed
import Pnp.Karp.BalBipProg
import Pnp.Karp.BalBipNP

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH is NP-complete (official definitions)

`BCLang` (`Pnp/Karp/BalBip.lean`, Garey–Johnson GT24) is NP-complete.

* `bc_in_np` (`Pnp/Karp/BalBipNP.lean`): membership in NP (certificate: the sets `A`, `B`);
* `sat_iff_bc` (`Pnp/Karp/BalBipRed.lean`): via CLIQUE (M35), Johnson's vertex/edge-column construction;
* `sat_le_bc_of` (`Pnp/Karp/BalBipProg.lean`): the reduction program `bcT ∘ G`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin

/-- **SAT ≤ₚ BALANCED COMPLETE BIPARTITE SUBGRAPH**. -/
theorem sat_le_bc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang BCLang :=
  sat_le_bc_of sat_iff_bc

/-- **BALANCED COMPLETE BIPARTITE SUBGRAPH is NP-complete** (official definitions). -/
theorem bc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BCLang :=
  Pnp.Karp.np_complete_of_sat_reduces bc_in_np sat_le_bc

end Pnp.Karp.BalBip
