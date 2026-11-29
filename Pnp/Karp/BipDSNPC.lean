import Pnp.Karp.DomSetNPC
import Pnp.Karp.BipDSRed
import Pnp.Karp.BipDSProg
import Pnp.Karp.BipDSNP

/-!
# DOMINATING SET in bipartite graphs is NP-complete (official definitions)

`BDSLang` (`Pnp/Karp/BipDS.lean`, Bertossi 1984) is NP-complete:

* `bds_in_np` (`Pnp/Karp/BipDSNP.lean`): membership in NP;
* `ds_iff_bds` (`Pnp/Karp/BipDSRed.lean`): closed neighbourhoods as a bipartite graph, plus `x — y`;
* `ds_le_bds_of` (`Pnp/Karp/BipDSProg.lean`): the reduction program;
* DOMINATING SET is NP-complete (M48) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BipDS

open Pnp.CookLevin Pnp.Karp.DomSet

/-- **DOMINATING SET ≤ₚ bipartite DOMINATING SET**. -/
theorem ds_le_bds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang BDSLang :=
  ds_le_bds_of ds_iff_bds

/-- **DOMINATING SET in bipartite graphs is NP-complete** (official definitions). -/
theorem bds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ds_np_complete bds_in_np ds_le_bds

end Pnp.Karp.BipDS
