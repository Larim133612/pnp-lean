import Pnp.Karp.DomSetNPC
import Pnp.Karp.BipCDSRed
import Pnp.Karp.BipCDSProg
import Pnp.Karp.BipCDSNP

/-!
# CONNECTED DOMINATING SET in bipartite graphs is NP-complete (official definitions)

* `bcds_in_np` (`Pnp/Karp/BipCDSNP.lean`): membership in NP;
* `ds_iff_bcds` (`Pnp/Karp/BipCDSRed.lean`): the instance `BDI` of M130;
* `ds_le_bcds_of` (`Pnp/Karp/BipCDSProg.lean`): the program of M130;
* DOMINATING SET is NP-complete (M48) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BipCDS

open Pnp.CookLevin Pnp.Karp.DomSet Pnp.Karp.BipDS

/-- **DOMINATING SET ≤ₚ bipartite CONNECTED DOMINATING SET**. -/
theorem ds_le_bcds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang BCDSLang :=
  ds_le_bcds_of ds_iff_bcds

/-- **CONNECTED DOMINATING SET in bipartite graphs is NP-complete** (official definitions). -/
theorem bcds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BCDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ds_np_complete bcds_in_np ds_le_bcds

end Pnp.Karp.BipCDS
