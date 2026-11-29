import Pnp.Karp.DomSetNPC
import Pnp.Karp.BipTDSRed
import Pnp.Karp.BipTDSProg
import Pnp.Karp.BipTDSNP

/-!
# TOTAL DOMINATING SET in bipartite graphs is NP-complete (official definitions)

* `btds_in_np` (`Pnp/Karp/BipTDSNP.lean`): membership in NP;
* `ds_iff_btds` (`Pnp/Karp/BipTDSRed.lean`): the instance `TDI` of M132 is bipartite;
* `ds_le_btds_of` (`Pnp/Karp/BipTDSProg.lean`): the program of M132;
* DOMINATING SET is NP-complete (M48) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BipTDS

open Pnp.CookLevin Pnp.Karp.DomSet

/-- **DOMINATING SET ≤ₚ bipartite TOTAL DOMINATING SET**. -/
theorem ds_le_btds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang BTDSLang :=
  ds_le_btds_of ds_iff_btds

/-- **TOTAL DOMINATING SET in bipartite graphs is NP-complete** (official definitions). -/
theorem btds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BTDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ds_np_complete btds_in_np ds_le_btds

end Pnp.Karp.BipTDS
