import Pnp.Karp.DomSetNPC
import Pnp.Karp.ConnDSRed
import Pnp.Karp.ConnDSProg
import Pnp.Karp.ConnDSNP

/-!
# CONNECTED DOMINATING SET is NP-complete (official definitions)

* `cds_in_np` (`Pnp/Karp/ConnDSNP.lean`): membership in NP;
* `ds_iff_cds` (`Pnp/Karp/ConnDSRed.lean`): the split graph (clique + closed neighbourhoods);
* `ds_le_cds_of` (`Pnp/Karp/ConnDSProg.lean`): the reduction program;
* DOMINATING SET is NP-complete (M48) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.ConnDS

open Pnp.CookLevin Pnp.Karp.DomSet

/-- **DOMINATING SET ≤ₚ CONNECTED DOMINATING SET**. -/
theorem ds_le_cds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang CDSLang :=
  ds_le_cds_of ds_iff_cds

/-- **CONNECTED DOMINATING SET is NP-complete** (official definitions). -/
theorem cds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) CDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ds_np_complete cds_in_np ds_le_cds

end Pnp.Karp.ConnDS
