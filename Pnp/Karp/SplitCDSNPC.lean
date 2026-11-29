import Pnp.Karp.DomSetNPC
import Pnp.Karp.SplitCDSRed
import Pnp.Karp.SplitCDSProg
import Pnp.Karp.SplitCDSNP

/-!
# CONNECTED DOMINATING SET in split graphs is NP-complete (official definitions)

* `scds_in_np` (`Pnp/Karp/SplitCDSNP.lean`): membership in NP;
* `ds_iff_scds` (`Pnp/Karp/SplitCDSRed.lean`): the word `cdp_CDI` of M135;
* `ds_le_scds_of` (`Pnp/Karp/SplitCDSProg.lean`): the program of M135;
* DOMINATING SET is NP-complete (M48) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.SplitCDS

open Pnp.CookLevin Pnp.Karp.DomSet Pnp.Karp.ConnDS

/-- **DOMINATING SET ≤ₚ split CONNECTED DOMINATING SET**. -/
theorem ds_le_scds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang SCDSLang :=
  ds_le_scds_of ds_iff_scds

/-- **CONNECTED DOMINATING SET in split graphs is NP-complete** (official definitions). -/
theorem scds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) SCDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ds_np_complete scds_in_np ds_le_scds

end Pnp.Karp.SplitCDS
