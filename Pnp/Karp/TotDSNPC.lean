import Pnp.Karp.DomSetNPC
import Pnp.Karp.TotDSRed
import Pnp.Karp.TotDSProg
import Pnp.Karp.TotDSNP

/-!
# TOTAL DOMINATING SET is NP-complete (official definitions)

`TDSLang` (`Pnp/Karp/TotDS.lean`, Pfaff–Laskar–Hedetniemi) is NP-complete:

* `tds_in_np` (`Pnp/Karp/TotDSNP.lean`): membership in NP;
* `ds_iff_tds` (`Pnp/Karp/TotDSRed.lean`): the closed-neighbourhood double, bound 2k;
* `ds_le_tds_of` (`Pnp/Karp/TotDSProg.lean`): the reduction program;
* DOMINATING SET is NP-complete (M48) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.TotDS

open Pnp.CookLevin Pnp.Karp.DomSet

/-- **DOMINATING SET ≤ₚ TOTAL DOMINATING SET**. -/
theorem ds_le_tds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang TDSLang :=
  ds_le_tds_of ds_iff_tds

/-- **TOTAL DOMINATING SET is NP-complete** (official definitions). -/
theorem tds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) TDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ds_np_complete tds_in_np ds_le_tds

end Pnp.Karp.TotDS
