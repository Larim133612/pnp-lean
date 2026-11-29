import Pnp.Karp.PCSNPC
import Pnp.Karp.SchedIDRed
import Pnp.Karp.SchedIDProg
import Pnp.Karp.SchedIDNP

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES is NP-complete (official definitions)

`SIDLang` (`Pnp/Karp/SchedID.lean`, Garey–Johnson SS11) is NP-complete:

* `sid_in_np` (`Pnp/Karp/SchedIDNP.lean`): membership in NP;
* `pcs_iff_sid` (`Pnp/Karp/SchedIDRed.lean`): a common deadline;
* `pcs_le_sid_of` (`Pnp/Karp/SchedIDProg.lean`): the reduction program;
* PRECEDENCE CONSTRAINED SCHEDULING is NP-complete (M125) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.SchedID

open Pnp.CookLevin Pnp.Karp.PCS

/-- **PRECEDENCE CONSTRAINED SCHEDULING ≤ₚ SCHEDULING WITH INDIVIDUAL DEADLINES**. -/
theorem pcs_le_sid :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PCSLang SIDLang :=
  pcs_le_sid_of pcs_iff_sid

/-- **SCHEDULING WITH INDIVIDUAL DEADLINES is NP-complete** (official definitions). -/
theorem sid_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) SIDLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ pcs_np_complete sid_in_np pcs_le_sid

end Pnp.Karp.SchedID
