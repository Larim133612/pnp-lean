import Pnp.Karp.PCSNPC
import Pnp.Karp.PreSchedRed
import Pnp.Karp.PreSchedProg
import Pnp.Karp.PreSchedNP

/-!
# PREEMPTIVE SCHEDULING is NP-complete (official definitions)

`PSLang` (`Pnp/Karp/PreSched.lean`, Garey–Johnson SS12) is NP-complete:

* `ps_in_np` (`Pnp/Karp/PreSchedNP.lean`): membership in NP;
* `pcs_iff_ps` (`Pnp/Karp/PreSchedRed.lean`): unit lengths;
* `pcs_le_ps_of` (`Pnp/Karp/PreSchedProg.lean`): the reduction program;
* PRECEDENCE CONSTRAINED SCHEDULING is NP-complete (M125) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.PreSched

open Pnp.CookLevin Pnp.Karp.PCS

/-- **PRECEDENCE CONSTRAINED SCHEDULING ≤ₚ PREEMPTIVE SCHEDULING**. -/
theorem pcs_le_ps :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PCSLang PSLang :=
  pcs_le_ps_of pcs_iff_ps

/-- **PREEMPTIVE SCHEDULING is NP-complete** (official definitions). -/
theorem ps_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) PSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ pcs_np_complete ps_in_np pcs_le_ps

end Pnp.Karp.PreSched
