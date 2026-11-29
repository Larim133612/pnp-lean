import Pnp.Karp.HamNPC
import Pnp.Karp.MTspRed
import Pnp.Karp.MTspProg
import Pnp.Karp.MTspNP

/-!
# TRAVELING SALESMAN with the triangle inequality (unary) is NP-complete (official definitions)

`MTSPLang` (`Pnp/Karp/MTsp.lean`, Garey–Johnson ND22 comment, unary distances, so strongly NP-complete) is NP-complete:

* `mtsp_in_np` (`Pnp/Karp/MTspNP.lean`): membership in NP;
* `uham_iff_mtsp` (`Pnp/Karp/MTspRed.lean`): distances 1 on edges, 2 elsewhere;
* `uham_le_mtsp_of` (`Pnp/Karp/MTspProg.lean`): the reduction program;
* HAMILTONIAN CYCLE is NP-complete and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.MTsp

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN CYCLE ≤ₚ METRIC TSP**. -/
theorem uham_le_mtsp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang MTSPLang :=
  uham_le_mtsp_of uham_iff_mtsp

/-- **TRAVELING SALESMAN with the triangle inequality (unary) is NP-complete** (official definitions). -/
theorem mtsp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MTSPLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete mtsp_in_np uham_le_mtsp

end Pnp.Karp.MTsp
