import Pnp.Karp.TspNPC
import Pnp.Karp.QAPRed
import Pnp.Karp.QAPProg
import Pnp.Karp.QAPNP

/-!
# QUADRATIC ASSIGNMENT (unary) is NP-complete (official definitions)

`QAPLang` (`Pnp/Karp/QAP.lean`, Garey–Johnson ND43, numbers in unary, so strongly
NP-complete) is NP-complete:

* `qap_in_np` (`Pnp/Karp/QAPNP.lean`): membership in NP;
* `uham_iff_qap` (`Pnp/Karp/QAPRed.lean`): cycle costs and TSP distances;
* `uham_le_qap_of` (`Pnp/Karp/QAPProg.lean`): the reduction program;
* HAMILTONIAN CYCLE is NP-complete and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.QAP

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN CYCLE ≤ₚ QUADRATIC ASSIGNMENT**. -/
theorem uham_le_qap :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang QAPLang :=
  uham_le_qap_of uham_iff_qap

/-- **QUADRATIC ASSIGNMENT (unary) is NP-complete** (official definitions). -/
theorem qap_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) QAPLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete qap_in_np uham_le_qap

end Pnp.Karp.QAP
