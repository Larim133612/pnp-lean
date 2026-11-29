import Pnp.Karp.HamNPC
import Pnp.Karp.HamCompRed
import Pnp.Karp.HamCompProg
import Pnp.Karp.HamCompNP

/-!
# HAMILTONIAN COMPLETION is NP-complete (official definitions)

`HCLang` (`Pnp/Karp/HamComp.lean`, Garey–Johnson GT34) is NP-complete:

* `hc_in_np` (`Pnp/Karp/HamCompNP.lean`): membership in NP (certificate: the ordering `σ`);
* `uham_iff_hc` (`Pnp/Karp/HamCompRed.lean`): HAMILTONIAN CYCLE is the case `K = 0`;
* `uham_le_hc` (`Pnp/Karp/HamCompProg.lean`): the reduction program `x ↦ sep :: x`;
* HAMILTONIAN CYCLE is NP-complete (M40) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.HamComp

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN COMPLETION is NP-complete** (official definitions). -/
theorem hc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) HCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete hc_in_np uham_le_hc

end Pnp.Karp.HamComp
