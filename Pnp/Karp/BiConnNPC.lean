import Pnp.Karp.HamNPC
import Pnp.Karp.BiConnRed
import Pnp.Karp.BiConnProg
import Pnp.Karp.BiConnNP

/-!
# MINIMUM 2-CONNECTED SUBGRAPH is NP-complete (official definitions)

`BCLang` (`Pnp/Karp/BiConn.lean`, Garey–Johnson GT31 with `K = 2`) is NP-complete:

* `bc_in_np` (`Pnp/Karp/BiConnNP.lean`): membership in NP;
* `uham_iff_bc` (`Pnp/Karp/BiConnRed.lean`): HAMILTONIAN CYCLE is the case `B = n`;
* `uham_le_bc_of` (`Pnp/Karp/BiConnProg.lean`): the reduction program `x ↦ BCI x`;
* HAMILTONIAN CYCLE is NP-complete (M40) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BiConn

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN CYCLE ≤ₚ MINIMUM 2-CONNECTED SUBGRAPH**. -/
theorem uham_le_bc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang BCLang :=
  uham_le_bc_of uham_iff_bc

/-- **MINIMUM 2-CONNECTED SUBGRAPH is NP-complete** (official definitions). -/
theorem bc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete bc_in_np uham_le_bc

end Pnp.Karp.BiConn
