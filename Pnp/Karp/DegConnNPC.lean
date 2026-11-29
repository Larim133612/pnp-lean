import Pnp.Karp.HamNPC
import Pnp.Karp.DegConnRed
import Pnp.Karp.DegConnProg
import Pnp.Karp.DegConnNP

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH is NP-complete (official definitions)

`DCLang` (`Pnp/Karp/DegConn.lean`, Garey–Johnson GT26) is NP-complete:

* `dc_in_np` (`Pnp/Karp/DegConnNP.lean`): membership in NP (certificate: the edge set `E'` and a path for every pair);
* `uham_iff_dc` (`Pnp/Karp/DegConnRed.lean`): `d = 2`, `K = max n 3`;
* `uham_le_dc_of` (`Pnp/Karp/DegConnProg.lean`): the reduction program `DCI`;
* HAMILTONIAN CYCLE is NP-complete (M40) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.DegConn

open Pnp.CookLevin Pnp.Karp.Ham

/-- **DEGREE-BOUNDED CONNECTED SUBGRAPH is NP-complete** (official definitions). -/
theorem dc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) DCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete dc_in_np (uham_le_dc_of uham_iff_dc)

end Pnp.Karp.DegConn
