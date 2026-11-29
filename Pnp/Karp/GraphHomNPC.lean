import Pnp.Karp.ColorNPC
import Pnp.Karp.GraphHomRed
import Pnp.Karp.GraphHomProg
import Pnp.Karp.GraphHomNP

/-!
# GRAPH HOMOMORPHISM is NP-complete (official definitions)

`HomLang` (`Pnp/Karp/GraphHom.lean`, Garey–Johnson GT52) is NP-complete:

* `hom_in_np` (`Pnp/Karp/GraphHomNP.lean`): membership in NP (certificate: the map `f`);
* `col_iff_hom` (`Pnp/Karp/GraphHomRed.lean`): 3-COLORING is the case `H = K₃`;
* `col_le_hom_of` (`Pnp/Karp/GraphHomProg.lean`): the reduction program `w ↦ HomI w`;
* 3-COLORING is NP-complete (M36) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.GraphHom

open Pnp.CookLevin Pnp.Karp.Color

/-- **3-COLORING ≤ₚ GRAPH HOMOMORPHISM**. -/
theorem col_le_hom :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) ColLang HomLang :=
  col_le_hom_of col_iff_hom

/-- **GRAPH HOMOMORPHISM is NP-complete** (official definitions). -/
theorem hom_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) HomLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ col_np_complete hom_in_np col_le_hom

end Pnp.Karp.GraphHom
