import Pnp.Karp.SetCoverNPC
import Pnp.Karp.MaxLeafRed
import Pnp.Karp.MaxLeafProg
import Pnp.Karp.MaxLeafNP

/-!
# MAXIMUM LEAF SPANNING TREE is NP-complete (official definitions)

`MLLang` (`Pnp/Karp/MaxLeaf.lean`, Garey–Johnson ND2) is NP-complete:

* `ml_in_np` (`Pnp/Karp/MaxLeafNP.lean`): membership in NP;
* `sc_iff_ml` (`Pnp/Karp/MaxLeafRed.lean`): correctness of the reduction `mlT` from SET COVER;
* `sc_le_ml_of` (`Pnp/Karp/MaxLeafProg.lean`): the reduction program;
* SET COVER is NP-complete (`sc_np_complete`, M47) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.MaxLeaf

open Pnp.CookLevin Pnp.Karp.SetCover

/-- **SET COVER ≤ₚ MAXIMUM LEAF SPANNING TREE**. -/
theorem sc_le_ml :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SCLang MLLang :=
  sc_le_ml_of sc_iff_ml

/-- **MAXIMUM LEAF SPANNING TREE is NP-complete** (official definitions). -/
theorem ml_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MLLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ sc_np_complete ml_in_np sc_le_ml

end Pnp.Karp.MaxLeaf
