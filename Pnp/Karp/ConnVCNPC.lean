import Pnp.Karp.VertexCoverNPC
import Pnp.Karp.ConnVCRed
import Pnp.Karp.ConnVCProg
import Pnp.Karp.ConnVCNP

/-!
# CONNECTED VERTEX COVER is NP-complete (official definitions)

`CVCLang` (`Pnp/Karp/ConnVC.lean`, Garey–Johnson 1977) is NP-complete:

* `cvc_in_np` (`Pnp/Karp/ConnVCNP.lean`): membership in NP;
* `vc_iff_cvc` (`Pnp/Karp/ConnVCRed.lean`): a universal vertex z with a pendant z', bound k + 1;
* `vc_le_cvc_of` (`Pnp/Karp/ConnVCProg.lean`): the reduction program;
* VERTEX COVER is NP-complete (M34) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.ConnVC

open Pnp.CookLevin Pnp.Karp.VertexCover

/-- **VERTEX COVER ≤ₚ CONNECTED VERTEX COVER**. -/
theorem vc_le_cvc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang CVCLang :=
  vc_le_cvc_of vc_iff_cvc

/-- **CONNECTED VERTEX COVER is NP-complete** (official definitions). -/
theorem cvc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) CVCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ vertexCover_np_complete cvc_in_np vc_le_cvc

end Pnp.Karp.ConnVC
