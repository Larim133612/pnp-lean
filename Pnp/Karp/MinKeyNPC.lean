import Pnp.Karp.VertexCoverNPC
import Pnp.Karp.MinKeyRed
import Pnp.Karp.MinKeyProg
import Pnp.Karp.MinKeyNP

/-!
# MINIMUM CARDINALITY KEY is NP-complete (official definitions)

`MKLang` (`Pnp/Karp/MinKey.lean`, Garey–Johnson SR26) is NP-complete:

* `mk_in_np` (`Pnp/Karp/MinKeyNP.lean`): membership in NP;
* `vc_iff_mk` (`Pnp/Karp/MinKeyRed.lean`): vertex and edge attributes;
* `vc_le_mk_of` (`Pnp/Karp/MinKeyProg.lean`): the reduction program;
* VERTEX COVER is NP-complete (M35) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.MinKey

open Pnp.CookLevin Pnp.Karp.VertexCover

/-- **VERTEX COVER ≤ₚ MINIMUM CARDINALITY KEY**. -/
theorem vc_le_mk :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang MKLang :=
  vc_le_mk_of vc_iff_mk

/-- **MINIMUM CARDINALITY KEY is NP-complete** (official definitions). -/
theorem mk_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MKLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ vertexCover_np_complete mk_in_np vc_le_mk

end Pnp.Karp.MinKey
