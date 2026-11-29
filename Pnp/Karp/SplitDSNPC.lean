import Pnp.Karp.VertexCoverNPC
import Pnp.Karp.SplitDSRed
import Pnp.Karp.SplitDSProg
import Pnp.Karp.SplitDSNP

/-!
# DOMINATING SET in split graphs is NP-complete (official definitions)

`SDSLang` (`Pnp/Karp/SplitDS.lean`, Bertossi 1984) is NP-complete:

* `sds_in_np` (`Pnp/Karp/SplitDSNP.lean`): membership in NP;
* `vc_iff_sds` (`Pnp/Karp/SplitDSRed.lean`): clique of vertices plus z, a vertex per pair, pendant z';
* `vc_le_sds_of` (`Pnp/Karp/SplitDSProg.lean`): the reduction program;
* VERTEX COVER is NP-complete (M34) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.SplitDS

open Pnp.CookLevin Pnp.Karp.DomSet Pnp.Karp.VertexCover

/-- **VERTEX COVER ≤ₚ split DOMINATING SET**. -/
theorem vc_le_sds :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang SDSLang :=
  vc_le_sds_of vc_iff_sds

/-- **DOMINATING SET in split graphs is NP-complete** (official definitions). -/
theorem sds_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) SDSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ vertexCover_np_complete sds_in_np vc_le_sds

end Pnp.Karp.SplitDS
