import Pnp.Karp.VertexCoverNPC
import Pnp.Karp.UFVSRed
import Pnp.Karp.UFVSProg
import Pnp.Karp.UFVSNP

/-!
# UNDIRECTED FEEDBACK VERTEX SET is NP-complete (official definitions)

`UFLang` (`Pnp/Karp/UFVS.lean`, Garey–Johnson GT7, undirected case) is NP-complete:

* `uf_in_np` (`Pnp/Karp/UFVSNP.lean`): membership in NP (certificate: `F` and the ranks);
* `vc_iff_uf` (`Pnp/Karp/UFVSRed.lean`): a triangle on every edge;
* `vc_le_uf_of` (`Pnp/Karp/UFVSProg.lean`): the reduction program `x ↦ UFI x`;
* VERTEX COVER is NP-complete (M35) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.UFVS

open Pnp.CookLevin Pnp.Karp.VertexCover

/-- **VERTEX COVER ≤ₚ UNDIRECTED FEEDBACK VERTEX SET**. -/
theorem vc_le_uf :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang UFLang :=
  vc_le_uf_of vc_iff_uf

/-- **UNDIRECTED FEEDBACK VERTEX SET is NP-complete** (official definitions). -/
theorem uf_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) UFLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ vertexCover_np_complete uf_in_np vc_le_uf

end Pnp.Karp.UFVS
