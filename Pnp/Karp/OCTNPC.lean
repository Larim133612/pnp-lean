import Pnp.Karp.VertexCoverNPC
import Pnp.Karp.UFVSProg
import Pnp.Karp.OCTRed
import Pnp.Karp.OCTNP

/-!
# MINIMUM VERTEX DELETION TO BIPARTITE is NP-complete (official definitions)

`OCTLang` (`Pnp/Karp/OCT.lean`, Garey–Johnson GT21 with Π = bipartite) is NP-complete:

* `oct_in_np` (`Pnp/Karp/OCTNP.lean`): membership in NP (certificate: `F` and the coloring);
* `vc_iff_oct` (`Pnp/Karp/OCTRed.lean`): the UFVS instance `UFI x` works unchanged, and
  `oct_ufp` transfers it to the printed word `ufp_T x`;
* the reduction program `ufp_redCmd` of UFVS (`Pnp/Karp/UFVSProg.lean`);
* VERTEX COVER is NP-complete (M35) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.OCT

open Pnp.CookLevin Pnp.Karp.VertexCover Pnp.Karp.UFVS

/-- **VERTEX COVER ≤ₚ MINIMUM VERTEX DELETION TO BIPARTITE**. -/
theorem vc_le_oct :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang OCTLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    ufp_redCmd 0 17 (fun x => ufp_T (FunBridge.dec2 x))
    (fun x => ufp_exec_redCmd x)
    ufp_T (fun t => (congrArg ufp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨ufp_T, hc, fun x => (vc_iff_oct x).trans (oct_ufp x).symm⟩

/-- **MINIMUM VERTEX DELETION TO BIPARTITE is NP-complete** (official definitions). -/
theorem oct_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) OCTLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ vertexCover_np_complete oct_in_np vc_le_oct

end Pnp.Karp.OCT
