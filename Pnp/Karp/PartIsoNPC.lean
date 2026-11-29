import Pnp.Karp.PartTriNPC
import Pnp.Karp.PartIsoRed
import Pnp.Karp.PartIsoProg
import Pnp.Karp.PartIsoNP

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS is NP-complete (official definitions)

`PILang` (`Pnp/Karp/PartIso.lean`, Garey–Johnson GT12) is NP-complete:

* `pi_in_np` (`Pnp/Karp/PartIsoNP.lean`): membership in NP (certificate: the maps `c`, `g`);
* `pt_iff_pi` (`Pnp/Karp/PartIsoRed.lean`): PARTITION INTO TRIANGLES is the case `H = K₃`;
* `pt_le_pi_of` (`Pnp/Karp/PartIsoProg.lean`): the reduction program `w ↦ PII w`;
* PARTITION INTO TRIANGLES is NP-complete (M73) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.PartIso

open Pnp.CookLevin Pnp.Karp.PartTri

/-- **PARTITION INTO TRIANGLES ≤ₚ PARTITION INTO ISOMORPHIC SUBGRAPHS**. -/
theorem pt_le_pi :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PTLang PILang :=
  pt_le_pi_of pt_iff_pi

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS is NP-complete** (official definitions). -/
theorem pi_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) PILang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ pt_np_complete pi_in_np pt_le_pi

end Pnp.Karp.PartIso
