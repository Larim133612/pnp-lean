import Pnp.Karp.PartTriRed
import Pnp.Karp.PartTriProg
import Pnp.Karp.PartTriNP
import Pnp.Karp.ThreeDMNPC

/-!
# PARTITION INTO TRIANGLES is NP-complete (official definitions)

`PTLang` (`Pnp/Karp/PartTri.lean`, Garey–Johnson GT11) is NP-complete.

* `pt_in_np` (`Pnp/Karp/PartTriNP.lean`): membership in NP (certificate: the class map);
* `sat_iff_pt` (`Pnp/Karp/PartTriRed.lean`): via X3C (M46) and the nine-vertex gadget per triple;
* `sat_le_pt_of` (`Pnp/Karp/PartTriProg.lean`): the reduction program `ptT ∘ X3I`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.PartTri

open Pnp.CookLevin

/-- **SAT ≤ₚ PARTITION INTO TRIANGLES**. -/
theorem sat_le_pt :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang PTLang :=
  sat_le_pt_of sat_iff_pt

/-- **PARTITION INTO TRIANGLES is NP-complete** (official definitions). -/
theorem pt_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) PTLang :=
  Pnp.Karp.np_complete_of_sat_reduces pt_in_np sat_le_pt

end Pnp.Karp.PartTri
