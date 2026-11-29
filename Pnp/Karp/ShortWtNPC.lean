import Pnp.Karp.PartitionNPC
import Pnp.Karp.ShortWtRed
import Pnp.Karp.ShortWtProg
import Pnp.Karp.ShortWtNP

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH is NP-complete (official definitions, numbers in binary)

`SWLang` (`Pnp/Karp/ShortWt.lean`, Garey–Johnson ND30) is NP-complete:

* `sw_in_np` (`Pnp/Karp/ShortWtNP.lean`): membership in NP;
* `part_iff_sw` (`Pnp/Karp/ShortWtRed.lean`): correctness of the reduction from PARTITION
  (a chain of triangles, `K = W = ⌊S/2⌋`);
* `part_le_sw_of` (`Pnp/Karp/ShortWtProg.lean`): the reduction program;
* PARTITION is NP-complete (`part_np_complete`, M42) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.ShortWt

open Pnp.CookLevin Pnp.Karp.Partition

/-- **PARTITION ≤ₚ SHORTEST WEIGHT-CONSTRAINED PATH**. -/
theorem part_le_sw :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PartLang SWLang :=
  part_le_sw_of part_iff_sw

/-- **SHORTEST WEIGHT-CONSTRAINED PATH is NP-complete** (official definitions). -/
theorem sw_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) SWLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ part_np_complete sw_in_np part_le_sw

end Pnp.Karp.ShortWt
