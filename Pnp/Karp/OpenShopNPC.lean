import Pnp.Karp.OpenShopRed
import Pnp.Karp.OpenShopProg
import Pnp.Karp.OpenShopNP
import Pnp.Karp.PartitionNPC

/-!
# OPEN-SHOP SCHEDULING is NP-complete (official definitions)

`OSLang` (`Pnp/Karp/OpenShop.lean`, Garey–Johnson SS14) is NP-complete, already for `m = 3`.

* `os_in_np` (`Pnp/Karp/OpenShopNP.lean`): membership in NP (certificate: the start times);
* `part_iff_os` (`Pnp/Karp/OpenShopRed.lean`): Gonzalez–Sahni from PARTITION (M42);
* `part_le_os_of` (`Pnp/Karp/OpenShopProg.lean`): the reduction program `OSI`;
* `Pnp.TM2Comp.npComplete_transfer` with `part_np_complete`.
-/

namespace Pnp.Karp.OpenShop

open Pnp.CookLevin Pnp.Karp.Partition

/-- **PARTITION ≤ₚ OPEN-SHOP SCHEDULING**. -/
theorem part_le_os :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PartLang OSLang :=
  part_le_os_of part_iff_os

/-- **OPEN-SHOP SCHEDULING is NP-complete** (official definitions). -/
theorem os_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) OSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ part_np_complete os_in_np part_le_os

end Pnp.Karp.OpenShop
