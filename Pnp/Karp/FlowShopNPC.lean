import Pnp.Karp.FlowShopRed
import Pnp.Karp.FlowShopProg
import Pnp.Karp.FlowShopNP
import Pnp.Karp.ThreeDMNPC

/-!
# Three-machine FLOW-SHOP SCHEDULING is strongly NP-complete (unary, official)

`FSLang` (`Pnp/Karp/FlowShop.lean`, every number in unary) is NP-complete, i.e. the problem is
NP-complete *in the strong sense* (Garey–Johnson SS15, `m = 3`; Garey–Johnson–Sethi 1976).

* `fs_in_np` (`Pnp/Karp/FlowShopNP.lean`): membership in NP (certificate: the start times);
* `sat_iff_fs` (`Pnp/Karp/FlowShopRed.lean`): via the unary BIN PACKING instance `BPUI w` (M65):
  separator jobs `C_k` cut machine `2` into `m` windows of length `B`;
* `sat_le_fs_of` (`Pnp/Karp/FlowShopProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.FlowShop

open Pnp.CookLevin

/-- **SAT ≤ₚ unary three-machine FLOW-SHOP SCHEDULING**. -/
theorem sat_le_fs :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang FSLang :=
  sat_le_fs_of sat_iff_fs

/-- **Three-machine FLOW-SHOP SCHEDULING is strongly NP-complete** (official definitions). -/
theorem fs_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) FSLang :=
  Pnp.Karp.np_complete_of_sat_reduces fs_in_np sat_le_fs

end Pnp.Karp.FlowShop
