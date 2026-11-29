import Pnp.Karp.OneInThreeNPC
import Pnp.Karp.MonoOITRed
import Pnp.Karp.MonoOITProg
import Pnp.Karp.MonoOITNP

/-!
# MONOTONE ONE-IN-THREE 3SAT is NP-complete (official definitions)

`MOILang` (`Pnp/Karp/MonoOIT.lean`, Garey–Johnson LO4 comment) is NP-complete:

* `moi_in_np` (`Pnp/Karp/MonoOITNP.lean`): membership in NP;
* `oi_iff_moi` (`Pnp/Karp/MonoOITRed.lean`): negated literals replaced by fresh variables;
* `oi_le_moi_of` (`Pnp/Karp/MonoOITProg.lean`): the reduction program `x ↦ MOI x`;
* ONE-IN-THREE 3SAT is NP-complete (M91) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.MonoOIT

open Pnp.CookLevin Pnp.Karp.OneInThree

/-- **ONE-IN-THREE 3SAT ≤ₚ MONOTONE ONE-IN-THREE 3SAT**. -/
theorem oi_le_moi :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) OILang MOILang :=
  oi_le_moi_of oi_iff_moi

/-- **MONOTONE ONE-IN-THREE 3SAT is NP-complete** (official definitions). -/
theorem moi_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MOILang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ oi_np_complete moi_in_np oi_le_moi

end Pnp.Karp.MonoOIT
