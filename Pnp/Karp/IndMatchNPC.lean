import Pnp.Karp.IndSetNPC
import Pnp.Karp.IndMatchRed
import Pnp.Karp.IndMatchProg
import Pnp.Karp.IndMatchNP

/-!
# INDUCED MATCHING is NP-complete (official definitions)

`IMLang` (`Pnp/Karp/IndMatch.lean`, Stockmeyer–Vazirani 1982) is NP-complete:

* `im_in_np` (`Pnp/Karp/IndMatchNP.lean`): membership in NP;
* `is_iff_im` (`Pnp/Karp/IndMatchRed.lean`): a pendant vertex at every vertex;
* `is_le_im_of` (`Pnp/Karp/IndMatchProg.lean`): the reduction program;
* INDEPENDENT SET is NP-complete (M34) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.IndMatch

open Pnp.CookLevin Pnp.Karp.IndSet

/-- **INDEPENDENT SET ≤ₚ INDUCED MATCHING**. -/
theorem is_le_im :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) ISLang IMLang :=
  is_le_im_of is_iff_im

/-- **INDUCED MATCHING is NP-complete** (official definitions). -/
theorem im_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) IMLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ indSet_np_complete im_in_np is_le_im

end Pnp.Karp.IndMatch
