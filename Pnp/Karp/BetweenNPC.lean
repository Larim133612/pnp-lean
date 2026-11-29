import Pnp.Karp.BetweenRed
import Pnp.Karp.BetweenProg
import Pnp.Karp.BetweenNP

/-!
# BETWEENNESS is NP-complete (official definitions)

`BTLang` (`Pnp/Karp/Between.lean`, Garey–Johnson MS1) is NP-complete:

* `bt_in_np` (`Pnp/Karp/BetweenNP.lean`): membership in NP (certificate: the positions `f`);
* `sat_iff_bt` (`Pnp/Karp/BetweenRed.lean`): via NAE-3SAT (M60), a pole `p`, literal pairs
  `(x_j, p, ¬x_j)` and the clause gadgets `(a, d, b), (d, p, c)`;
* `sat_le_bt_of` (`Pnp/Karp/BetweenProg.lean`): the reduction program `btT ∘ naeI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.Between

open Pnp.CookLevin

/-- **SAT ≤ₚ BETWEENNESS**. -/
theorem sat_le_bt :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang BTLang :=
  sat_le_bt_of sat_iff_bt

/-- **BETWEENNESS is NP-complete** (official definitions). -/
theorem bt_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BTLang :=
  Pnp.Karp.np_complete_of_sat_reduces bt_in_np sat_le_bt

end Pnp.Karp.Between
