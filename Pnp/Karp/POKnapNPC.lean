import Pnp.Karp.CliqueNPC
import Pnp.Karp.POKnapRed
import Pnp.Karp.POKnapProg
import Pnp.Karp.POKnapNP

/-!
# PARTIALLY ORDERED KNAPSACK (unary) is NP-complete (official definitions)

`POKLang` (`Pnp/Karp/POKnap.lean`, Garey–Johnson MP12, numbers in unary, so strongly
NP-complete) is NP-complete:

* `pok_in_np` (`Pnp/Karp/POKnapNP.lean`): membership in NP;
* `clique_iff_pok` (`Pnp/Karp/POKnapRed.lean`): vertex items and pair items;
* `clique_le_pok_of` (`Pnp/Karp/POKnapProg.lean`): the reduction program;
* CLIQUE is NP-complete (M35) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.POKnap

open Pnp.CookLevin Pnp.Karp.Clique

/-- **CLIQUE ≤ₚ PARTIALLY ORDERED KNAPSACK**. -/
theorem clique_le_pok :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) CliqueLang POKLang :=
  clique_le_pok_of clique_iff_pok

/-- **PARTIALLY ORDERED KNAPSACK (unary) is NP-complete** (official definitions). -/
theorem pok_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) POKLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ clique_np_complete pok_in_np clique_le_pok

end Pnp.Karp.POKnap
