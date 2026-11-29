import Pnp.Karp.CliqueNPC
import Pnp.Karp.PCSRed
import Pnp.Karp.PCSProg
import Pnp.Karp.PCSNP

/-!
# PRECEDENCE CONSTRAINED SCHEDULING is NP-complete (official definitions)

`PCSLang` (`Pnp/Karp/PCS.lean`, Garey–Johnson SS9) is NP-complete:

* `pcs_in_np` (`Pnp/Karp/PCSNP.lean`): membership in NP;
* `clique_iff_pcs` (`Pnp/Karp/PCSRed.lean`): vertex and pair tasks, three dummy layers, `D = 3`;
* `clique_le_pcs_of` (`Pnp/Karp/PCSProg.lean`): the reduction program;
* CLIQUE is NP-complete (M35) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.PCS

open Pnp.CookLevin Pnp.Karp.Clique

/-- **CLIQUE ≤ₚ PRECEDENCE CONSTRAINED SCHEDULING**. -/
theorem clique_le_pcs :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) CliqueLang PCSLang :=
  clique_le_pcs_of clique_iff_pcs

/-- **PRECEDENCE CONSTRAINED SCHEDULING is NP-complete** (official definitions). -/
theorem pcs_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) PCSLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ clique_np_complete pcs_in_np clique_le_pcs

end Pnp.Karp.PCS
