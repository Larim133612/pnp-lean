import Pnp.Karp.SubIsoRed
import Pnp.Karp.SubIsoProg
import Pnp.Karp.SubIsoNP

/-!
# SUBGRAPH ISOMORPHISM is NP-complete (official definitions)

`SILang` (`Pnp/Karp/SubIso.lean`, Garey–Johnson GT48) is NP-complete.

* `si_in_np` (`Pnp/Karp/SubIsoNP.lean`): membership in NP (certificate: the embedding);
* `sat_iff_si` (`Pnp/Karp/SubIsoRed.lean`): via CLIQUE (M35), pattern = complete graph `K_k`;
* `sat_le_si_of` (`Pnp/Karp/SubIsoProg.lean`): the reduction program `siT ∘ G`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.SubIso

open Pnp.CookLevin

/-- **SAT ≤ₚ SUBGRAPH ISOMORPHISM**. -/
theorem sat_le_si :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang SILang :=
  sat_le_si_of sat_iff_si

/-- **SUBGRAPH ISOMORPHISM is NP-complete** (official definitions). -/
theorem si_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) SILang :=
  Pnp.Karp.np_complete_of_sat_reduces si_in_np sat_le_si

end Pnp.Karp.SubIso
