import Pnp.Karp.IndDomRed
import Pnp.Karp.IndDomNP
import Pnp.Karp.DomSetProg
import Pnp.Karp.Basic

/-!
# INDEPENDENT DOMINATING SET is NP-complete (official definitions)

`IDSLang` (`Pnp/Karp/IndDom.lean`, Garey–Johnson GT2 comment) is NP-complete:

* `ids_in_np` (`Pnp/Karp/IndDomNP.lean`): membership in NP;
* `sat_iff_ids` (`Pnp/Karp/IndDomRed.lean`): the DOMINATING SET instance `DSI w` works;
* the reduction program `DSI` of DOMINATING SET (`dsp_computable`, `Pnp/Karp/DomSetProg.lean`);
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.IndDom

open Pnp.CookLevin Pnp.Karp.DomSet

/-- **SAT ≤ₚ INDEPENDENT DOMINATING SET**. -/
theorem sat_le_ids :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang IDSLang := by
  obtain ⟨hc⟩ := dsp_computable
  exact ⟨DSI, hc, sat_iff_ids⟩

/-- **INDEPENDENT DOMINATING SET is NP-complete** (official definitions). -/
theorem ids_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) IDSLang :=
  Pnp.Karp.np_complete_of_sat_reduces ids_in_np sat_le_ids

end Pnp.Karp.IndDom
