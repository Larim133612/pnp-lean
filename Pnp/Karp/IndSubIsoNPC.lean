import Pnp.Karp.IndSubIsoRed
import Pnp.Karp.IndSubIsoNP
import Pnp.Karp.SubIsoProg

/-!
# INDUCED SUBGRAPH ISOMORPHISM is NP-complete (official definitions)

`ISILang` (`Pnp/Karp/IndSubIso.lean`) is NP-complete:

* `isi_in_np` (`Pnp/Karp/IndSubIsoNP.lean`): membership in NP (certificate: the embedding);
* `sat_iff_isi` (`Pnp/Karp/IndSubIsoRed.lean`): the SUBGRAPH ISOMORPHISM instance `SII w`
  (complete pattern) is also an INDUCED SUBGRAPH ISOMORPHISM instance;
* the reduction program `siT ∘ G` of SUBGRAPH ISOMORPHISM (`Pnp/Karp/SubIsoProg.lean`);
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.IndSubIso

open Pnp.CookLevin Pnp.Karp.SubIso Pnp.Karp.Clique

/-- **SAT ≤ₚ INDUCED SUBGRAPH ISOMORPHISM**. -/
theorem sat_le_isi :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang ISILang := by
  obtain ⟨hG⟩ := sip_G_computable
  obtain ⟨hS⟩ := siT_computable
  exact ⟨siT ∘ G, Pnp.TM2Comp.comp hG hS, sat_iff_isi⟩

/-- **INDUCED SUBGRAPH ISOMORPHISM is NP-complete** (official definitions). -/
theorem isi_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) ISILang :=
  Pnp.Karp.np_complete_of_sat_reduces isi_in_np sat_le_isi

end Pnp.Karp.IndSubIso
