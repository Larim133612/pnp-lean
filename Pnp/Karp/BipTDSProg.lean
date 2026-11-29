import Pnp.Karp.BipTDS
import Pnp.Karp.TotDSProg

/-!
# bipartite TOTAL DOMINATING SET: the reduction program

The program of M132 (`Pnp/Karp/TotDSProg.lean`) computes `TDI`; only the target language
changes.
-/

namespace Pnp.Karp.BipTDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.DomSet Pnp.Karp.TotDS

/-- **DOMINATING SET ≤ₚ bipartite TOTAL DOMINATING SET**, given the correctness of `TDI`. -/
theorem ds_le_btds_of (h : ∀ x, DSLang x ↔ BTDSLang (TDI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang BTDSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    tdp_redCmd 0 17 (fun x => TDI (FunBridge.dec2 x))
    (fun x => tdp_exec_redCmd x)
    TDI (fun t => (congrArg TDI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨TDI, hc, h⟩

end Pnp.Karp.BipTDS
