import Pnp.Karp.SplitCDS
import Pnp.Karp.ConnDSProg

/-!
# split CONNECTED DOMINATING SET: the reduction program

The program of M135 (`Pnp/Karp/ConnDSProg.lean`) computes `cdp_CDI`; only the target language
changes.
-/

namespace Pnp.Karp.SplitCDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.DomSet Pnp.Karp.ConnDS

/-- **DOMINATING SET ≤ₚ split CONNECTED DOMINATING SET**, given the correctness of
`cdp_CDI`. -/
theorem ds_le_scds_of (h : ∀ x, DSLang x ↔ SCDSLang (cdp_CDI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang SCDSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    cdp_redCmd 0 17 (fun x => cdp_CDI (FunBridge.dec2 x))
    (fun x => cdp_exec_redCmd x)
    cdp_CDI (fun t => (congrArg cdp_CDI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨cdp_CDI, hc, h⟩

end Pnp.Karp.SplitCDS
