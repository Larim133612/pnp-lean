import Pnp.Karp.BipCDS
import Pnp.Karp.BipDSProg

/-!
# bipartite CONNECTED DOMINATING SET: the reduction program

The program of M130 (`Pnp/Karp/BipDSProg.lean`) computes `BDI`; only the target language
changes.
-/

namespace Pnp.Karp.BipCDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.DomSet Pnp.Karp.BipDS

/-- **DOMINATING SET ≤ₚ bipartite CONNECTED DOMINATING SET**, given the correctness of
`BDI`. -/
theorem ds_le_bcds_of (h : ∀ x, DSLang x ↔ BCDSLang (BDI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang BCDSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    bdp_redCmd 0 17 (fun x => BDI (FunBridge.dec2 x))
    (fun x => bdp_exec_redCmd x)
    BDI (fun t => (congrArg BDI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨BDI, hc, h⟩

end Pnp.Karp.BipCDS
