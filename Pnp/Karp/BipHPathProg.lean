import Pnp.Karp.BipHPath
import Pnp.Karp.HPathProg

/-!
# bipartite HAMILTONIAN PATH: the reduction program

The program of M45 (`Pnp/Karp/HPathProg.lean`) computes `hpI`; only the languages change.
-/

namespace Pnp.Karp.BipHPath

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham
  Pnp.Karp.BipHam

/-- **bipartite HAMILTONIAN CYCLE ≤ₚ bipartite HAMILTONIAN PATH**, given the correctness of
`hpI` for these languages. -/
theorem bham_le_bhpath_of (h : ∀ w, BHamLang w ↔ BHPathLang (hpI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) BHamLang BHPathLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    hq_redCmd 0 16 (fun x => hpI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := hq_exec_redCmd x
      exact ⟨σ', h1.mono (hq_Tred_le _), by rw [h2, hq_outP_eq]⟩)
    hpI (fun t => (congrArg hpI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨hpI, hc, h⟩

end Pnp.Karp.BipHPath
