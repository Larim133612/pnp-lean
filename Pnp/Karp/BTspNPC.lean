import Pnp.Karp.TspNPC
import Pnp.Karp.BTspRed
import Pnp.Karp.BTspNP

/-!
# BOTTLENECK TRAVELING SALESMAN is NP-complete (official definitions)

`BTSPLang` (`Pnp/Karp/BTsp.lean`, Garey–Johnson ND22 comment) is NP-complete:

* `btsp_in_np` (`Pnp/Karp/BTspNP.lean`): membership in NP (certificate: the tour);
* `uham_iff_btsp` (`Pnp/Karp/BTspRed.lean`): the TSP instance `tspI w` works unchanged;
* the reduction program `tp_redCmd` of TSP (`Pnp/Karp/TspProg.lean`);
* HAMILTONIAN CYCLE is NP-complete (M40) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BTsp

open Pnp.CookLevin Pnp.Karp.Ham Pnp.Karp.Tsp

/-- **HAMILTONIAN CYCLE ≤ₚ BOTTLENECK TSP**. -/
theorem uham_le_btsp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang BTSPLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    tp_redCmd 0 15 (fun x => tspI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := tp_exec_redCmd x
      exact ⟨σ', h1.mono (tp_Tred_le _), h2⟩)
    tspI (fun t => (congrArg tspI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨tspI, hc, uham_iff_btsp⟩

/-- **BOTTLENECK TRAVELING SALESMAN is NP-complete** (official definitions). -/
theorem btsp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BTSPLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete btsp_in_np uham_le_btsp

end Pnp.Karp.BTsp
