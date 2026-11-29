import Pnp.Karp.BipHamNPC
import Pnp.Karp.BipHPathRed
import Pnp.Karp.BipHPathProg
import Pnp.Karp.BipHPathNP

/-!
# HAMILTONIAN PATH in bipartite graphs is NP-complete (official definitions)

* `bhpath_in_np` (`Pnp/Karp/BipHPathNP.lean`): membership in NP;
* `bham_iff_bhpath` (`Pnp/Karp/BipHPathRed.lean`): the instance `hpI` of M45;
* `bham_le_bhpath_of` (`Pnp/Karp/BipHPathProg.lean`): the program of M45;
* bipartite HAMILTONIAN CYCLE is NP-complete (M126) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BipHPath

open Pnp.CookLevin Pnp.Karp.BipHam

/-- **bipartite HAMILTONIAN CYCLE ≤ₚ bipartite HAMILTONIAN PATH**. -/
theorem bham_le_bhpath :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) BHamLang BHPathLang :=
  bham_le_bhpath_of bham_iff_bhpath

/-- **HAMILTONIAN PATH in bipartite graphs is NP-complete** (official definitions). -/
theorem bhpath_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BHPathLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ bham_np_complete bhpath_in_np bham_le_bhpath

end Pnp.Karp.BipHPath
