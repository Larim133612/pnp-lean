import Pnp.Karp.DHamNPC
import Pnp.Karp.BipHamRed
import Pnp.Karp.BipHamProg
import Pnp.Karp.BipHamNP

/-!
# HAMILTONIAN CYCLE in bipartite graphs is NP-complete (official definitions)

`BHamLang` (`Pnp/Karp/BipHam.lean`, Garey–Johnson GT37 comment) is NP-complete:

* `bham_in_np` (`Pnp/Karp/BipHamNP.lean`): membership in NP;
* `dham_iff_bham` (`Pnp/Karp/BipHamRed.lean`): the 4-vertex split of a digraph;
* `dham_le_bham_of` (`Pnp/Karp/BipHamProg.lean`): the reduction program;
* DIRECTED HAMILTONIAN CYCLE is NP-complete (M43) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.BipHam

open Pnp.CookLevin Pnp.Karp.Ham

/-- **DIRECTED HAMILTONIAN CYCLE ≤ₚ bipartite HAMILTONIAN CYCLE**. -/
theorem dham_le_bham :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DHamLang BHamLang :=
  dham_le_bham_of dham_iff_bham

/-- **HAMILTONIAN CYCLE in bipartite graphs is NP-complete** (official definitions). -/
theorem bham_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BHamLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ dham_np_complete bham_in_np dham_le_bham

end Pnp.Karp.BipHam
