import Pnp.Karp.HPathNPC
import Pnp.Karp.DegTreeRed
import Pnp.Karp.DegTreeProg
import Pnp.Karp.DegTreeNP

/-!
# DEGREE-CONSTRAINED SPANNING TREE is NP-complete (official definitions)

`DCLang` (`Pnp/Karp/DegTree.lean`, Garey–Johnson ND1) is NP-complete:

* `dc_in_np` (`Pnp/Karp/DegTreeNP.lean`): membership in NP (certificate: the ordering and the
  parents);
* `uhpath_iff_dc` (`Pnp/Karp/DegTreeRed.lean`): `K = 2` (a spanning tree of maximum degree `2`
  is a Hamiltonian path);
* `uhpath_le_dc_of` (`Pnp/Karp/DegTreeProg.lean`): the reduction program `dcT`;
* HAMILTONIAN PATH is NP-complete (`uhpath_np_complete`, M45) and
  `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.DegTree

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN PATH ≤ₚ DEGREE-CONSTRAINED SPANNING TREE**. -/
theorem uhpath_le_dc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHPathLang DCLang :=
  uhpath_le_dc_of uhpath_iff_dc

/-- **DEGREE-CONSTRAINED SPANNING TREE is NP-complete** (official definitions). -/
theorem dc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) DCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uhpath_np_complete dc_in_np uhpath_le_dc

end Pnp.Karp.DegTree
