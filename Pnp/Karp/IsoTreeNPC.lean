import Pnp.Karp.HPathNPC
import Pnp.Karp.IsoTreeRed
import Pnp.Karp.IsoTreeProg
import Pnp.Karp.IsoTreeNP

/-!
# ISOMORPHIC SPANNING TREE is NP-complete (official definitions)

`ISTLang` (`Pnp/Karp/IsoTree.lean`, Garey–Johnson ND8) is NP-complete:

* `ist_in_np` (`Pnp/Karp/IsoTreeNP.lean`): membership in NP;
* `uhp_iff_ist` (`Pnp/Karp/IsoTreeRed.lean`): correctness of the reduction `istT` from
  HAMILTONIAN PATH (`T` = the path on `n` vertices);
* `uhp_le_ist_of` (`Pnp/Karp/IsoTreeProg.lean`): the reduction program;
* HAMILTONIAN PATH is NP-complete (`uhpath_np_complete`, M45) and
  `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.IsoTree

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN PATH ≤ₚ ISOMORPHIC SPANNING TREE**. -/
theorem uhp_le_ist :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHPathLang ISTLang :=
  uhp_le_ist_of uhp_iff_ist

/-- **ISOMORPHIC SPANNING TREE is NP-complete** (official definitions). -/
theorem ist_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) ISTLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uhpath_np_complete ist_in_np uhp_le_ist

end Pnp.Karp.IsoTree
