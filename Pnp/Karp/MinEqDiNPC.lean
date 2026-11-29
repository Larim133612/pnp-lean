import Pnp.Karp.DHPathNPC
import Pnp.Karp.MinEqDiRed
import Pnp.Karp.MinEqDiProg
import Pnp.Karp.MinEqDiNP

/-!
# MINIMUM EQUIVALENT DIGRAPH is NP-complete (official definitions)

`MEDLang` (`Pnp/Karp/MinEqDi.lean`, Garey–Johnson GT33) is NP-complete:

* `med_in_np` (`Pnp/Karp/MinEqDiNP.lean`): membership in NP (the certificate lists the arcs of
  `B` and, for every arc of the digraph, a path along `B`);
* `dhp_iff_med` (`Pnp/Karp/MinEqDiRed.lean`): correctness of the reduction from DIRECTED
  HAMILTONIAN PATH (a new vertex joined both ways to every vertex, `K = n + 1`);
* `dhp_le_med_of` (`Pnp/Karp/MinEqDiProg.lean`): the reduction program;
* DIRECTED HAMILTONIAN PATH is NP-complete (M50) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.MinEqDi

open Pnp.CookLevin Pnp.Karp.Ham

/-- **DIRECTED HAMILTONIAN PATH ≤ₚ MINIMUM EQUIVALENT DIGRAPH**. -/
theorem dhp_le_med :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DHPathLang MEDLang :=
  dhp_le_med_of dhp_iff_med

/-- **MINIMUM EQUIVALENT DIGRAPH is NP-complete** (official definitions). -/
theorem med_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MEDLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ dhpath_np_complete med_in_np dhp_le_med

end Pnp.Karp.MinEqDi
