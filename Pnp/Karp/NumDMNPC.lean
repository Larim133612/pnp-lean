import Pnp.Karp.NumDMRed
import Pnp.Karp.NumDMProg
import Pnp.Karp.NumDMNP
import Pnp.Karp.ThreeDMNPC

/-!
# NUMERICAL 3-DIMENSIONAL MATCHING is strongly NP-complete (unary encoding, official definitions)

`NDMLang` (`Pnp/Karp/NumDM.lean`: NUMERICAL 3DM with every number written in unary, the three
sets given by the row index mod `3`) is NP-complete.  Since a unary instance has size at least
the sum of its numbers, this is NP-completeness *in the strong sense* (Garey–Johnson SP16).

* `ndm_in_np` (`Pnp/Karp/NumDMNP.lean`): membership in NP;
* `sat_iff_ndm` (`Pnp/Karp/NumDMRed.lean`): a formula is satisfiable iff `NDI w` is a
  yes-instance (the items of M64 reordered so that the position mod `3` is the class);
* `sat_le_ndm_of` (`Pnp/Karp/NumDMProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.NumDM

open Pnp.CookLevin

/-- **SAT ≤ₚ unary NUMERICAL 3DM** (official polynomial-time many-one reducibility). -/
theorem sat_le_ndm :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang NDMLang :=
  sat_le_ndm_of sat_iff_ndm

/-- **NUMERICAL 3-DIMENSIONAL MATCHING is strongly NP-complete**: the unary version is
NP-complete for the official definitions (`Millennium.NondeterministicPolynomialTimeComplete`). -/
theorem ndm_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) NDMLang :=
  Pnp.Karp.np_complete_of_sat_reduces ndm_in_np sat_le_ndm

end Pnp.Karp.NumDM
