import Pnp.Karp.SetCoverNPC
import Pnp.Karp.SetCover3Red
import Pnp.Karp.SetCover3Prog
import Pnp.Karp.SetCover3NP

/-!
# SET COVER with sets of size at most 3 is NP-complete (official definitions)

* `s3c_in_np` (`Pnp/Karp/SetCover3NP.lean`): membership in NP;
* `sat_iff_s3c` (`Pnp/Karp/SetCover3Red.lean`): the instance `SCI` of M47;
* `sat_le_s3c_of` (`Pnp/Karp/SetCover3Prog.lean`): the program of M47;
* SAT is NP-complete (Cook–Levin) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.SetCover3

open Pnp.CookLevin Pnp.Karp.SetCover

/-- **SAT ≤ₚ SET COVER with sets of size ≤ 3**. -/
theorem sat_le_s3c :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang S3CLang :=
  sat_le_s3c_of sat_iff_s3c

/-- **SET COVER with sets of size ≤ 3 is NP-complete** (official definitions). -/
theorem s3c_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) S3CLang :=
  Pnp.Karp.np_complete_of_sat_reduces s3c_in_np sat_le_s3c

end Pnp.Karp.SetCover3
