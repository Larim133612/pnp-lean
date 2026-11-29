import Pnp.Karp.SetPackingNPC
import Pnp.Karp.SetPack3Red
import Pnp.Karp.SetPack3Prog
import Pnp.Karp.SetPack3NP

/-!
# SET PACKING with sets of size at most 3 is NP-complete (official definitions)

* `s3p_in_np` (`Pnp/Karp/SetPack3NP.lean`): membership in NP;
* `sat_iff_s3p` (`Pnp/Karp/SetPack3Red.lean`): the instance `SPI = SCI`;
* `sat_le_s3p_of` (`Pnp/Karp/SetPack3Prog.lean`): the program of M47;
* SAT is NP-complete (Cook–Levin).
-/

namespace Pnp.Karp.SetPack3

open Pnp.CookLevin Pnp.Karp.SetPacking

/-- **SAT ≤ₚ SET PACKING with sets of size ≤ 3**. -/
theorem sat_le_s3p :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang S3PLang :=
  sat_le_s3p_of sat_iff_s3p

/-- **SET PACKING with sets of size ≤ 3 is NP-complete** (official definitions). -/
theorem s3p_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) S3PLang :=
  Pnp.Karp.np_complete_of_sat_reduces s3p_in_np sat_le_s3p

end Pnp.Karp.SetPack3
