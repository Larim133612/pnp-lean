import Pnp.Karp.ThreeSATProg
import Pnp.Karp.Sat3OccRed
import Pnp.Karp.Sat3OccProg
import Pnp.Karp.Sat3OccNP

/-!
# 3-SAT with at most three occurrences per variable is NP-complete (official definitions)

`S3OLang` (`Pnp/Karp/Sat3Occ.lean`, Garey–Johnson LO2 comment) is NP-complete:

* `s3o_in_np` (`Pnp/Karp/Sat3OccNP.lean`): membership in NP;
* `sat3_iff_s3o` (`Pnp/Karp/Sat3OccRed.lean`): copies of every variable per clause, tied by
  implication cycles;
* `sat3_le_s3o_of` (`Pnp/Karp/Sat3OccProg.lean`): the reduction program;
* 3-SAT is NP-complete (M33) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.Sat3Occ

open Pnp.CookLevin Pnp.Karp.ThreeSAT

/-- **3-SAT ≤ₚ 3-SAT with ≤ 3 occurrences**. -/
theorem sat3_le_s3o :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SAT3Lang S3OLang :=
  sat3_le_s3o_of sat3_iff_s3o

/-- **3-SAT with at most three occurrences per variable is NP-complete** (official
definitions). -/
theorem s3o_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) S3OLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ threeSat_np_complete s3o_in_np sat3_le_s3o

end Pnp.Karp.Sat3Occ
