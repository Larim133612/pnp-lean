import Pnp.Karp.ThreeSATProg
import Pnp.Karp.Mono3
import Pnp.Karp.Mono3NP

/-!
# MONOTONE 3SAT is NP-complete (official definitions)

`Mono3Lang` (`Pnp/Karp/Mono3.lean`, Garey–Johnson LO2 remark, Gold 1974) is NP-complete:

* `mono3_in_np` (`Pnp/Karp/Mono3NP.lean`): membership in NP (the 3-SAT verifier with the
  monotonicity check of `Pnp/Karp/MonoSatVer.lean` added);
* `m3_sat3_iff` (`Pnp/Karp/Mono3.lean`): correctness of the reduction `MonoSat.MSI` from 3SAT;
* `sat3_le_mono3` (`Pnp/Karp/Mono3.lean`): the reduction program `MonoSat.mop_cmd`;
* 3SAT is NP-complete (`ThreeSAT.threeSat_np_complete`) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.Mono3

open Pnp.CookLevin

/-- **MONOTONE 3SAT is NP-complete** (official definitions). -/
theorem mono3_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) Mono3Lang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ ThreeSAT.threeSat_np_complete mono3_in_np sat3_le_mono3

end Pnp.Karp.Mono3
