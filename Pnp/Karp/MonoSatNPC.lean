import Pnp.Karp.Basic
import Pnp.Karp.MonoSatRed
import Pnp.Karp.MonoSatProg
import Pnp.Karp.MonoSatNP

/-!
# MONOTONE SATISFIABILITY is NP-complete (official definitions)

`MonoLang` (`Pnp/Karp/MonoSat.lean`) is NP-complete:

* `mono_in_np` (`Pnp/Karp/MonoSatNP.lean`): membership in NP;
* `sat_iff_mono` (`Pnp/Karp/MonoSatRed.lean`): correctness of the reduction from SAT;
* `sat_le_mono_of` (`Pnp/Karp/MonoSatProg.lean`): the reduction program;
* SAT is NP-complete (Cook–Levin) via `Pnp.Karp.np_complete_of_sat_reduces`.
-/

namespace Pnp.Karp.MonoSat

open Pnp.CookLevin

/-- **SAT ≤ₚ MONOTONE SATISFIABILITY**. -/
theorem sat_le_mono :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang MonoLang :=
  sat_le_mono_of sat_iff_mono

/-- **MONOTONE SATISFIABILITY is NP-complete** (official definitions). -/
theorem mono_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MonoLang :=
  Pnp.Karp.np_complete_of_sat_reduces mono_in_np sat_le_mono

end Pnp.Karp.MonoSat
