import Pnp.Karp.NonTautRed
import Pnp.Karp.NonTautProg
import Pnp.Karp.NonTautNP

/-!
# DNF NON-TAUTOLOGY is NP-complete (official definitions)

`NTLang` (`Pnp/Karp/NonTaut.lean`) is NP-complete:

* `nt_in_np` (`Pnp/Karp/NonTautNP.lean`): membership in NP;
* `sat_iff_nt` (`Pnp/Karp/NonTautRed.lean`): `SATLang w ↔ NTLang (flipW w)` (De Morgan);
* `sat_le_nt_of` (`Pnp/Karp/NonTautProg.lean`): `flipW` is computable in polynomial time;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).

Consequently DNF TAUTOLOGY is coNP-complete: it is the complement of `NTLang`.
-/

namespace Pnp.Karp.NonTaut

open Pnp.CookLevin

/-- **SAT ≤ₚ DNF NON-TAUTOLOGY**. -/
theorem sat_le_nt :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang NTLang :=
  sat_le_nt_of sat_iff_nt

/-- **DNF NON-TAUTOLOGY is NP-complete** (official definitions). -/
theorem nt_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) NTLang :=
  Pnp.Karp.np_complete_of_sat_reduces nt_in_np sat_le_nt

end Pnp.Karp.NonTaut
