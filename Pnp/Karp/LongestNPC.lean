import Pnp.Karp.HamNPC
import Pnp.Karp.LongestRed
import Pnp.Karp.LongestProg
import Pnp.Karp.LongestNP

/-!
# LONGEST CIRCUIT and LONGEST PATH are NP-complete (official definitions)

`LCLang` and `LPLang` (`Pnp/Karp/Longest.lean`, Garey–Johnson ND28 / ND29, unit lengths) are
NP-complete:

* `lc_in_np`, `lp_in_np` (`Pnp/Karp/LongestNP.lean`): membership in NP;
* `uham_iff_lc`, `uham_iff_lp` (`Pnp/Karp/LongestRed.lean`): correctness of the reductions from
  HAMILTONIAN CYCLE (`lcT`: `K = n`; `LPI = lpT ∘ hpI`: a Hamiltonian path between the pendants);
* `uham_le_lc_of`, `uham_le_lp_of` (`Pnp/Karp/LongestProg.lean`): the reduction programs;
* HAMILTONIAN CYCLE is NP-complete (`uham_np_complete`, M40) and
  `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.Longest

open Pnp.CookLevin Pnp.Karp.Ham

/-- **HAMILTONIAN CYCLE ≤ₚ LONGEST CIRCUIT**. -/
theorem uham_le_lc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang LCLang :=
  uham_le_lc_of uham_iff_lc

/-- **LONGEST CIRCUIT is NP-complete** (official definitions). -/
theorem lc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) LCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete lc_in_np uham_le_lc

/-- **HAMILTONIAN CYCLE ≤ₚ LONGEST PATH**. -/
theorem uham_le_lp :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang LPLang :=
  uham_le_lp_of uham_iff_lp

/-- **LONGEST PATH is NP-complete** (official definitions). -/
theorem lp_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) LPLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ uham_np_complete lp_in_np uham_le_lp

end Pnp.Karp.Longest
