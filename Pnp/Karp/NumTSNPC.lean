import Pnp.Karp.NumTSRed
import Pnp.Karp.NumTSProg
import Pnp.Karp.NumTSNP
import Pnp.Karp.NumDMNPC

/-!
# NUMERICAL MATCHING WITH TARGET SUMS is strongly NP-complete (unary, official definitions)

`NMTLang` (`Pnp/Karp/NumTS.lean`: Garey–Johnson SP17 with every number in unary; rows by index
mod `3` are targets, `X`, `Y`) is NP-complete, hence NP-complete in the strong sense.

* `nmt_in_np` (`Pnp/Karp/NumTSNP.lean`): membership in NP;
* `ndm_nmt` (`Pnp/Karp/NumTSRed.lean`): `NDMLang (NDI w) ↔ NMTLang (NMTI w)` (generic
  transformer `nmtT`: `w ↦ B + N - w`, `x ↦ N + x`, `y ↦ y`);
* `sat_iff_ndm` (M67) and `ndm_le_nmt_of` (`Pnp/Karp/NumTSProg.lean`): the reduction program
  `nmtT ∘ ndp_F ∘ DMI`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.NumTS

open Pnp.CookLevin Pnp.Karp.NumDM

/-- **SAT ≤ₚ unary NUMERICAL MATCHING WITH TARGET SUMS**. -/
theorem sat_le_nmt :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang NMTLang :=
  ndm_le_nmt_of ndm_nmt sat_iff_ndm

/-- **NUMERICAL MATCHING WITH TARGET SUMS is strongly NP-complete**: the unary version is
NP-complete for the official definitions. -/
theorem nmt_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) NMTLang :=
  Pnp.Karp.np_complete_of_sat_reduces nmt_in_np sat_le_nmt

end Pnp.Karp.NumTS
