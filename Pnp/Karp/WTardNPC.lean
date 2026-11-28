import Pnp.Karp.WTardRed
import Pnp.Karp.WTardProg
import Pnp.Karp.WTardNP
import Pnp.Karp.ThreeDMNPC

/-!
# SEQUENCING TO MINIMIZE WEIGHTED TARDINESS is strongly NP-complete (unary, official)

`WTLang` (`Pnp/Karp/WTard.lean`, every number in unary) is NP-complete, i.e. the problem is
NP-complete *in the strong sense* (Garey–Johnson SS5).

* `wt_in_np` (`Pnp/Karp/WTardNP.lean`): membership in NP (certificate: the start times);
* `sat_iff_wt` (`Pnp/Karp/WTardRed.lean`): a formula is satisfiable iff `WTI w` is a
  yes-instance (heavy separator tasks and the slot identity `Σ ℓ (2 s + ℓ) ≥ (Σ ℓ)²` force the
  items into `m` windows of length `B`, i.e. the unary BIN PACKING instance `BPUI w` of M65);
* `sat_le_wt_of` (`Pnp/Karp/WTardProg.lean`): the reduction program;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.WTard

open Pnp.CookLevin

/-- **SAT ≤ₚ unary SEQUENCING TO MINIMIZE WEIGHTED TARDINESS**. -/
theorem sat_le_wt :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang WTLang :=
  sat_le_wt_of sat_iff_wt

/-- **SEQUENCING TO MINIMIZE WEIGHTED TARDINESS is strongly NP-complete** (official
definitions). -/
theorem wt_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) WTLang :=
  Pnp.Karp.np_complete_of_sat_reduces wt_in_np sat_le_wt

end Pnp.Karp.WTard
