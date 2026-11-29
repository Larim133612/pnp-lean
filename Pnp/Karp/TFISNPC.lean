import Pnp.Karp.IndSetNPC
import Pnp.Karp.TFISRed
import Pnp.Karp.TFISProg
import Pnp.Karp.TFISNP

/-!
# INDEPENDENT SET in triangle-free graphs is NP-complete (official definitions)

`TFISLang` (`Pnp/Karp/TFIS.lean`, Poljak 1974) is NP-complete:

* `tfis_in_np` (`Pnp/Karp/TFISNP.lean`): membership in NP;
* `is_iff_tfis` (`Pnp/Karp/TFISRed.lean`): every edge subdivided twice, bound `k + n²`;
* `is_le_tfis_of` (`Pnp/Karp/TFISProg.lean`): the reduction program;
* INDEPENDENT SET is NP-complete (M34) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.TFIS

open Pnp.CookLevin Pnp.Karp.IndSet

/-- **INDEPENDENT SET ≤ₚ triangle-free INDEPENDENT SET**. -/
theorem is_le_tfis :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) ISLang TFISLang :=
  is_le_tfis_of is_iff_tfis

/-- **INDEPENDENT SET in triangle-free graphs is NP-complete** (official definitions). -/
theorem tfis_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) TFISLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ indSet_np_complete tfis_in_np is_le_tfis

end Pnp.Karp.TFIS
