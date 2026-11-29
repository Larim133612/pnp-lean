import Pnp.Karp.TFISNPC
import Pnp.Karp.TFVCRed
import Pnp.Karp.TFVCProg
import Pnp.Karp.TFVCNP

/-!
# VERTEX COVER in triangle-free graphs is NP-complete (official definitions)

* `tfvc_in_np` (`Pnp/Karp/TFVCNP.lean`): membership in NP;
* `tfis_iff_tfvc` (`Pnp/Karp/TFVCRed.lean`): complementation, bound `n - k`;
* `tfis_le_tfvc_of` (`Pnp/Karp/TFVCProg.lean`): the reduction program;
* triangle-free INDEPENDENT SET is NP-complete (M129) and `Pnp.TM2Comp.npComplete_transfer`.
-/

namespace Pnp.Karp.TFVC

open Pnp.CookLevin Pnp.Karp.TFIS

/-- **triangle-free INDEPENDENT SET ≤ₚ triangle-free VERTEX COVER**. -/
theorem tfis_le_tfvc :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) TFISLang TFVCLang :=
  tfis_le_tfvc_of tfis_iff_tfvc

/-- **VERTEX COVER in triangle-free graphs is NP-complete** (official definitions). -/
theorem tfvc_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) TFVCLang :=
  Pnp.TM2Comp.npComplete_transfer _ _ _ _ tfis_np_complete tfvc_in_np tfis_le_tfvc

end Pnp.Karp.TFVC
