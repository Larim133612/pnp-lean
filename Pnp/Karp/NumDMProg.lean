import Pnp.Karp.NumDMProgB
import Pnp.Karp.NumDMProgEq

/-!
# The unary NUMERICAL 3DM reduction program and SAT ≤ₚ unary NUMERICAL 3DM

`NDI w` is computed as the composition of the 3DM printer `DMI` (`mg_computable`,
`Pnp/Karp/ThreeDMProg.lean`) with the transformer `ndp_F` (`ndp_F_computable`,
`Pnp/Karp/NumDMProgB.lean`), which satisfies `ndp_F (DMI w) = NDI w` (`ndp_F_DMI`,
`Pnp/Karp/NumDMProgEq.lean`).  The transformer is M64's `tpup_F` with the items of each
block printed in the order of `triBlk3` / `gadBlk3`.
-/

namespace Pnp.Karp.NumDM

open Pnp.CookLevin Pnp.Karp.ThreeDM

theorem sat_le_ndm_of (h : ∀ w, SATLang w ↔ NDMLang (NDI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang NDMLang := by
  obtain ⟨hd⟩ := mg_computable 1 (by norm_num) DMI mg_DMI
  obtain ⟨ht⟩ := ndp_F_computable
  refine ⟨ndp_F ∘ DMI, Pnp.TM2Comp.comp hd ht, fun w => ?_⟩
  rw [Function.comp_apply, ndp_F_DMI]
  exact h w

end Pnp.Karp.NumDM
