import Pnp.Karp.SetPack3
import Pnp.Karp.SetPackProg

/-!
# SET PACKING with sets of size ≤ 3: the reduction program

`SPI w = SCI w`, computed by the program of M47 (`sp_computable`).
-/

namespace Pnp.Karp.SetPack3

open Pnp.CookLevin SatSym Pnp.Karp.SetCover Pnp.Karp.SetPacking

/-- **SAT ≤ₚ SET PACKING with sets of size ≤ 3**, given the correctness of `SPI`. -/
theorem sat_le_s3p_of (h : ∀ w, SATLang w ↔ S3PLang (SPI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang S3PLang := by
  obtain ⟨hc⟩ := sp_computable
  exact ⟨SPI, hc, h⟩

end Pnp.Karp.SetPack3
