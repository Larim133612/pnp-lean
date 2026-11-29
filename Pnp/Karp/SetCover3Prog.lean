import Pnp.Karp.SetCover3
import Pnp.Karp.SetCoverProg

/-!
# SET COVER with sets of size ≤ 3: the reduction program

The program of M47 (`Pnp/Karp/SetCoverProg.lean`, `sp_computable`) computes `SCI`.
-/

namespace Pnp.Karp.SetCover3

open Pnp.CookLevin SatSym Pnp.Karp.SetCover

/-- **SAT ≤ₚ SET COVER with sets of size ≤ 3**, given the correctness of `SCI`. -/
theorem sat_le_s3c_of (h : ∀ w, SATLang w ↔ S3CLang (SCI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang S3CLang := by
  obtain ⟨hc⟩ := sp_computable
  exact ⟨SCI, hc, h⟩

end Pnp.Karp.SetCover3
