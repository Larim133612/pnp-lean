import Pnp.Karp.SetPack3
import Pnp.Karp.SetPackingNPC
import Pnp.Karp.SetCover3Red

/-!
# SET PACKING with sets of size ≤ 3: correctness of the reduction instance

`SPI w = SCI w`, whose set rows have at most three `pos` entries (`s3r_rows`, M141), so
`S3PLang (SPI w) ↔ SPLang (SPI w)`.
-/

namespace Pnp.Karp.SetPack3

open Pnp.CookLevin SatSym Pnp.Karp.SetPacking

/-- **SAT ≤ SET PACKING (sets of size ≤ 3)** on the reduction instance. -/
theorem sat_iff_s3p (w : List SatSym) : SATLang w ↔ S3PLang (SPI w) :=
  (sat_iff_spk w).trans ⟨fun h => ⟨SetCover3.s3r_rows w, h⟩, fun h => h.2⟩

end Pnp.Karp.SetPack3
