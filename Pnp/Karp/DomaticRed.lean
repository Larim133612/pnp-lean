import Pnp.Karp.DomaticRedB

/-!
# DOMATIC NUMBER: the instance `DMI w` is a yes-instance iff `w` is satisfiable

`dmr_generic` (`Pnp/Karp/DomaticRedB.lean`): a 3-COLORING word `x` is a yes-instance iff
`dmT x` has three disjoint dominating sets (clique on `M = m + 3` vertices plus one pair vertex
for every pair `(i, j)`, see `Pnp/Karp/Domatic.lean`).  Composed with M36 (`Color.sat_iff_col`)
this gives `sat_iff_dm`.
-/

namespace Pnp.Karp.Domatic

open Pnp.CookLevin

/-- **SAT ↔ DOMATIC NUMBER** on the instance `DMI w = dmT (Color.G w)`. -/
theorem sat_iff_dm (w : List SatSym) : SATLang w ↔ DomLang (DMI w) :=
  (Color.sat_iff_col w).trans (dmr_generic _)

end Pnp.Karp.Domatic
