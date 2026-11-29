import Pnp.Karp.SetPacking

/-!
# SET PACKING with sets of size at most 3: the language

Garey–Johnson SP3 (comment): SET PACKING remains NP-complete if every set has at most three
elements (3-DIMENSIONAL MATCHING is a special case).

## Encoding

As for `SPLang` (`Pnp/Karp/SetPacking.lean`): rows `clauses w = u :: kr :: rs`; universe
`p < |u|`, required number `|kr|` of pairwise disjoint sets, set `i` = the positions of `pos`
in `rs[i]`.  `S3PLang w` holds iff every set row has at most three `pos` entries and
`SPLang w`.

## The reduction (from SAT)

The instance `SPI = SCI` of M51 itself (the triple rows of the X3C instance).
-/

namespace Pnp.Karp.SetPack3

open Pnp.CookLevin SatSym Pnp.Karp.SetPacking

/-- **SET PACKING with sets of size ≤ 3** over `SatSym` (see the module docstring). -/
def S3PLang : Millennium.Language (List SatSym) := fun w =>
  (∀ r ∈ (clauses w).drop 2, r.count pos ≤ 3) ∧ SPLang w

end Pnp.Karp.SetPack3
