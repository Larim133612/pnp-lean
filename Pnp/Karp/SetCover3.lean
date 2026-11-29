import Pnp.Karp.SetCover

/-!
# SET COVER with sets of size at most 3: the language

Garey–Johnson SP5 (comment): MINIMUM COVER remains NP-complete if every set has at most
three elements (X3C is a special case).

## Encoding

As for `SCLang` (`Pnp/Karp/SetCover.lean`): rows `clauses w = u :: kr :: rs`; universe
`p < |u|`, budget `|kr|`, set `i` = the positions of `pos` in `rs[i]`.  `S3CLang w` holds iff
every set row has at most three `pos` entries and `SCLang w`.

## The reduction (from SAT)

The instance `SCI` of M47 itself: its set rows are the triple rows `triRow` of the X3C
instance (three one-hot blocks, so at most three `pos` entries).
-/

namespace Pnp.Karp.SetCover3

open Pnp.CookLevin SatSym Pnp.Karp.SetCover

/-- **SET COVER with sets of size ≤ 3** over `SatSym` (see the module docstring). -/
def S3CLang : Millennium.Language (List SatSym) := fun w =>
  (∀ r ∈ (clauses w).drop 2, r.count pos ≤ 3) ∧ SCLang w

end Pnp.Karp.SetCover3
