import Pnp.Karp.ConnDS
import Pnp.Karp.BipDS

/-!
# CONNECTED DOMINATING SET in bipartite graphs: the language

CONNECTED DOMINATING SET remains NP-complete for bipartite graphs (Pfaff, Laskar and
Hedetniemi 1983).

## Encoding

As for `CDSLang` (`Pnp/Karp/ConnDS.lean`); `BCDSLang w` holds iff the graph is bipartite (a
2-colouring `c` with `c u ≠ c v` for adjacent `u, v < n`) and `CDSLang w`.

## The reduction (from DOMINATING SET)

The instance `BipDS.BDI` of M130 itself: the closed-neighbourhood double `u — n + v`
(`v ∈ N[u]`), a vertex `x = 2n` adjacent to every `u < n` and a pendant `y = 2n + 1` on `x`;
bound `k + 1`.  For a dominating set `D`, `D ∪ {x}` is a connected dominating set (a star
around `x`).  Conversely a connected dominating set is in particular a dominating set, and
`BipDS.ds_iff_bds` applies.
-/

namespace Pnp.Karp.BipCDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.ConnDS

/-- **CONNECTED DOMINATING SET in bipartite graphs** over `SatSym`. -/
def BCDSLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∃ c : ℕ → Bool, ∀ u < rows.length, ∀ v < rows.length,
        dAdj rows u v → c u ≠ c v) ∧
    CDSLang w

end Pnp.Karp.BipCDS
