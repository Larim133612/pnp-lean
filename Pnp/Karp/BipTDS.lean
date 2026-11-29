import Pnp.Karp.TotDS

/-!
# TOTAL DOMINATING SET in bipartite graphs: the language

TOTAL DOMINATING SET remains NP-complete for bipartite graphs (Pfaff, Laskar and
Hedetniemi 1983).

## Encoding

As for `TDSLang` (`Pnp/Karp/TotDS.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows`
an adjacency matrix on `n = |rows|` vertices (`dAdj`).  `BTDSLang w` holds iff the graph is
bipartite (a 2-colouring `c` with `c u ≠ c v` for adjacent `u, v < n`; a loop entry makes it
non-bipartite) and `TDSLang w`.

## The reduction (from DOMINATING SET)

The instance `TDI` of M132 itself: the closed-neighbourhood double is bipartite
(`c u = decide (u < n)`), and `ds_iff_tds` gives the correctness.
-/

namespace Pnp.Karp.BipTDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.TotDS

/-- **TOTAL DOMINATING SET in bipartite graphs** over `SatSym` (see the module docstring). -/
def BTDSLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∃ c : ℕ → Bool, ∀ u < rows.length, ∀ v < rows.length,
        dAdj rows u v → c u ≠ c v) ∧
    TDSLang w

end Pnp.Karp.BipTDS
