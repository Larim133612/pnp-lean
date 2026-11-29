import Pnp.Karp.ConnDSProgB

/-!
# CONNECTED DOMINATING SET in split graphs: the language

CONNECTED DOMINATING SET remains NP-complete for split graphs (the construction of M135 is
already a split graph).

## Encoding

As for `CDSLang` (`Pnp/Karp/ConnDS.lean`); `SCDSLang w` holds iff the graph is a split graph
(a part `c u = true` whose distinct vertices are pairwise adjacent, and the other part without
any adjacency, loops included; as `SplitDS.SDSLang`) and `CDSLang w`.

## The reduction (from DOMINATING SET)

The word `cdp_CDI` printed by the program of M135 (`Pnp/Karp/ConnDSProgB.lean`): the clique
`u < n` (rows `pos^n` on the clique, so with loops) and the independent vertices `n + v`;
`cdp_ds_iff` gives the correctness.
-/

namespace Pnp.Karp.SplitCDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.ConnDS

/-- **CONNECTED DOMINATING SET in split graphs** over `SatSym`. -/
def SCDSLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∃ c : ℕ → Bool,
        (∀ u < rows.length, ∀ v < rows.length, u ≠ v → c u = true → c v = true → dAdj rows u v) ∧
        (∀ u < rows.length, ∀ v < rows.length, c u = false → c v = false → ¬ dAdj rows u v)) ∧
    CDSLang w

end Pnp.Karp.SplitCDS
