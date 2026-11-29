import Pnp.Karp.BipDS

/-!
# TOTAL DOMINATING SET: the language and the reduction instance

TOTAL DOMINATING SET is NP-complete (Pfaff, Laskar and Hedetniemi): is there a set `D` of at
most `k` vertices such that *every* vertex (also every vertex of `D`) has a neighbour in `D`?

## Encoding

As for `DSLang` (`Pnp/Karp/DomSet.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows`
an adjacency matrix on `n = |rows|` vertices (`dAdj`: either entry is `pos`).

## The reduction (from DOMINATING SET)

The bipartite "closed-neighbourhood double" of the graph: vertices `u < n` and `n + v`
(`v < n`), with `u — n + v` iff `v = u` or `dAdj rows u v` (the rows `BipDS.bdRow`, as in
M130), bound `2k`.  For a total dominating set `D`, both `D ∩ [0, n)` and
`{v | n + v ∈ D}` are dominating sets of the original graph, so one of them has at most `k`
vertices; conversely `D ∪ (n + D)` is a total dominating set for a dominating set `D`.
-/

namespace Pnp.Karp.TotDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.BipDS

/-- **TOTAL DOMINATING SET** over `SatSym` (see the module docstring). -/
def TDSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ kr rows, clauses w = kr :: rows ∧
    ∃ D : Finset ℕ, D.card ≤ kr.length ∧ (∀ u ∈ D, u < rows.length) ∧
      ∀ v < rows.length, ∃ u ∈ D, dAdj rows u v

/-- The **TOTAL DOMINATING SET** instance of the DOMINATING SET word `x`. -/
def TDI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate (2 * kr.length) zero ::
      ((List.range rows.length).map (bdRow rows) ++ List.replicate rows.length [])).flatMap
        (· ++ [sep])

end Pnp.Karp.TotDS
