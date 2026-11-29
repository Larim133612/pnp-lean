import Pnp.Karp.DomSet

/-!
# DOMINATING SET in bipartite graphs: the language and the reduction instance

DOMINATING SET remains NP-complete for bipartite graphs (Bertossi 1984).

## Encoding

As for `DSLang` (`Pnp/Karp/DomSet.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows`
an adjacency matrix on `n = |rows|` vertices (`dAdj`: either entry is `pos`).  `BDSLang w`
holds iff the graph is bipartite (a 2-colouring `c` with `c u ≠ c v` for all adjacent
`u, v < n`) and `DSLang w`.

## The reduction (from DOMINATING SET)

For `kr :: rows` (`n = |rows|`): vertices `u < n`, `n + v` (`v < n`), `x = 2n`, `y = 2n + 1`;
edges `u — n + v` iff `v = u` or `dAdj rows u v`, `x — u` for every `u < n`, and `x — y`;
bound `k + 1`.  Colouring: `u ↦ 0`, `n + v ↦ 1`, `x ↦ 1`, `y ↦ 0`.  A dominating set must
contain `x` or `y` (to dominate `y`), w.l.o.g. `x`; a vertex `n + v` of it may be replaced by
`v`; then its part in `[0, n)` dominates every `n + v`, i.e. it is a dominating set of the
original graph.
-/

namespace Pnp.Karp.BipDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet

/-- **DOMINATING SET in bipartite graphs** over `SatSym` (see the module docstring). -/
def BDSLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∃ c : ℕ → Bool, ∀ u < rows.length, ∀ v < rows.length,
        dAdj rows u v → c u ≠ c v) ∧
    DSLang w

/-- Row `u < n` of the bipartite graph: `pos` at `n + v` iff `v = u` or `u, v` adjacent. -/
def bdRow (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  (List.range (2 * rows.length)).map fun c =>
    if rows.length ≤ c ∧ (c - rows.length = u ∨ (rows.getD u []).getD (c - rows.length) zero = pos ∨
      (rows.getD (c - rows.length) []).getD u zero = pos) then pos else zero

/-- The **bipartite DOMINATING SET** instance of the DOMINATING SET word `x`. -/
def BDI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate (kr.length + 1) zero ::
      ((List.range rows.length).map (bdRow rows) ++ List.replicate rows.length [] ++
        [List.replicate rows.length pos ++ List.replicate rows.length zero ++ [zero, pos], []])).flatMap (· ++ [sep])

end Pnp.Karp.BipDS
