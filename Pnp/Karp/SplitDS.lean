import Pnp.Karp.DomSet
import Pnp.Karp.VertexCover
import Pnp.Karp.TFIS

/-!
# DOMINATING SET in split graphs: the language and the reduction instance

DOMINATING SET remains NP-complete for split graphs (Bertossi 1984): graphs whose vertices
split into a clique and an independent set.

## Encoding

As for `DSLang` (`Pnp/Karp/DomSet.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows`
an adjacency matrix on `n = |rows|` vertices (`dAdj`).  `SDSLang w` holds iff the graph is a
split graph (a part `c u = true` whose distinct vertices are pairwise adjacent, and the other
part without any adjacency, loops included) and `DSLang w`.

## The reduction (from VERTEX COVER)

For a VERTEX COVER word `kr :: rows` (`n = |rows|`; edge `{i, j}` iff `TFIS.tAdj`): the clique
`u < n` together with `z = n`; for every pair `p < n²` a vertex `n + 1 + p`, adjacent to
`p / n` and `p % n` if the pair is an edge `i < j` (`TFIS.tE`) and to `z` otherwise; a vertex
`z' = n + 1 + n²` adjacent to `z` only.  Bound `k + 1`.  A dominating set must contain `z` or
`z'`, w.l.o.g. `z`, which dominates the clique and the non-edge pairs; an edge-pair vertex in it
may be replaced by one of its ends; then its other vertices `< n` form a vertex cover.
-/

namespace Pnp.Karp.SplitDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.TFIS

/-- **DOMINATING SET in split graphs** over `SatSym` (see the module docstring). -/
def SDSLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∃ c : ℕ → Bool,
        (∀ u < rows.length, ∀ v < rows.length, u ≠ v → c u = true → c v = true → dAdj rows u v) ∧
        (∀ u < rows.length, ∀ v < rows.length, c u = false → c v = false → ¬ dAdj rows u v)) ∧
    DSLang w

/-- Row `u < n`: adjacent to the other clique vertices `v ≤ n`. -/
def sdRow (n u : ℕ) : List SatSym := (List.range (n + 1)).map fun v => if v = u then zero else pos

/-- Row `z = n`: adjacent to the non-edge pair vertices and to `z'`. -/
def sdZ (rows : List (List SatSym)) : List SatSym :=
  (List.range (rows.length + 2 + rows.length * rows.length)).map fun v =>
    if v = rows.length + 1 + rows.length * rows.length ∨
      (rows.length + 1 ≤ v ∧ v < rows.length + 1 + rows.length * rows.length ∧
        ¬ tE rows (v - (rows.length + 1))) then pos else zero

/-- Row of the pair vertex `n + 1 + p`: adjacent to both ends if `p` is an edge. -/
def sdP (rows : List (List SatSym)) (p : ℕ) : List SatSym :=
  (List.range rows.length).map fun v =>
    if tE rows p ∧ (v = p / rows.length ∨ v = p % rows.length) then pos else zero

/-- The **split DOMINATING SET** instance of the VERTEX COVER word `x`. -/
def SDI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate (kr.length + 1) zero ::
      ((List.range rows.length).map (sdRow rows.length) ++ [sdZ rows] ++
        (List.range (rows.length * rows.length)).map (sdP rows) ++ [[]])).flatMap (· ++ [sep])

end Pnp.Karp.SplitDS
