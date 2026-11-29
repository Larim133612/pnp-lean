import Pnp.Karp.VertexCover
import Pnp.Karp.TFIS

/-!
# CONNECTED VERTEX COVER: the language and the reduction instance

CONNECTED VERTEX COVER is NP-complete (Garey–Johnson 1977, even for planar graphs of maximum
degree 4): is there a vertex cover `C` with `|C| ≤ k` whose induced subgraph is connected?

## Encoding

As for `VCLang` (`Pnp/Karp/VertexCover.lean`): rows `clauses w = kr :: rows`, `k = |kr|`,
`rows` an adjacency matrix on `n = |rows|` vertices, `TFIS.tAdj` (distinct, either entry
`pos`).  `C` is connected iff any two of its vertices are joined by a walk inside `C`.

## The reduction (from VERTEX COVER, M34)

The rows of the graph truncated to `[0, n)`, a vertex `z = n` adjacent to every `u < n`, and a
pendant vertex `z' = n + 1` at `z`; bound `k + 1`.  A vertex cover `C` gives the connected
cover `C ∪ {z}`; a connected cover must contain `z` or `z'` (edge `z — z'`), so its part in
`[0, n)` is a vertex cover with at most `k` vertices.
-/

namespace Pnp.Karp.ConnVC

open Pnp.CookLevin SatSym Pnp.Karp.TFIS

/-- **CONNECTED VERTEX COVER** over `SatSym` (see the module docstring). -/
def CVCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: rows => ∃ C : Finset ℕ, C.card ≤ kr.length ∧ (∀ u ∈ C, u < rows.length) ∧
      (∀ u < rows.length, ∀ v < rows.length, tAdj rows u v → u ∈ C ∨ v ∈ C) ∧
      ∀ u ∈ C, ∀ v ∈ C, ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧
        (∀ x ∈ p, x ∈ C) ∧ p.IsChain (tAdj rows)

/-- The **CONNECTED VERTEX COVER** instance of the VERTEX COVER word `x`. -/
def CVI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate (kr.length + 1) zero ::
      (rows.map (·.take rows.length) ++
        [List.replicate rows.length pos ++ [zero, pos], []])).flatMap (· ++ [sep])

end Pnp.Karp.ConnVC
