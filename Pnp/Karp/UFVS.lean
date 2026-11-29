import Pnp.Karp.VertexCover
import Pnp.Karp.HamComp

/-!
# UNDIRECTED FEEDBACK VERTEX SET: the language and the reduction instance

Garey–Johnson GT7 (comment: remains NP-complete for undirected graphs).  *Instance:* a graph
`G = (V, E)` and a positive integer `K ≤ |V|`.  *Question:* is there a subset `F ⊆ V` with
`|F| ≤ K` such that `G - F` contains no cycle (is a forest)?

## Encoding of instances

Rows `clauses w = kr :: M`: `K = |kr|`, and `M` the adjacency matrix on `n = |M|` vertices
(`HamComp.adjM`: `u — v` iff entry `(u, v)` or `(v, u)` is `pos`; diagonal entries are ignored,
the graphs are simple).  Acyclicity is expressed by the standard characterization *a graph is a
forest iff it is 1-degenerate*: there is an ordering of its vertices (ranks `r`, injective) in
which every vertex has at most one neighbour of smaller rank.  (A forest: order each tree by
distance from a root.  Conversely, the vertex of largest rank on a cycle has two smaller
neighbours on it.)  `UFLang w` asks for `F ⊆ [0, n)`, `|F| ≤ K`, and such ranks on `[0, n) \ F`.

## The reduction (from VERTEX COVER, M35)

For a VERTEX COVER word with rows `kr :: rows`, `n = |rows|`: the same `K`, the rows of `rows`
truncated to the vertices `[0, n)`, and, for every `p < n²`, `i = p / n`, `j = p % n`, a vertex
`n + p` adjacent to `i` and `j` when `i ≠ j` and the entry `(i, j)` of `rows` is `pos` (a
triangle on the edge), isolated otherwise.  A vertex cover `C` leaves the independent set
`V \ C` plus triangle vertices of degree `≤ 1`, a forest; conversely a feedback vertex set meets
every triangle `{i, j, n + p}`, and replacing each `n + p ∈ F` by `i` gives a vertex cover.
-/

namespace Pnp.Karp.UFVS

open Pnp.CookLevin SatSym Pnp.Karp.HamComp

/-- **UNDIRECTED FEEDBACK VERTEX SET** over `SatSym` (see the module docstring). -/
def UFLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: M => ∃ F : Finset ℕ, F.card ≤ kr.length ∧ (∀ i ∈ F, i < M.length) ∧
      ∃ r : ℕ → ℕ,
        (∀ u < M.length, ∀ v < M.length, u ∉ F → v ∉ F → u ≠ v → r u ≠ r v) ∧
        ∀ v < M.length, v ∉ F →
          ((List.range M.length).filter
            (fun u => decide (u ∉ F ∧ u ≠ v ∧ adjM M u v ∧ r u < r v))).length ≤ 1

/-- The entry `(i, j)` of `rows`. -/
def ent (rows : List (List SatSym)) (i j : ℕ) : SatSym := (rows.getD i []).getD j zero

/-- The row (of length `n`) with `pos` exactly at the columns `i` and `j`. -/
def tRow (n i j : ℕ) : List SatSym := (List.range n).map fun k => if k = i ∨ k = j then pos else zero

/-- The row of the triangle vertex `n + p`. -/
def triRow (rows : List (List SatSym)) (p : ℕ) : List SatSym :=
  if p / rows.length ≠ p % rows.length ∧ ent rows (p / rows.length) (p % rows.length) = pos
  then tRow rows.length (p / rows.length) (p % rows.length) else []

/-- The rows of the reduction graph. -/
def ufRows (rows : List (List SatSym)) : List (List SatSym) :=
  rows.map (·.take rows.length) ++ (List.range (rows.length * rows.length)).map (triRow rows)

/-- The **UNDIRECTED FEEDBACK VERTEX SET** instance of the VERTEX COVER word `x`. -/
def UFI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (kr ++ [sep]) ++ (ufRows rows).flatMap (· ++ [sep])

end Pnp.Karp.UFVS
