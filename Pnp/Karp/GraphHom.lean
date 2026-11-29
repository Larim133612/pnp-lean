import Pnp.Karp.Color

/-!
# GRAPH HOMOMORPHISM: the language and the reduction instance

Garey–Johnson GT52.  *Instance:* graphs `G = (V₁, E₁)`, `H = (V₂, E₂)`.  *Question:* is there a
function `f : V₁ → V₂` such that `{u, v} ∈ E₁` implies `{f u, f v} ∈ E₂`?

## Encoding of instances

Rows `clauses w = hr :: rest`, `m = |hr|`: the first `m` rows of `rest` are the adjacency matrix
of `H`, the remaining rows that of `G` (both read as in 3-COLORING, `Pnp/Karp/Color.lean`: the
entry `(i, j)` of a matrix is `pos` for an edge; a `pos` in either orientation gives the edge).
`HomLang w` asks for `f : ℕ → ℕ` mapping every `pos` entry `(i, j)` of `G` to an edge
`{f i, f j}` of `H`.  (Indices without any `pos` entry are isolated vertices.)

## The reduction (from 3-COLORING, M36)

`HomI w = [zero, zero, zero, sep] ++ k3W ++ w`: `m = 3`, `H = K₃`, `G` = the graph of `w`.
A homomorphism into `K₃` is exactly a proper 3-coloring.
-/

namespace Pnp.Karp.GraphHom

open Pnp.CookLevin SatSym

/-- The entry `(i, j)` of the matrix `M` (missing entries are `zero`). -/
def ent (M : List (List SatSym)) (i j : ℕ) : SatSym := (M.getD i []).getD j zero

/-- **GRAPH HOMOMORPHISM** over `SatSym` (see the module docstring). -/
def HomLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | hr :: rest =>
    ∃ f : ℕ → ℕ, ∀ i j, ent (rest.drop hr.length) i j = pos →
      ent (rest.take hr.length) (f i) (f j) = pos ∨ ent (rest.take hr.length) (f j) (f i) = pos

/-- The rows of `K₃` (each edge written in both orientations). -/
def k3Rows : List (List SatSym) := [[zero, pos, pos], [pos, zero, pos], [pos, pos, zero]]

/-- The encoding of `K₃`. -/
def k3W : List SatSym := k3Rows.flatMap (· ++ [sep])

/-- The **GRAPH HOMOMORPHISM** instance of the graph `w`: `H = K₃`. -/
def HomI (w : List SatSym) : List SatSym := [zero, zero, zero, sep] ++ k3W ++ w

end Pnp.Karp.GraphHom
