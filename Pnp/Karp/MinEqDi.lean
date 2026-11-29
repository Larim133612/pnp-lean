import Pnp.Karp.DHPath
import Pnp.Karp.Longest

/-!
# MINIMUM EQUIVALENT DIGRAPH: the language and the reduction instance

Garey–Johnson GT33.  *Instance:* a directed graph `G = (V, A)` and a positive integer
`K ≤ |A|`.  *Question:* is there a subset `A' ⊆ A` with `|A'| ≤ K` such that, for every ordered
pair of vertices `u, v`, the graph `(V, A')` has a directed path from `u` to `v` iff `G` has one?

## Encoding of instances

An instance is a word `w` over `SatSym` with rows `clauses w = kr :: M`: `K = |kr|` (unary) and
`M` is an adjacency matrix on the vertices `0, …, |M| - 1`, with an arc `u → v` iff `u, v < |M|`
and the entry `(u, v)` is `pos` (`arcV`).  `MEDLang w` asks for a finite set `B` of arcs of the
matrix with `|B| ≤ K` and the same reachability (reflexive–transitive closure) on the vertices.

## The reduction (from DIRECTED HAMILTONIAN PATH, M50)

For the digraph `w` on `n` vertices (`Pnp/Karp/DHPath.lean`), `MEDI w` adds a vertex `x = n`
with arcs `x → v` and `v → x` for every vertex `v` (and a loop at `x`), and `K = n + 1`.  The new
digraph is strongly connected.  A Hamiltonian path `σ` of `w` gives the Hamiltonian cycle
`x → σ₀ → ⋯ → σ_{n-1} → x` (`n + 1` arcs).  Conversely, on `N = n + 1 ≥ 2` vertices a strongly
connected spanning set of at most `N` arcs has exactly one arc out of and one arc into every
vertex (and no loops), so it is a Hamiltonian cycle; removing `x` leaves a Hamiltonian path
of `w`.
-/

namespace Pnp.Karp.MinEqDi

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham Pnp.Karp.Longest

/-- The arc `u → v` of the digraph with adjacency matrix `M` (both ends are vertices). -/
def arcV (M : List (List SatSym)) (u v : ℕ) : Prop := u < M.length ∧ v < M.length ∧ entR M u v = pos

/-- **MINIMUM EQUIVALENT DIGRAPH** over `SatSym` (see the module docstring). -/
def MEDLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: M => ∃ B : Finset (ℕ × ℕ), (∀ p ∈ B, arcV M p.1 p.2) ∧ B.card ≤ kr.length ∧
      ∀ u < M.length, ∀ v < M.length,
        (Relation.ReflTransGen (fun a b => (a, b) ∈ B) u v ↔ Relation.ReflTransGen (arcV M) u v)
  | [] => False

/-- Row `u` of the new matrix: row `u` of `w` cut/padded to `n` entries, then the arc `u → x`. -/
def medRow (w : List SatSym) (u : ℕ) : List SatSym :=
  (List.range (clauses w).length).map (ent w u) ++ [pos]

/-- The MINIMUM EQUIVALENT DIGRAPH instance of the digraph `w`: the new vertex `x = n` joined both
ways to every vertex, and `K = n + 1`. -/
def MEDI (w : List SatSym) : List SatSym :=
  (List.replicate ((clauses w).length + 1) zero ::
    ((List.range (clauses w).length).map (medRow w) ++
      [List.replicate ((clauses w).length + 1) pos])).flatMap (· ++ [sep])

end Pnp.Karp.MinEqDi
