import Pnp.Karp.DegConn

/-!
# MINIMUM 2-CONNECTED SUBGRAPH: the language and the reduction instance

Garey–Johnson GT31 (MINIMUM K-CONNECTED SUBGRAPH) with `K = 2`, which GJ list as NP-complete
for every fixed `K ≥ 2`.  *Instance:* a graph `G = (V, E)` and a positive integer `B ≤ |E|`.
*Question:* is there a subset `E' ⊆ E` with `|E'| ≤ B` such that `G' = (V, E')` is
2-(vertex-)connected, i.e. `|V| ≥ 3` and `G'` stays connected after deleting any one vertex?

## Encoding of instances

Rows `clauses w = br :: M`: `B = |br|`, and `M` the adjacency matrix on `n = |M|` vertices
(`HamComp.adjM`).  `BCLang w` asks that `n ≥ 3` and for a set `E'` of pairs `(u, v)`,
`u < v < n`, of edges, `|E'| ≤ B`, such that for every vertex `z < n` any two vertices
`u, v < n` different from `z` are joined by a path along `E'` avoiding `z`
(`Relation.ReflTransGen (linkAv E' z)`).

## The reduction (from HAMILTONIAN CYCLE, M40)

`BCI x = replicate n zero ++ [sep] ++ x` (`B = n = |clauses x|`, same matrix).  A Hamiltonian
cycle is 2-connected with `n` edges.  Conversely, in a 2-connected spanning subgraph every vertex
has degree `≥ 2` (it has a neighbour avoiding any given vertex), so `|E'| ≤ n` forces all degrees
to be `2`, and the connected 2-regular graph is a Hamiltonian cycle (`DegConn.dcr_bwd`).
-/

namespace Pnp.Karp.BiConn

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.HamComp Pnp.Karp.DegConn

/-- `a` and `b` are joined by an edge of `E` and both differ from `z`. -/
def linkAv (E : Finset (ℕ × ℕ)) (z a b : ℕ) : Prop := link E a b ∧ a ≠ z ∧ b ≠ z

/-- **MINIMUM 2-CONNECTED SUBGRAPH** over `SatSym` (see the module docstring). -/
def BCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | br :: M => 3 ≤ M.length ∧ ∃ E : Finset (ℕ × ℕ),
      (∀ e ∈ E, e.1 < e.2 ∧ e.2 < M.length ∧ adjM M e.1 e.2) ∧ E.card ≤ br.length ∧
      ∀ z < M.length, ∀ u < M.length, ∀ v < M.length, u ≠ z → v ≠ z →
        Relation.ReflTransGen (linkAv E z) u v

/-- The **MINIMUM 2-CONNECTED SUBGRAPH** instance of the graph `x`: `B = n`. -/
def BCI (x : List SatSym) : List SatSym :=
  List.replicate (clauses x).length zero ++ [sep] ++ x

end Pnp.Karp.BiConn
