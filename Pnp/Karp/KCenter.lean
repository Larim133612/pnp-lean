import Pnp.Karp.DomSet

/-!
# MINIMUM K-CENTER (unit lengths): the language and the reduction instance

Garey–Johnson ND50.  *Instance:* a graph `G = (V, E)`, a length `l(e) ∈ ℤ⁺` for each edge, a
positive integer `K ≤ |V|` and a bound `B`.  *Question:* is there a set `P ⊆ V` of at most `K`
"centers" such that every vertex `v ∈ V` has distance at most `B` from some center?  The
problem is NP-complete even when all edge lengths are `1` (the case formalized here; `B` is
written in unary).

## Encoding of instances

Rows `clauses w = kr :: br :: rows`: `K = |kr|`, `B = |br|`, and `rows` is the adjacency matrix
of an undirected graph on `n = |rows|` vertices, as for DOMINATING SET (`DomSet.dAdj`: `u`, `v`
adjacent iff the entry `(u, v)` or `(v, u)` is `pos`).  The distance from `u` to `v` is at most
`d` iff there is a walk `u = p₀, p₁, …, p_k = v` with `k ≤ d` edges (all `pᵢ < n`): `WalkLe`.

## The reduction (from SAT, via DOMINATING SET)

`KCI w` is the DOMINATING SET instance `DSI w` with the row `B = 1` inserted after the budget
row: a vertex is within distance `1` of a center iff it is the center or adjacent to it.
-/

namespace Pnp.Karp.KCenter

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.SubsetSum

/-- There is a walk from `u` to `v` with at most `d` edges in the graph `rows`, through
vertices `< |rows|`. -/
def WalkLe (rows : List (List SatSym)) (d u v : ℕ) : Prop :=
  ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧ p.length ≤ d + 1 ∧
    (∀ x ∈ p, x < rows.length) ∧ p.IsChain (dAdj rows)

/-- **MINIMUM K-CENTER with unit edge lengths** over `SatSym` (see the module docstring). -/
def KCLang : Millennium.Language (List SatSym) := fun w =>
  ∃ kr br rows, clauses w = kr :: br :: rows ∧
    ∃ P : Finset ℕ, P.card ≤ kr.length ∧ (∀ u ∈ P, u < rows.length) ∧
      ∀ v < rows.length, ∃ u ∈ P, WalkLe rows br.length u v

/-- The **K-CENTER** instance of the formula `w`: `DSI w` with the row `B = 1` inserted. -/
def KCI (w : List SatSym) : List SatSym :=
  (List.replicate (NV w) zero :: [zero] :: dsRows w).flatMap (· ++ [sep])

end Pnp.Karp.KCenter
