import Pnp.Karp.DomSet

/-!
# CONNECTED DOMINATING SET: the language and the reduction instance

Garey–Johnson GT2 (comment): DOMINATING SET remains NP-complete if the dominating set is
required to induce a connected subgraph.

## Encoding

As for `DSLang` (`Pnp/Karp/DomSet.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows`
an adjacency matrix on `n = |rows|` vertices (`dAdj`: either entry is `pos`).  `CDSLang w`
holds iff some dominating set `D` of at most `k` vertices is connected: any two of its
vertices are joined by a walk (`List.IsChain (dAdj rows)`) all of whose vertices lie in `D`.

## The reduction (from DOMINATING SET)

The split graph on `2n` vertices: a clique on `u < n`, and `u — n + v` iff `v = u` or
`dAdj rows u v` (row `cdRow rows u`; the rows of `n + v` are empty).  Same bound `k`.
A dominating set `D ⊆ [0, n)` of the original graph dominates the new one and is connected
(inside the clique); conversely, for a dominating set `D'` of the new graph,
`{u < n | u ∈ D' ∨ n + u ∈ D'}` dominates the original graph (a vertex `n + v` is dominated
by itself or by some `u < n` with `v = u ∨ dAdj rows u v`).
-/

namespace Pnp.Karp.ConnDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet

/-- **CONNECTED DOMINATING SET** over `SatSym` (see the module docstring). -/
def CDSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ kr rows, clauses w = kr :: rows ∧
    ∃ D : Finset ℕ, D.card ≤ kr.length ∧ (∀ u ∈ D, u < rows.length) ∧
      (∀ v < rows.length, v ∈ D ∨ ∃ u ∈ D, dAdj rows u v) ∧
      ∀ u ∈ D, ∀ v ∈ D, ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧
        (∀ x ∈ p, x ∈ D) ∧ p.IsChain (dAdj rows)

/-- Row `u < n` of the new graph: the clique `c < n, c ≠ u`, and `n + v` for
`v = u ∨ dAdj rows u v`. -/
def cdRow (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  (List.range (2 * rows.length)).map fun c =>
    if c < rows.length then (if c = u then zero else pos)
    else if c - rows.length = u ∨ (rows.getD u []).getD (c - rows.length) zero = pos ∨
      (rows.getD (c - rows.length) []).getD u zero = pos then pos else zero

/-- The **CONNECTED DOMINATING SET** instance of the DOMINATING SET word `x`. -/
def CDI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate kr.length zero ::
      ((List.range rows.length).map (cdRow rows) ++ List.replicate rows.length [])).flatMap
        (· ++ [sep])

end Pnp.Karp.ConnDS
