import Pnp.Karp.DomSet

/-!
# INDEPENDENT DOMINATING SET: the language

Garey–Johnson GT2 (comment: remains NP-complete for *independent* dominating sets, i.e.
MINIMUM MAXIMAL INDEPENDENT SET).  *Instance:* a graph `G = (V, E)` and a positive integer
`K ≤ |V|`.  *Question:* is there an independent set `D ⊆ V`, `|D| ≤ K`, that dominates `G`
(equivalently, a maximal independent set of size `≤ K`)?

Same encoding as DOMINATING SET (`Pnp/Karp/DomSet.lean`: rows `kr :: rows`, budget `|kr|`,
adjacency `dAdj`).  `IDSLang w` adds to `DSLang` that no two different vertices of `D` are
adjacent.

## The reduction (from SAT, via DOMINATING SET's instance)

The DOMINATING SET instance `DSI w` (a triangle per variable, a vertex per clause adjacent to its
literals, budget `N`) works unchanged: a dominating set of size `≤ N` takes one vertex from each
triangle, and the set of true literals of a satisfying assignment is independent (literal
vertices of different variables are never adjacent).
-/

namespace Pnp.Karp.IndDom

open Pnp.CookLevin SatSym Pnp.Karp.DomSet

/-- **INDEPENDENT DOMINATING SET** over `SatSym` (see the module docstring). -/
def IDSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ kr rows, clauses w = kr :: rows ∧
    ∃ D : Finset ℕ, D.card ≤ kr.length ∧ (∀ u ∈ D, u < rows.length) ∧
      (∀ v < rows.length, v ∈ D ∨ ∃ u ∈ D, dAdj rows u v) ∧
      ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ dAdj rows u v

end Pnp.Karp.IndDom
