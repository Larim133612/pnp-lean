import Pnp.Karp.MaxCutNPC

/-!
# BIPARTITE SUBGRAPH is NP-complete (official definitions)

Garey–Johnson GT25.  *Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |E|`.
*Question:* is there a subset `E' ⊆ E` with `|E'| ≥ K` such that `G' = (V, E')` is bipartite?

## Encoding

As for MAX CUT (`Pnp/Karp/MaxCut.lean`): rows `clauses w = kr :: rows`, `K = |kr|`, and the graph
on `[0, n)`, `n = |rows|`, by its lower triangle (`{i, j}`, `j < i < n`, is an edge iff the entry
`(i, j)` is `pos`).  An edge set `E'` is a finset of pairs `(i, j)` with `j < i`; `(V, E')` is
bipartite iff some 2-colouring `s` separates the ends of every edge of `E'`.

## Proof

`BSLang = MCLang` (`bs_eq_mc`): the cut edges of a colouring form a bipartite subgraph, and the
edges of a bipartite subgraph are cut by its colouring.  NP-completeness then transfers from
MAX CUT (`Pnp.Karp.MaxCut.mc_np_complete`, M56).
-/

namespace Pnp.Karp.BipSub

open Pnp.CookLevin SatSym Pnp.Karp.MaxCut

/-- **BIPARTITE SUBGRAPH** over `SatSym` (see the module docstring). -/
def BSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: rows => ∃ E : Finset (ℕ × ℕ), kr.length ≤ E.card ∧
      (∀ p ∈ E, p.2 < p.1 ∧ p.1 < rows.length ∧ (rows.getD p.1 []).getD p.2 zero = pos) ∧
      ∃ s : ℕ → Bool, ∀ p ∈ E, s p.1 ≠ s p.2

end Pnp.Karp.BipSub
