import Pnp.Karp.UFVS

/-!
# MINIMUM VERTEX DELETION TO A BIPARTITE GRAPH (ODD CYCLE TRANSVERSAL): the language

Garey–Johnson GT21 (INDUCED SUBGRAPH WITH PROPERTY Π, Lewis–Yannakakis) for Π = "bipartite":
*Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |V|`.  *Question:* is there a subset
`F ⊆ V` with `|F| ≤ K` such that `G - F` is bipartite?

Same encoding as UNDIRECTED FEEDBACK VERTEX SET (`Pnp/Karp/UFVS.lean`: rows `kr :: M`,
`K = |kr|`, adjacency `HamComp.adjM` on `[0, |M|)`, diagonal ignored).  `OCTLang w` asks for
`F ⊆ [0, n)`, `|F| ≤ K`, and a 2-coloring `col` of the remaining vertices that is proper.

## The reduction (from VERTEX COVER, M35, with UFVS's instance)

The UNDIRECTED FEEDBACK VERTEX SET instance `UFI x` (a triangle vertex on every edge entry) works
unchanged: for a vertex cover `C`, `G' - C` is a forest (independent originals plus triangle
vertices of degree `≤ 1`), hence bipartite (color originals `false`, triangle vertices `true`);
conversely `G' - F` bipartite means `F` meets every triangle, giving a vertex cover as for UFVS.
The program of UFVS (`ufp_redCmd`, printing `ufp_T x`, which has the same rows up to matrix
entries) is reused.
-/

namespace Pnp.Karp.OCT

open Pnp.CookLevin SatSym Pnp.Karp.HamComp Pnp.Karp.UFVS

/-- **MINIMUM VERTEX DELETION TO BIPARTITE** over `SatSym` (see the module docstring). -/
def OCTLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: M => ∃ F : Finset ℕ, F.card ≤ kr.length ∧ (∀ i ∈ F, i < M.length) ∧
      ∃ col : ℕ → Bool, ∀ u < M.length, ∀ v < M.length, u ∉ F → v ∉ F → u ≠ v →
        adjM M u v → col u ≠ col v

end Pnp.Karp.OCT
