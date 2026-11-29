import Pnp.Karp.BipHam
import Pnp.Karp.HPath

/-!
# HAMILTONIAN PATH in bipartite graphs: the language and the reduction instance

Garey–Johnson GT39 (comment): HAMILTONIAN PATH remains NP-complete for bipartite graphs
(Krishnamoorthy 1975).

## Encoding

As for `UHPathLang` (`Pnp/Karp/HPath.lean`): the rows `clauses w` are an adjacency matrix on
`n = |clauses w|` vertices (`adjU`).  `BHPathLang w` holds iff the graph is bipartite (a
2-colouring `c` with `c u ≠ c v` for all adjacent `u, v < n`) and has a Hamiltonian path.

## The reduction (from bipartite HAMILTONIAN CYCLE, M126)

The instance `hpI` of M45 (`Pnp/Karp/HPath.lean`): a copy `n` of the vertex `0` and pendants
`n + 1 — 0`, `n + 2 — n`.  It is bipartite iff the original graph is (colour the copy as `0`,
the pendants with the other colour), and it has a Hamiltonian path iff the original graph has
a Hamiltonian cycle (`uham_iff_uhpath`).
-/

namespace Pnp.Karp.BipHPath

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- **HAMILTONIAN PATH in bipartite graphs** over `SatSym` (see the module docstring). -/
def BHPathLang : Millennium.Language (List SatSym) := fun w =>
  (∃ c : ℕ → Bool, ∀ u < (clauses w).length, ∀ v < (clauses w).length, adjU w u v → c u ≠ c v) ∧
    UHPathLang w

end Pnp.Karp.BipHPath
