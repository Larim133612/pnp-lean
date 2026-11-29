import Pnp.Karp.DHam

/-!
# HAMILTONIAN CYCLE in bipartite graphs: the language and the reduction instance

Garey–Johnson GT37 (comment): HAMILTONIAN CIRCUIT remains NP-complete for bipartite graphs.

## Encoding

As for `UHamLang` (`Pnp/Karp/Ham.lean`): the rows `clauses w` are the adjacency matrix of an
undirected graph on `n = |clauses w|` vertices (`adjU`).  `BHamLang w` holds iff the graph is
bipartite (a 2-colouring `c` with `c u ≠ c v` for all adjacent `u, v < n`; a vertex with a loop
entry `(u, u) = pos` makes the graph non-bipartite) and has a Hamiltonian cycle (`UHamLang w`).

## The reduction (from DIRECTED HAMILTONIAN CYCLE, M43)

For a digraph `x` on `n ≥ 3` vertices, every vertex `v` becomes the path
`4v — 4v+1 — 4v+2 — 4v+3` (in, two middles, out) and every arc `u → v` with `u ≠ v` becomes the
edge `4u+3 — 4v`.  The colouring `c (4v + i) = i % 2` is proper.  The middle vertices have
degree `2`, so a Hamiltonian cycle traverses every path completely and leaves the out end of
`u` towards the in end of a successor: it is a directed Hamiltonian cycle of `x`.  For `n < 3`
the instance is the empty word (no rows, not in the language).
-/

namespace Pnp.Karp.BipHam

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- **HAMILTONIAN CYCLE in bipartite graphs** over `SatSym` (see the module docstring). -/
def BHamLang : Millennium.Language (List SatSym) := fun w =>
  (∃ c : ℕ → Bool, ∀ u < (clauses w).length, ∀ v < (clauses w).length, adjU w u v → c u ≠ c v) ∧
    UHamLang w

/-- Row `4v + i` of the split graph of the digraph `x` (`n` vertices). -/
def bhRow (x : List SatSym) (n r : ℕ) : List SatSym :=
  (List.range (4 * n)).map fun j =>
    if r % 4 = 3 then
      (if j % 4 = 0 ∧ j / 4 ≠ r / 4 ∧ ent x (r / 4) (j / 4) = pos then pos else zero)
    else if j = r + 1 then pos else zero

/-- The **bipartite HAMILTONIAN CYCLE** instance of the digraph `x`. -/
def BHI (x : List SatSym) : List SatSym :=
  if (clauses x).length < 3 then [] else
    ((List.range (4 * (clauses x).length)).map (bhRow x (clauses x).length)).flatMap (· ++ [sep])

end Pnp.Karp.BipHam
