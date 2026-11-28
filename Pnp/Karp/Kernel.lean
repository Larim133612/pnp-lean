import Pnp.Karp.SetSplit
import Pnp.Karp.CommonSub

/-!
# KERNEL: the language and the reduction instance

Garey–Johnson GT57.  *Instance:* a directed graph `G = (V, A)`.  *Question:* does `G` have a
*kernel*, a set `V' ⊆ V` such that no two vertices of `V'` are joined by an arc and every vertex
of `V \ V'` has an arc to some vertex of `V'`?

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w`, the adjacency matrix of a directed graph
on `[0, n)`, `n = |clauses w|`: `(i, j)` is an arc iff the entry `ent (clauses w) i j` is `pos`
(`Pnp/Karp/CommonSub.lean`; missing entries are `zero`).  Diagonal entries (loops) are ignored.

## The reduction (from SAT; Chvátal 1973)

For a dense CNF word `w` with clauses `c₀, …, c_{M-1}` and `N = |w|` (every variable index of a
clause is `< N`):
* clause vertices `3m + k` (`m < M`, `k < 3`) form a directed triangle
  `3m → 3m+1 → 3m+2 → 3m`, and each of them has an arc to every literal vertex of `c_m`;
* literal vertices `3M + 2i` (`xᵢ`) and `3M + 2i + 1` (`¬xᵢ`), `i < N`, with arcs both ways
  between `xᵢ` and `¬xᵢ`.
A satisfying assignment gives the kernel of its true literals.  Conversely no clause vertex is in
a kernel (if `3m + k` were, its successor in the triangle would need an arc into the kernel, but
it shares all literal arcs with `3m + k`), so a kernel contains exactly one literal of each pair and
every clause has a literal in it.

Rows: `zeros(3m) ++ trip k ++ zeros(3(M-1-m)) ++ dbl c_m` for the clause vertices (`dbl` of
`Pnp/Karp/SetSplit.lean`), `zeros(3M + 2i + 1) ++ [pos]` and `zeros(3M + 2i) ++ [pos]` for the
literal vertices.
-/

namespace Pnp.Karp.Kernel

open Pnp.CookLevin SatSym Pnp.Karp.SetSplit

/-- `(i, j)` is an arc of the graph with adjacency rows `M`. -/
def arc (M : List (List SatSym)) (i j : ℕ) : Prop := Pnp.Karp.CommonSub.ent M i j = pos

/-- **KERNEL** over `SatSym` (see the module docstring). -/
def KerLang : Millennium.Language (List SatSym) := fun w =>
  ∃ K : Finset ℕ, (∀ v ∈ K, v < (clauses w).length) ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ arc (clauses w) u v) ∧
    ∀ v < (clauses w).length, v ∉ K → ∃ u ∈ K, arc (clauses w) v u

/-- The triangle part of the row of clause vertex `3m + k`: an arc to `3m + (k + 1) % 3`. -/
def trip (k : ℕ) : List SatSym :=
  if k = 0 then [zero, pos, zero] else if k = 1 then [zero, zero, pos] else [pos, zero, zero]

/-- The row of the clause vertex `3m + k` (`M` clauses). -/
def cRow (M m k : ℕ) (c : List SatSym) : List SatSym :=
  List.replicate (3 * m) zero ++ trip k ++ List.replicate (3 * (M - 1 - m)) zero ++ dbl c

/-- The rows of the clause vertices. -/
def cRows (cs : List (List SatSym)) : List (List SatSym) :=
  (List.range cs.length).flatMap fun m =>
    (List.range 3).map fun k => cRow cs.length m k (cs.getD m [])

/-- The rows of the literal vertices `xᵢ`, `¬xᵢ`. -/
def lRows (M N : ℕ) : List (List SatSym) :=
  (List.range N).flatMap fun i =>
    [List.replicate (3 * M + 2 * i + 1) zero ++ [pos], List.replicate (3 * M + 2 * i) zero ++ [pos]]

/-- The **KERNEL** instance of the formula `w`. -/
def kerT (w : List SatSym) : List SatSym :=
  (cRows (clauses w) ++ lRows (clauses w).length w.length).flatMap (· ++ [sep])

end Pnp.Karp.Kernel
