import Pnp.Karp.Tsp

/-!
# QUADRATIC ASSIGNMENT (unary): the language and the reduction instance

Garey–Johnson ND43.  *Instance:* non-negative integer costs `c_ij`, `1 ≤ i, j ≤ n`, distances
`d_kl`, `1 ≤ k, l ≤ m`, and a bound `B`.  *Question:* is there a one-to-one function
`f : {1..n} → {1..m}` with `Σ_{i ≠ j} c_ij · d_{f(i) f(j)} ≤ B`?  All numbers are written in
**unary**, so NP-completeness of this language is NP-completeness in the strong sense.

## Encoding of instances

Rows `clauses w = br :: nr :: rest`: `B = |br|`, `n = |nr|`, the first `n` rows of `rest` are the
cost matrix and the remaining `m = |rest| - n` rows the distance matrix.  As for TSP
(`Pnp/Karp/Tsp.lean`), row `u` of a matrix is a list of `neg`-separated chunks; here the entry
`(u, v)` is the **length** of the `v`-th chunk (`Tsp.wchunk`) of row `u` (missing entries are `0`).

## The reduction (from HAMILTONIAN CYCLE)

For a graph `w` (`Pnp/Karp/Ham.lean`) on `N = |clauses w|` vertices: `B = 0`, `n = max N 3`
facilities with the cycle costs `c_{i, (i+1) % n} = 1` (all other costs `0`), and the `N × N`
distance matrix `Tsp.tRow w` of the TSP reduction (distance `0` on edges, `1` elsewhere).  If
`N < 3` there is no one-to-one `f` (`n = 3 > N = m`), and `UHamLang` requires `N ≥ 3`; for
`N ≥ 3` the cost of `f` is the cost of the tour `f(0), …, f(N-1)`, which is `0` iff it is a
Hamiltonian cycle.
-/

namespace Pnp.Karp.QAP

open Pnp.CookLevin SatSym Pnp.Karp.Tsp

/-- The unary entry `(u, v)` of the matrix `M`. -/
def uent (M : List (List SatSym)) (u v : ℕ) : ℕ := (wchunk (M.getD u []) v).length

/-- The cost of the assignment `f` (costs `C` on `n` facilities, distances `D`). -/
def qcost (n : ℕ) (C D : List (List SatSym)) (f : ℕ → ℕ) : ℕ :=
  ((List.range n).map fun i => ((List.range n).map fun j =>
    if i = j then 0 else uent C i j * uent D (f i) (f j)).sum).sum

/-- **QUADRATIC ASSIGNMENT** (unary) over `SatSym` (see the module docstring). -/
def QAPLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | br :: nr :: rest => ∃ f : ℕ → ℕ, (∀ i < nr.length, f i < (rest.drop nr.length).length) ∧
      (∀ i < nr.length, ∀ j < nr.length, f i = f j → i = j) ∧
      qcost nr.length (rest.take nr.length) (rest.drop nr.length) f ≤ br.length
  | _ => False

/-- Row `i` of the cycle cost matrix on `n` facilities. -/
def cRow (n i : ℕ) : List SatSym :=
  (List.range n).flatMap fun j => (if j = (i + 1) % n then [pos] else []) ++ [neg]

/-- The **QUADRATIC ASSIGNMENT** instance of the graph `w`. -/
def QAPI (w : List SatSym) : List SatSym :=
  ([] :: List.replicate (max (clauses w).length 3) zero ::
    (List.range (max (clauses w).length 3)).map (cRow (max (clauses w).length 3)) ++
    (List.range (clauses w).length).map (tRow w)).flatMap (· ++ [sep])

end Pnp.Karp.QAP
