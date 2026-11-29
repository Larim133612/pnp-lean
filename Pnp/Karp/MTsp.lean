import Pnp.Karp.Tsp

/-!
# TRAVELING SALESMAN with the triangle inequality (unary): the language and the instance

Garey–Johnson ND22 (comment: remains NP-complete if the distances satisfy the triangle
inequality, even if all distances are `1` or `2`).  Distances are written in **unary**, so
NP-completeness of this language is NP-completeness in the strong sense.

## Encoding of instances

Rows `clauses w = br :: M`: `B = |br|`, and `M` is the distance matrix on `n = |M|` cities,
row `u` a list of `neg`-separated chunks as for TSP (`Pnp/Karp/Tsp.lean`), the distance
`ud M u v` being the **length** of the `v`-th chunk (`Tsp.wchunk`).  `MTSPLang w` holds iff
`n ≥ 3`, the distances satisfy the triangle inequality `ud u x ≤ ud u v + ud v x` for all
pairwise distinct `u, v, x < n`, and some tour (an ordering `σ` of the cities) has cost
`Σ_i ud σ_i σ_{(i+1) % n} ≤ B`.

## The reduction (from HAMILTONIAN CYCLE)

For a graph `w` (`Pnp/Karp/Ham.lean`) on `N` vertices: `B = N` and distance `1` (chunk `pos`)
on edges, `2` (chunk `pos pos`) elsewhere; `1 ≤ d ≤ 2` gives the triangle inequality, and a tour
of cost `≤ N` uses only edges.
-/

namespace Pnp.Karp.MTsp

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.Tsp

/-- The unary distance `(u, v)` of the matrix `M`. -/
def ud (M : List (List SatSym)) (u v : ℕ) : ℕ := (wchunk (M.getD u []) v).length

/-- The cost of the tour `σ` (cyclically), unary distances. -/
def mCost (M : List (List SatSym)) (σ : List ℕ) : ℕ :=
  ((List.range σ.length).map fun i => ud M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0)).sum

/-- **TRAVELING SALESMAN with the triangle inequality** (unary) over `SatSym`. -/
def MTSPLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | br :: M => 3 ≤ M.length ∧
      (∀ u < M.length, ∀ v < M.length, ∀ x < M.length, u ≠ v → v ≠ x → u ≠ x →
        ud M u x ≤ ud M u v + ud M v x) ∧
      ∃ σ : List ℕ, σ.Perm (List.range M.length) ∧ mCost M σ ≤ br.length

/-- The chunk of the entry `(u, v)`: distance `1` on an edge, `2` otherwise. -/
def mEnt (w : List SatSym) (u v : ℕ) : List SatSym :=
  if Ham.ent w u v = pos ∨ Ham.ent w v u = pos then [pos] else [pos, pos]

/-- Row `u` of the distance matrix. -/
def mRow (w : List SatSym) (u : ℕ) : List SatSym :=
  (List.range (clauses w).length).flatMap fun v => mEnt w u v ++ [neg]

/-- The instance of the graph `w`: budget `N`, distances `1` on edges and `2` elsewhere. -/
def mtspI (w : List SatSym) : List SatSym :=
  (List.replicate (clauses w).length zero :: (List.range (clauses w).length).map (mRow w)).flatMap
    (· ++ [sep])

end Pnp.Karp.MTsp
