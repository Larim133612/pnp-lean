import Pnp.Karp.HPath

/-!
# LONGEST CIRCUIT and LONGEST PATH: the languages and the reduction instances

Garey–Johnson ND28 / ND29, with unit edge lengths (both remain NP-complete in this case).

* **LONGEST CIRCUIT** (ND28).  *Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |V|`.
  *Question:* does `G` contain a simple circuit with at least `K` edges (equivalently, vertices)?
* **LONGEST PATH** (ND29).  *Instance:* a graph `G = (V, E)`, vertices `s, t ∈ V` and a positive
  integer `K`.  *Question:* is there a simple path in `G` from `s` to `t` with at least `K` edges?

## Encoding of instances

As for HAMILTONIAN CYCLE (`Pnp/Karp/Ham.lean`), a graph is a list of rows `M` (an adjacency
matrix) on the vertices `0, …, |M| - 1`; `u` and `v` are adjacent iff the entry `(u, v)` or
`(v, u)` is `pos` (`adjR`).  Numbers are unary (row lengths, symbols arbitrary).

* LONGEST CIRCUIT: rows `kr :: M`, `K = |kr|`.  `LCLang` asks for a list `σ` of distinct
  vertices, `3 ≤ |σ|`, `K ≤ |σ|`, with consecutive (cyclically) vertices adjacent.
* LONGEST PATH: rows `kr :: sr :: tr :: M`, `K = |kr|`, `s = |sr|`, `t = |tr|`.  `LPLang` asks for
  a list `σ` of distinct vertices from `s` to `t`, `K + 1 ≤ |σ|` (at least `K` edges), with
  consecutive vertices adjacent.

## The reductions (from HAMILTONIAN CYCLE, M40)

* `lcT w`: the graph `w` with `K = n = |clauses w|` (a circuit through `n` distinct vertices among
  `n` is Hamiltonian).
* `lpT x`: the graph `x` on `m = |clauses x|` vertices with `s = m - 2`, `t = m - 1`, `K = m - 1`
  (a Hamiltonian path from `m - 2` to `m - 1`).  `LPI w = lpT (hpI w)` with the HAMILTONIAN PATH
  instance `hpI` of M45 (`Pnp/Karp/HPath.lean`), whose Hamiltonian paths run between the pendant
  vertices `n + 1` and `n + 2` (for `n < 3`, `hpI w` is the edgeless graph on `2` vertices).
-/

namespace Pnp.Karp.Longest

open Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The entry `(u, v)` of the matrix `M`. -/
def entR (M : List (List SatSym)) (u v : ℕ) : SatSym := (M.getD u []).getD v zero

/-- Undirected adjacency in the graph with adjacency matrix `M`. -/
def adjR (M : List (List SatSym)) (u v : ℕ) : Prop := entR M u v = pos ∨ entR M v u = pos

/-- **LONGEST CIRCUIT** (unit lengths) over `SatSym` (see the module docstring). -/
def LCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: M => ∃ σ : List ℕ, σ.Nodup ∧ (∀ x ∈ σ, x < M.length) ∧ 3 ≤ σ.length ∧
      kr.length ≤ σ.length ∧
      ∀ i < σ.length, adjR M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0)
  | [] => False

/-- **LONGEST PATH** (unit lengths) over `SatSym` (see the module docstring). -/
def LPLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: sr :: tr :: M => ∃ σ : List ℕ, σ.Nodup ∧ (∀ x ∈ σ, x < M.length) ∧
      σ.head? = some sr.length ∧ σ.getLast? = some tr.length ∧ kr.length + 1 ≤ σ.length ∧
      ∀ i, i + 1 < σ.length → adjR M (σ.getD i 0) (σ.getD (i + 1) 0)
  | _ => False

/-- The LONGEST CIRCUIT instance of the graph `w`: `K = |clauses w|`. -/
def lcT (w : List SatSym) : List SatSym :=
  (List.replicate (clauses w).length zero :: clauses w).flatMap (· ++ [sep])

/-- The LONGEST PATH instance of the graph `x` on `m` vertices: `K = m - 1`, `s = m - 2`,
`t = m - 1`. -/
def lpT (x : List SatSym) : List SatSym :=
  (List.replicate ((clauses x).length - 1) zero :: List.replicate ((clauses x).length - 2) zero ::
    List.replicate ((clauses x).length - 1) zero :: clauses x).flatMap (· ++ [sep])

/-- The LONGEST PATH instance of the HAMILTONIAN CYCLE instance `w`. -/
def LPI (w : List SatSym) : List SatSym := lpT (Pnp.Karp.Ham.hpI w)

end Pnp.Karp.Longest
