import Pnp.Karp.HamComp

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH: the language and the reduction instance

Garey–Johnson GT26.  *Instance:* a graph `G = (V, E)`, a non-negative integer `d ≤ |V|` and a
positive integer `K ≤ |E|`.  *Question:* is there a subset `E' ⊆ E` with `|E'| ≥ K` such that the
subgraph `G' = (V, E')` is connected and has no vertex with degree exceeding `d`?

## Encoding of instances

Rows `clauses w = dr :: kr :: M`: `d = |dr|`, `K = |kr|`, and `M` the adjacency matrix on
`n = |M|` vertices (`HamComp.adjM`: `u — v` iff entry `(u, v)` or `(v, u)` is `pos`).  `DCLang w`
asks for a set `E'` of pairs `(u, v)`, `u < v < n`, of edges, `|E'| ≥ K`, every vertex `v < n`
in at most `d` pairs of `E'` (`deg`), and any two vertices `< n` joined by a path along `E'`
(`Relation.ReflTransGen` of the symmetric relation `link`).

## The reduction (from HAMILTONIAN CYCLE, M40)

For a graph word `x` with `n = |clauses x|` vertices: `d = 2`, `K = max n 3`, the same matrix
(`DCI x`).  A Hamiltonian cycle (`n ≥ 3`) gives `n` distinct edges, connected, all degrees `2`.
Conversely `n ≥ 3` (a graph on `≤ 2` vertices has `< 3` edges); the degrees sum to `2|E'| ≥ 2n`
and are `≤ 2`, so every degree is exactly `2` and `|E'| = n`; a connected `2`-regular graph is a
single cycle through all vertices, i.e. a Hamiltonian cycle of `x`.
-/

namespace Pnp.Karp.DegConn

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.HamComp

/-- The degree of `v` in the edge set `E`. -/
def deg (E : Finset (ℕ × ℕ)) (v : ℕ) : ℕ := (E.filter fun e => e.1 = v ∨ e.2 = v).card

/-- `a` and `b` are joined by an edge of `E` (either orientation). -/
def link (E : Finset (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

/-- **DEGREE-BOUNDED CONNECTED SUBGRAPH** over `SatSym` (see the module docstring). -/
def DCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | dr :: kr :: M => ∃ E : Finset (ℕ × ℕ),
      (∀ e ∈ E, e.1 < e.2 ∧ e.2 < M.length ∧ adjM M e.1 e.2) ∧ kr.length ≤ E.card ∧
      (∀ v < M.length, deg E v ≤ dr.length) ∧
      ∀ u < M.length, ∀ v < M.length, Relation.ReflTransGen (link E) u v
  | _ => False

/-- The **DEGREE-BOUNDED CONNECTED SUBGRAPH** instance of the graph `x`: `d = 2`,
`K = max n 3`. -/
def DCI (x : List SatSym) : List SatSym :=
  [zero, zero, sep] ++ List.replicate (max (clauses x).length 3) zero ++ [sep] ++ x

end Pnp.Karp.DegConn
