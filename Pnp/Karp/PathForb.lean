import Pnp.Karp.Longest

/-!
# PATH WITH FORBIDDEN PAIRS: the language and the reduction instance

Garey–Johnson GT54.  *Instance:* a directed graph `G = (V, A)`, vertices `s, t ∈ V` and a
collection `C = {{a₁, b₁}, …, {a_n, b_n}}` of pairs of vertices.  *Question:* is there a directed
path from `s` to `t` in `G` that contains at most one vertex from each pair in `C`?

## Encoding of instances

Rows `clauses w = hr :: sr :: tr :: rest`: the vertices are `[0, n)` with `n = |hr|`,
`s = |sr|`, `t = |tr|`.  The first `n` rows of `rest` are the adjacency matrix of `G` (the arc
`u → v` is present iff `entR rest u v = pos`, `entR` of `Pnp/Karp/Longest.lean`), the remaining
rows `F = rest.drop n` are the matrix of the forbidden pairs (`{u, v}` is a pair iff
`entR F u v = pos` or `entR F v u = pos`).  A path is a duplicate-free list `σ` of vertices
from `s` to `t` along arcs; it must not contain both vertices of a pair.

## The reduction (from SAT; Gabow, Maheshwari and Osterweil 1976)

For a dense CNF word `w` with clauses `c₀, …, c_{M-1}` (`M = mC w`) and `L = NV w` (every
variable index of a clause is `< L`): the clause vertices `k ≤ M`, and the literal vertices
`lv M L k j = M + 1 + k L + j` (`k < M`, `j < L`), `n = M + 1 + M L`.  For every literal
`sy w k j ∈ {pos, neg}` there are arcs `k → lv k j → k + 1`; `s = 0`, `t = M`.  The pairs are
`{lv k j, lv k' j}` with `sy w k j = pos`, `sy w k' j = neg`.

A path from `0` to `M` passes through one literal vertex of every clause; avoiding the pairs means
that no variable is taken both positively and negatively, so the chosen literals extend to a
satisfying assignment; conversely a satisfying assignment gives such a path through one true
literal of every clause.
-/

namespace Pnp.Karp.PathForb

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

/-- **PATH WITH FORBIDDEN PAIRS** over `SatSym` (see the module docstring). -/
def PFLang : Millennium.Language (List SatSym) := fun w =>
  ∃ hr sr tr rest, clauses w = hr :: sr :: tr :: rest ∧
    ∃ σ : List ℕ, σ.head? = some sr.length ∧ σ.getLast? = some tr.length ∧
      (∀ v ∈ σ, v < hr.length) ∧ σ.Nodup ∧
      (∀ i, i + 1 < σ.length → entR rest (σ.getD i 0) (σ.getD (i + 1) 0) = pos) ∧
      ∀ i j, i < j → j < σ.length →
        entR (rest.drop hr.length) (σ.getD i 0) (σ.getD j 0) ≠ pos ∧
          entR (rest.drop hr.length) (σ.getD j 0) (σ.getD i 0) ≠ pos

/-- The literal vertex of position `j` of clause `k`. -/
def lv (M L k j : ℕ) : ℕ := M + 1 + k * L + j

/-- A symbol is a literal. -/
def isLit (s : SatSym) : Bool := s == pos || s == neg

/-- The adjacency row of clause vertex `k < M` (arcs to its literal vertices). -/
def cRow (M L k : ℕ) (c : List SatSym) : List SatSym :=
  List.replicate (M + 1 + k * L) zero ++ c.map fun s => if isLit s then pos else zero

/-- The adjacency row of the literal vertex `(k, j)` (an arc to `k + 1` if it is a literal). -/
def lRow (k : ℕ) (s : SatSym) : List SatSym :=
  if isLit s then List.replicate (k + 1) zero ++ [pos] else []

/-- The forbidden-pair row of the literal vertex `(k, j)`: if it is positive, the pairs with all
negative occurrences `(k', j)` of the same variable. -/
def fRow (w : List SatSym) (M L j : ℕ) (s : SatSym) : List SatSym :=
  if s = pos then
    List.replicate (M + 1) zero ++ (List.range M).flatMap fun k' =>
      (List.range L).map fun j' => if j' = j ∧ sy w k' j' = neg then pos else zero
  else []

/-- All rows of the instance (without the three header rows). -/
def pfRows (w : List SatSym) : List (List SatSym) :=
  let M := mC w
  let L := NV w
  ((List.range M).map fun k => cRow M L k ((clauses w).getD k [])) ++ [[]] ++
    ((List.range M).flatMap fun k => (List.range L).map fun j => lRow k (sy w k j)) ++
    List.replicate (M + 1) [] ++
    ((List.range M).flatMap fun k => (List.range L).map fun j => fRow w M L j (sy w k j))

/-- The **PATH WITH FORBIDDEN PAIRS** instance of the formula `w`: `n = M + 1 + M L`,
`s = 0`, `t = M`. -/
def pfI (w : List SatSym) : List SatSym :=
  (List.replicate (mC w + 1 + mC w * NV w) zero :: [] :: List.replicate (mC w) zero ::
    pfRows w).flatMap (· ++ [sep])

end Pnp.Karp.PathForb
