import Pnp.Karp.DegTree

/-!
# ISOMORPHIC SPANNING TREE: the language and the reduction instance

Garey–Johnson ND8.  *Instance:* a graph `G = (V, E)` and a tree `T = (V_T, E_T)` with
`|V_T| = |V|`.  *Question:* does `G` contain a spanning tree isomorphic to `T`?

## Encoding of instances

Rows `clauses w = hr :: rest`, `n = |hr|`; the graph `G` is given by the rows `rest.take n` and
`T` by the rows `rest.drop n`, both on the vertex set `[0, n)` with the adjacency `adjR` of
`Pnp/Karp/Longest.lean`.

The instance must have `T` a tree; this is part of the language (`IsTreeR`): `T` has a rooted
spanning tree `(σ, p)` in the form of M84 (`Pnp/Karp/DegTree.lean`) and every edge of `T` is one
of its tree edges `{v, p v}` (`v ≠ σ₀`).  `G` has a spanning tree isomorphic to `T` iff some
bijection `f` of `[0, n)` maps every edge of `T` to an edge of `G` (the image of `T` is then a
spanning tree of `G`, isomorphic to `T` through `f`).

## The reduction (from HAMILTONIAN PATH, M45)

`istT x`: `G` is the graph `x` (on `n = |clauses x|` vertices) and `T` is the path
`0 - 1 - ⋯ - (n - 1)` (row `i ≥ 1` has `pos` at position `i - 1`).  A bijection mapping the
path into `G` is a Hamiltonian path `f 0, f 1, …, f (n - 1)` and conversely.
-/

namespace Pnp.Karp.IsoTree

open Pnp.CookLevin SatSym Pnp.Karp.Longest

/-- `T` (rows, on `[0, n)`) is a tree, certified by a rooted spanning tree using all its edges. -/
def IsTreeR (n : ℕ) (T : List (List SatSym)) : Prop :=
  ∃ σ : List ℕ, ∃ p : ℕ → ℕ, σ.Perm (List.range n) ∧
    (∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR T (σ.getD i 0) (p (σ.getD i 0))) ∧
    ∀ u < n, ∀ v < n, adjR T u v → (u ∈ σ.tail ∧ p u = v) ∨ (v ∈ σ.tail ∧ p v = u)

/-- **ISOMORPHIC SPANNING TREE** over `SatSym` (see the module docstring). -/
def ISTLang : Millennium.Language (List SatSym) := fun w =>
  ∃ hr rest, clauses w = hr :: rest ∧ IsTreeR hr.length (rest.drop hr.length) ∧
    ∃ f : ℕ → ℕ, ((List.range hr.length).map f).Perm (List.range hr.length) ∧
      ∀ u < hr.length, ∀ v < hr.length, adjR (rest.drop hr.length) u v →
        adjR (rest.take hr.length) (f u) (f v)

/-- Row `i` of the path `0 - 1 - ⋯`: an edge to `i - 1` for `i ≥ 1`. -/
def pRow (i : ℕ) : List SatSym := if i = 0 then [] else List.replicate (i - 1) zero ++ [pos]

/-- The ISOMORPHIC SPANNING TREE instance of the graph `x`: `T` is the path on `n` vertices. -/
def istT (x : List SatSym) : List SatSym :=
  (List.replicate (clauses x).length zero ::
    (clauses x ++ (List.range (clauses x).length).map pRow)).flatMap (· ++ [sep])

end Pnp.Karp.IsoTree
