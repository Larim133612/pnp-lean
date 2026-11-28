import Pnp.Karp.DegTree
import Pnp.Karp.SetCover

/-!
# MAXIMUM LEAF SPANNING TREE: the language and the reduction instance

Garey–Johnson ND2.  *Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |V|`.
*Question:* is there a spanning tree of `G` in which `K` or more vertices have degree `1`?

## Encoding of instances

Rows `kr :: M`, `K = |kr|`, and the graph `M` on `n = |M|` vertices with the adjacency `adjR`
of `Pnp/Karp/Longest.lean`.  Spanning trees are given in the rooted form of M84
(`Pnp/Karp/DegTree.lean`: an ordering `σ` of `[0, n)` and a parent map `p` with `p σᵢ` among
`σ₀, …, σᵢ₋₁` and adjacent to `σᵢ`), and `treeDeg σ p v` is the degree of `v` in the tree; the
leaves are the vertices of degree `1`.  (The side condition `K ≤ |V|` is irrelevant.)

## The reduction (from SET COVER, M47)

For a SET COVER instance `x` with rows `u :: kr :: rs` (elements `e < N = |u|`, sets
`rs[j]`, `j < m = |rs|`, budget `k = |kr|`), `mlT x` is the graph `mlG N rs` on
`n = N + m + 3` vertices

* `0` (the hub `h`), `1`, `2` (two pendants adjacent only to `h`),
* `3 + e` for the elements `e < N` (empty rows),
* `3 + N + j` for the sets, with the row `pos :: zero :: zero :: rs[j]` (adjacent to `h` and to
  the vertex `3 + e` for every `e` in `rs[j]`; positions of `rs[j]` at or beyond `N` only give
  edges between set vertices, which do not matter),

with `K = N + m + 2 - k` (`= n - 1 - k`).

*Cover ⇒ tree:* root at `h`, hang the pendants and all sets on `h` and every element on a chosen
set containing it; only `h` and chosen sets can be inner vertices.  *Tree ⇒ cover:* `h` is
inner (two pendants hang on it), so at most `k` other vertices are inner; a leaf element hangs on
a set that is inner (otherwise the two would form a component of size `2 < n`), and an inner
element is adjacent in the tree to some set; these sets form a cover of size at most `k`.
Words not of the form `u :: kr :: rs` go to the empty word (not in either language).
-/

namespace Pnp.Karp.MaxLeaf

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.DegTree Pnp.Karp.SetCover

/-- The number of leaves (vertices of degree `1`) of the rooted spanning tree `(σ, p)` on
`[0, n)`. -/
def leafCnt (n : ℕ) (σ : List ℕ) (p : ℕ → ℕ) : ℕ :=
  (List.range n).countP fun v => treeDeg σ p v = 1

/-- **MAXIMUM LEAF SPANNING TREE** over `SatSym` (see the module docstring). -/
def MLLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: M => ∃ σ : List ℕ, ∃ p : ℕ → ℕ, σ.Perm (List.range M.length) ∧
      (∀ i, 1 ≤ i → i < σ.length →
        p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0))) ∧
      kr.length ≤ leafCnt M.length σ p
  | [] => False

/-- The graph of the reduction: hub, two pendants, `N` elements, the sets `rs`. -/
def mlG (N : ℕ) (rs : List (List SatSym)) : List (List SatSym) :=
  [] :: [pos] :: [pos] :: (List.replicate N [] ++ rs.map fun r => pos :: zero :: zero :: r)

/-- The MAXIMUM LEAF SPANNING TREE instance of the SET COVER instance `x`. -/
def mlT (x : List SatSym) : List SatSym :=
  match clauses x with
  | u :: kr :: rs =>
      (List.replicate (u.length + rs.length + 2 - kr.length) zero :: mlG u.length rs).flatMap
        (· ++ [sep])
  | _ => []

end Pnp.Karp.MaxLeaf
