import Pnp.Karp.Longest

/-!
# DEGREE-CONSTRAINED SPANNING TREE: the language and the reduction instance

Garey–Johnson ND1.  *Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |V|`.
*Question:* is there a spanning tree of `G` in which no vertex has degree larger than `K`?

## Encoding of instances

Rows `kr :: M`, `K = |kr|`, and the graph `M` on `n = |M|` vertices with the adjacency `adjR`
of `Pnp/Karp/Longest.lean` (entry `(u, v)` or `(v, u)` is `pos`).

A spanning tree is given in rooted form: an ordering `σ` of the vertices (a permutation of
`[0, n)`) and a parent map `p` such that every vertex `σᵢ`, `i ≥ 1`, has its parent `p σᵢ` among
the earlier vertices `σ₀, …, σᵢ₋₁` and adjacent to it.  The tree edges are `{σᵢ, p σᵢ}`
(`1 ≤ i < n`): `n - 1` distinct edges connecting every vertex to the root `σ₀`, i.e. a spanning
tree; conversely every spanning tree arises in this way (root it anywhere, list the vertices in
breadth-first order).  The degree of `v` in the tree is `1` (its parent edge, unless `v` is the
root) plus the number of its children `#{i ≥ 1 | p σᵢ = v}` (`treeDeg`).

## The reduction (from HAMILTONIAN PATH, M45)

`dcT x`: the graph `x` with `K = 2`.  A spanning tree of maximum degree `≤ 2` is a Hamiltonian
path, and a Hamiltonian path `σ` is such a tree (`p σᵢ = σᵢ₋₁`).
-/

namespace Pnp.Karp.DegTree

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Longest

/-- The degree of `v` in the rooted spanning tree `(σ, p)`. -/
def treeDeg (σ : List ℕ) (p : ℕ → ℕ) (v : ℕ) : ℕ :=
  (if σ.head? = some v then 0 else 1) +
    (List.range σ.length).countP (fun i => 1 ≤ i ∧ p (σ.getD i 0) = v)

/-- **DEGREE-CONSTRAINED SPANNING TREE** over `SatSym` (see the module docstring). -/
def DCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: M => ∃ σ : List ℕ, ∃ p : ℕ → ℕ, σ.Perm (List.range M.length) ∧
      (∀ i, 1 ≤ i → i < σ.length →
        p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0))) ∧
      ∀ v < M.length, treeDeg σ p v ≤ kr.length
  | [] => False

/-- The DEGREE-CONSTRAINED SPANNING TREE instance of the graph `x`: `K = 2`. -/
def dcT (x : List SatSym) : List SatSym := ([zero, zero] :: clauses x).flatMap (· ++ [sep])

end Pnp.Karp.DegTree
