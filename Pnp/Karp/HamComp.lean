import Pnp.Karp.Ham

/-!
# HAMILTONIAN COMPLETION: the language and the reduction instance

Garey–Johnson GT34.  *Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |V|`.
*Question:* is there a superset `E'` of `E` with `|E' - E| ≤ K` such that `G' = (V, E')` has a
Hamiltonian circuit?

## Encoding of instances

Rows `clauses w = kr :: M`: `K = |kr|`, and `M` is the adjacency matrix on `n = |M|` vertices, read
as for HAMILTONIAN CYCLE (`Pnp/Karp/Ham.lean`): `u — v` iff entry `(u, v)` or `(v, u)` is `pos`
(`adjM`).  `HCLang w` asks that `n ≥ 3` and that some ordering `σ` of the vertices (a permutation
of `[0, n)`) has at most `K` cyclically consecutive pairs `σᵢ, σᵢ₊₁` that are not edges
(`gaps`).  This is GJ's question: for `n ≥ 3` the `n` cyclic pairs of `σ` are distinct, so adding
the non-edges among them (at most `K` new edges) makes `σ` a Hamiltonian circuit; conversely the
added edges of `E' - E` include all non-edges of the circuit of `G'`.

## The reduction (from HAMILTONIAN CYCLE, M40)

`HCI x = sep :: x`: one new empty first row (`K = 0`), the rows of `x` unchanged
(`clauses (sep :: x) = [] :: clauses x`).  A Hamiltonian cycle of `x` is an ordering with no
gaps, and conversely.
-/

namespace Pnp.Karp.HamComp

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- Undirected adjacency in the matrix `M`. -/
def adjM (M : List (List SatSym)) (u v : ℕ) : Prop :=
  (M.getD u []).getD v zero = pos ∨ (M.getD v []).getD u zero = pos

instance (M : List (List SatSym)) (u v : ℕ) : Decidable (adjM M u v) := by
  unfold adjM; infer_instance

/-- The number of cyclically consecutive pairs of `σ` that are not edges of `M`. -/
def gaps (M : List (List SatSym)) (σ : List ℕ) : ℕ :=
  ((List.range σ.length).filter fun i =>
    ¬ adjM M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0)).length

/-- **HAMILTONIAN COMPLETION** over `SatSym` (see the module docstring). -/
def HCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: M => 3 ≤ M.length ∧ ∃ σ : List ℕ, σ.Perm (List.range M.length) ∧ gaps M σ ≤ kr.length

/-- The **HAMILTONIAN COMPLETION** instance of the graph `x`: `K = 0`. -/
def HCI (x : List SatSym) : List SatSym := sep :: x

end Pnp.Karp.HamComp
