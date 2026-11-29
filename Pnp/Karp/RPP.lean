import Pnp.Karp.Ham

/-!
# RURAL POSTMAN (unit lengths): the language and the reduction instance

Garey–Johnson ND27.  *Instance:* a graph `G = (V, E)`, a length `l(e)` for every edge, a subset
`E' ⊆ E` and a bound `B`.  *Question:* is there a circuit (closed walk) in `G` that includes
each edge of `E'` and has total length at most `B`?  Here every length is `1` (the problem
remains NP-complete; the reduction below only uses unit lengths), so the length of a closed walk
is its number of steps.

## Encoding of instances

Rows `clauses w = br :: M`: `B = |br|`, and `M` is a matrix on `n = |M|` vertices; for `u ≠ v`,
`{u, v}` is an edge iff entry `(u, v)` or `(v, u)` is `pos` or `neg`, and a required edge
(`∈ E'`) iff one of them is `pos`.  A closed walk is a non-empty list `σ` of vertices `< n`,
`L = |σ|`, whose steps `σ_i → σ_{(i+1) % L}` are edges (in particular `σ_i ≠ σ_{(i+1) % L}`); it
includes the edge `{u, v}` if some step is `(u, v)` or `(v, u)`.

## The reduction (from HAMILTONIAN CYCLE)

For a graph `w` (`Pnp/Karp/Ham.lean`) on `N = |clauses w|` vertices: `2N` vertices, the required
edges `{2v, 2v+1}` (`v < N`), the optional edges `{2u+e, 2v+f}` for `u ≠ v` adjacent in `w`
(`Ham.adjU`: entry `(u, v)` or `(v, u)` of `w` is `pos`), and `B = 2N` if `N ≥ 3`, `B = 0` otherwise.  A Hamiltonian cycle `σ` gives the
walk `2σ_0, 2σ_0+1, 2σ_1, 2σ_1+1, …` of length `2N`.  Conversely a walk covering the `N`
required edges has at least `N` steps inside the pairs and, if `N ≥ 2`, at least `N` steps
between different pairs, so length `≤ 2N` forces each pair to be visited exactly once, in the
order of a Hamiltonian cycle.
-/

namespace Pnp.Karp.RPP

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- The entry `(i, j)` of `M`. -/
def ent (M : List (List SatSym)) (i j : ℕ) : SatSym := (M.getD i []).getD j zero

/-- `{u, v}` is an edge of `M`. -/
def isEdge (M : List (List SatSym)) (u v : ℕ) : Prop :=
  u ≠ v ∧ (ent M u v = pos ∨ ent M u v = neg ∨ ent M v u = pos ∨ ent M v u = neg)

/-- `{u, v}` is a required edge of `M`. -/
def isReq (M : List (List SatSym)) (u v : ℕ) : Prop := u ≠ v ∧ (ent M u v = pos ∨ ent M v u = pos)

/-- **RURAL POSTMAN** (unit lengths) over `SatSym` (see the module docstring). -/
def RPPLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | br :: M => ∃ σ : List ℕ, σ ≠ [] ∧ σ.length ≤ br.length ∧ (∀ x ∈ σ, x < M.length) ∧
      (∀ i < σ.length, isEdge M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0)) ∧
      ∀ u < M.length, ∀ v < M.length, isReq M u v → ∃ i < σ.length,
        (σ.getD i 0 = u ∧ σ.getD ((i + 1) % σ.length) 0 = v) ∨
        (σ.getD i 0 = v ∧ σ.getD ((i + 1) % σ.length) 0 = u)

/-- Row `a` of the reduction matrix (`N` vertices of `w`, `2N` columns). -/
def rRow (w : List SatSym) (a : ℕ) : List SatSym :=
  (List.range (2 * (clauses w).length)).map fun b =>
    if a / 2 = b / 2 then (if a = b then zero else pos)
    else if Ham.ent w (a / 2) (b / 2) = pos ∨ Ham.ent w (b / 2) (a / 2) = pos then neg else zero

/-- The **RURAL POSTMAN** instance of the graph `w`. -/
def RPPI (w : List SatSym) : List SatSym :=
  ((if 3 ≤ (clauses w).length then List.replicate (2 * (clauses w).length) zero else []) ::
    (List.range (2 * (clauses w).length)).map (rRow w)).flatMap (· ++ [sep])

end Pnp.Karp.RPP
