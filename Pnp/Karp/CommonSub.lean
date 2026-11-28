import Pnp.Karp.CliqueRed

/-!
# LARGEST COMMON SUBGRAPH: the language and the reduction instance

Garey–Johnson GT49.  *Instance:* graphs `G₁ = (V₁, E₁)`, `G₂ = (V₂, E₂)` and a positive integer
`K`.  *Question:* are there subsets `E₁' ⊆ E₁`, `E₂' ⊆ E₂` with `|E₁'| = |E₂'| ≥ K` such that the
subgraphs `(V₁, E₁')` and `(V₂, E₂')` are isomorphic?

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = kr :: nr :: rest`.  With `K = |kr|` and
`n = |nr|`, the first `n` rows of `rest` are the adjacency matrix of `G₁` on `V₁ = [0, n)` and the
remaining rows the adjacency matrix of `G₂` on `V₂ = [0, |rest| - n)`; entry `(i, j)` of a matrix
`M` is `(M.getD i []).getD j zero`, and, as for CLIQUE (`Pnp/Karp/Clique.lean`), `{i, j}` is an
edge iff both entries `(i, j)` and `(j, i)` are `pos` (`adj`).

An isomorphism `(V₁, E₁') ≅ (V₂, E₂')` is a bijection `f : V₁ → V₂`, so `|V₂| = n`, i.e.
`|rest| = 2n`.  Given `f`, one may take `E₂' = f(E₁')`, so the question is: is there an injective
`f : [0, n) → [0, n)` and a set `E` of at least `K` pairs `i < j < n` such that each `{i, j} ∈ E` is
an edge of `G₁` and `{f i, f j}` an edge of `G₂`?  This is `CSLang`.

## The reduction (from CLIQUE, M35)

For a CLIQUE instance `kr :: rows` (`k = |kr|`, `n = |rows|`), take `K = k(k-1)/2`, `G₁ = rows`
and `G₂` = the complete graph on the first `min k n` vertices plus isolated vertices (rows
`pos^k` then empty rows, `n` rows in all): `csT`.  For `n ≥ 1`, a common subgraph with
`k(k-1)/2` edges exists iff `G₁` has a `k`-clique.
-/

namespace Pnp.Karp.CommonSub

open Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The entry `(i, j)` of the matrix `M`. -/
def ent (M : List (List SatSym)) (i j : ℕ) : SatSym := (M.getD i []).getD j zero

/-- `{i, j}` is an edge of the graph with adjacency matrix `M`. -/
def adj (M : List (List SatSym)) (i j : ℕ) : Prop := ent M i j = pos ∧ ent M j i = pos

/-- **LARGEST COMMON SUBGRAPH** over `SatSym` (see the module docstring). -/
def CSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: nr :: rest =>
      rest.length = 2 * nr.length ∧
      ∃ f : ℕ → ℕ, (∀ i < nr.length, f i < nr.length) ∧
        (∀ i < nr.length, ∀ j < nr.length, f i = f j → i = j) ∧
        ∃ E : Finset (ℕ × ℕ), kr.length ≤ E.card ∧
          ∀ p ∈ E, p.1 < p.2 ∧ p.2 < nr.length ∧ adj (rest.take nr.length) p.1 p.2 ∧
            adj (rest.drop nr.length) (f p.1) (f p.2)
  | _ => False

/-- The rows of the second graph: `K_{min k n}` plus `n - min k n` isolated vertices. -/
def g2Rows (k n : ℕ) : List (List SatSym) :=
  List.replicate (min k n) (List.replicate k pos) ++ List.replicate (n - min k n) []

/-- The generic transformer on CLIQUE words `kr :: rows`. -/
def csT (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows =>
      (List.replicate (kr.length * (kr.length - 1) / 2) zero ::
        List.replicate rows.length zero :: (rows ++ g2Rows kr.length rows.length)).flatMap
        (· ++ [sep])

/-- The **LARGEST COMMON SUBGRAPH** instance of the formula `w`. -/
def CSI (w : List SatSym) : List SatSym := csT (G w)

end Pnp.Karp.CommonSub
