import Pnp.Karp.Clique

/-!
# PARTIALLY ORDERED KNAPSACK (unary): the language and the reduction instance

Garey–Johnson MP12.  *Instance:* a finite set `U`, a partial order `<` on `U`, for each `u ∈ U`
a size `s(u)` and a value `v(u)`, positive integers `B` and `K`.  *Question:* is there a subset
`U' ⊆ U` such that `u ∈ U'` and `u' < u` imply `u' ∈ U'`, `Σ_{u ∈ U'} s(u) ≤ B` and
`Σ_{u ∈ U'} v(u) ≥ K`?  All numbers are written in **unary**, so NP-completeness of this
language is NP-completeness in the strong sense.

## Encoding of instances

Rows `clauses w = br :: kr :: items`: `B = |br|`, `K = |kr|`, `N = |items| / 3` items, and item
`u < N` is described by the rows `items[3u]` (size = its length), `items[3u+1]` (value = its
length) and `items[3u+2]` (predecessors: `u' < u` iff entry `u'` is `pos`).  The relation is not
required to be a partial order: for an arbitrary relation the question is the same as for its
reflexive–transitive closure, and the reduction below produces a partial order (of height one).

## The reduction (from CLIQUE, M35)

For a CLIQUE word `kr :: rows`, `n = |rows|`, `J = |kr|`: `B = J`, `K = J(J+1)/2`, and `n + n²`
items: vertex `i < n` of size `1`, value `1`, no predecessors; the pair item `n + p`, `p < n²`,
`(u, v) = (p / n, p % n)`, of size `0`, value `1` if `u < v` and both entries `(u, v)`, `(v, u)`
are `pos` (an edge, as for CLIQUE) and `0` otherwise, with predecessors `u` and `v`.  A set
`U'` with `m ≤ J` vertices has value at most `m + m(m-1)/2`, so value `≥ J(J+1)/2` forces
`m = J` and all `J(J-1)/2` pairs of its vertices to be edges; conversely a `J`-subset of a
clique together with its pair items is a solution.
-/

namespace Pnp.Karp.POKnap

open Pnp.CookLevin SatSym

/-- The rows `items[3u + t]`. -/
def itm (items : List (List SatSym)) (u t : ℕ) : List SatSym := items.getD (3 * u + t) []

/-- **PARTIALLY ORDERED KNAPSACK** (unary) over `SatSym` (see the module docstring). -/
def POKLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | br :: kr :: items => ∃ U : Finset ℕ, (∀ u ∈ U, u < items.length / 3) ∧
      (∀ u ∈ U, ∀ u' < items.length / 3, (itm items u 2).getD u' zero = pos → u' ∈ U) ∧
      U.sum (fun u => (itm items u 0).length) ≤ br.length ∧
      kr.length ≤ U.sum (fun u => (itm items u 1).length)
  | _ => False

/-- The entry `(i, j)` of `rows`. -/
def ent (rows : List (List SatSym)) (i j : ℕ) : SatSym := (rows.getD i []).getD j zero

/-- The pair `(u, v) = (p / n, p % n)` is an edge `u < v` of the CLIQUE graph `rows`. -/
def isE (rows : List (List SatSym)) (p : ℕ) : Prop :=
  p / rows.length < p % rows.length ∧ ent rows (p / rows.length) (p % rows.length) = pos ∧
    ent rows (p % rows.length) (p / rows.length) = pos

instance (rows : List (List SatSym)) (p : ℕ) : Decidable (isE rows p) := by
  unfold isE; infer_instance

/-- The row (of length `n`) with `pos` exactly at the columns `i` and `j`. -/
def tRow (n i j : ℕ) : List SatSym := (List.range n).map fun k => if k = i ∨ k = j then pos else zero

/-- The three rows of the pair item `n + p`. -/
def pairItem (rows : List (List SatSym)) (p : ℕ) : List (List SatSym) :=
  [[], if isE rows p then [zero] else [],
    tRow rows.length (p / rows.length) (p % rows.length)]

/-- The item rows of the reduction. -/
def pkItems (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).flatMap (fun _ => [[zero], [zero], []]) ++
    (List.range (rows.length * rows.length)).flatMap (pairItem rows)

/-- The **PARTIALLY ORDERED KNAPSACK** instance of the CLIQUE word `x`. -/
def POKI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate kr.length zero ::
      List.replicate (kr.length * (kr.length + 1) / 2) zero :: pkItems rows).flatMap (· ++ [sep])

end Pnp.Karp.POKnap
