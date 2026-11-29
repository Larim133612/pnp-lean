import Pnp.Karp.CliqueRed

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: the language and the reduction instance

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = kr :: rows`:

* the length of the first row is the bound `K` (unary);
* the remaining rows form the *biadjacency matrix* of a bipartite graph: the left vertices are
  the row indices `a < |rows|`, the right vertices are the column indices `b`, and `a — b` is an
  edge iff the entry `(rows.getD a []).getD b zero` is `pos`.

`BCLang w` holds iff there are `K` left vertices `A` and `K` right vertices `B` such that every
`a ∈ A` is adjacent to every `b ∈ B`, i.e. the bipartite graph contains `K_{K,K}` (Garey–Johnson
GT24; for `K ≥ 1` the two parts of a complete bipartite subgraph lie on different sides of the
bipartition, so this is the same as GJ's formulation with disjoint `V₁, V₂ ⊆ V`).  A word without
any row is not in the language.

## The reduction (from CLIQUE, Johnson)

For a CLIQUE word `kr :: rows` (`k = |kr|`, `n = |rows|`, edge `{i, j}` iff the entries `(i, j)` and
`(j, i)` are both `pos`), if `n < k` the output is a fixed no-instance.  Otherwise, with
`c = k (k - 1) / 2`, `K = max (n - k) c`, `P = K - (n - k)`, `Q = K - c`:

* left vertices: the `n` graph vertices and `P` dummies (`u < n + P`);
* right vertices: one column `i * n + j` for every pair `i, j < n` (*edge columns*: `i < j` and
  `{i, j}` an edge; the other pair columns are isolated) and `Q` dummy columns `n² + t`;
* `u — (i * n + j)` iff `i < j`, `{i, j}` is an edge and `u ∉ {i, j}`; every left vertex is
  adjacent to every dummy column.

A `k`-clique `S` gives `A` = the `n - k` vertices outside `S` plus all `P` dummies and `B` = the `c`
edge columns of `S` plus all `Q` dummy columns.  Conversely the edge columns of `B` (at least
`K - Q = c` of them) are edges inside `S = [0, n) \ A`, and `|S| ≤ k` since `A` has at most `P`
dummies; so `S` has `k` vertices, all pairwise adjacent (for `k ≤ 1` a clique exists anyway).
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- **BALANCED COMPLETE BIPARTITE SUBGRAPH** over `SatSym` (see the module docstring). -/
def BCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: rows => ∃ A B : Finset ℕ, A.card = kr.length ∧ B.card = kr.length ∧
      (∀ a ∈ A, a < rows.length) ∧ ∀ a ∈ A, ∀ b ∈ B, (rows.getD a []).getD b zero = pos

/-- `{i, j}` is an edge of the CLIQUE matrix `rows`. -/
def edge (rows : List (List SatSym)) (i j : ℕ) : Prop :=
  (rows.getD i []).getD j zero = pos ∧ (rows.getD j []).getD i zero = pos

instance (rows : List (List SatSym)) (i j : ℕ) : Decidable (edge rows i j) := by
  unfold edge; infer_instance

/-- The left row `u` of the instance: the `n²` pair columns, then `Q` dummy columns. -/
def bcRow (rows : List (List SatSym)) (Q u : ℕ) : List SatSym :=
  (List.range rows.length).flatMap (fun i => (List.range rows.length).map (fun j =>
    if i < j ∧ edge rows i j ∧ u ≠ i ∧ u ≠ j then pos else zero)) ++ List.replicate Q pos

/-- The bound `K = max (n - k) (k (k - 1) / 2)`. -/
def bcK (n k : ℕ) : ℕ := max (n - k) (k * (k - 1) / 2)

/-- The instance word for `k ≤ n`. -/
def BCW (k : ℕ) (rows : List (List SatSym)) : List SatSym :=
  (List.replicate (bcK rows.length k) zero ::
    (List.range (rows.length + (bcK rows.length k - (rows.length - k)))).map
      (bcRow rows (bcK rows.length k - k * (k - 1) / 2))).flatMap (· ++ [sep])

/-- The generic transformer on CLIQUE words `kr :: rows`. -/
def bcT (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => if rows.length < kr.length then [zero, sep] else BCW kr.length rows

/-- The **BALANCED COMPLETE BIPARTITE SUBGRAPH** instance of the formula `w`. -/
def BCI (w : List SatSym) : List SatSym := bcT (G w)

end Pnp.Karp.BalBip
