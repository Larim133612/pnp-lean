import Pnp.Karp.CliqueRed

/-!
# SUBGRAPH ISOMORPHISM: the language and the reduction instance

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = hr :: rest`.  With `h = |hr|`, the first
`h` rows of `rest` are the adjacency matrix of the pattern graph `H` on `[0, h)`, the remaining
rows the adjacency matrix of the host graph `G` on `[0, n)`; entry `(i, j)` of a matrix `M` is
`(M.getD i []).getD j zero`, and `pos` means "edge `i → j`".

`SILang w` holds iff `G` has a subgraph isomorphic to `H`: there is an injective map
`f : [0, h) → [0, n)` sending every edge `(i, j)`, `i ≠ j`, of `H` to an edge `(f i, f j)` of `G`
(Garey–Johnson GT48; for symmetric matrices this is the undirected problem).

## The reduction (from CLIQUE, M35)

For a CLIQUE instance `kr :: rows`, the pattern is the complete graph on `k = |kr|` vertices
(rows `pos^k`) and the host graph is `rows`: `siT x = (zero^k :: (pos^k)^k ++ rows)` (rows
followed by `sep`).  A `k`-clique is exactly an injective image of the complete pattern.
-/

namespace Pnp.Karp.SubIso

open Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The entry `(i, j)` of the matrix `M`. -/
def ent (M : List (List SatSym)) (i j : ℕ) : SatSym := (M.getD i []).getD j zero

/-- **SUBGRAPH ISOMORPHISM** over `SatSym` (see the module docstring). -/
def SILang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | hr :: rest =>
      ∃ f : ℕ → ℕ, (∀ i < hr.length, f i < (rest.drop hr.length).length) ∧
        (∀ i < hr.length, ∀ j < hr.length, f i = f j → i = j) ∧
        ∀ i < hr.length, ∀ j < hr.length, i ≠ j → ent (rest.take hr.length) i j = pos →
          ent (rest.drop hr.length) (f i) (f j) = pos

/-- The generic transformer on CLIQUE words `kr :: rows`. -/
def siT (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows =>
      (List.replicate kr.length zero :: List.replicate kr.length (List.replicate kr.length pos) ++
        rows).flatMap (· ++ [sep])

/-- The **SUBGRAPH ISOMORPHISM** instance of the formula `w`. -/
def SII (w : List SatSym) : List SatSym := siT (G w)

end Pnp.Karp.SubIso
