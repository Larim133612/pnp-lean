import Pnp.Karp.ColorRed

/-!
# DOMATIC NUMBER: the language and the reduction instance

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = kr :: M`: the length of the first row
is the bound `K` (unary), and the rows `M` are an adjacency matrix on the vertices `[0, n)`,
`n = |M|`: vertices `a`, `b` are adjacent iff the entry `(a, b)` or `(b, a)` is `pos` (`Adj`).

`DomLang w` holds iff the vertices can be partitioned into `K` dominating sets: there is a map
`d : ℕ → ℕ` with `d v < K` for `v < n` such that every vertex `v < n` and every class `i < K`
have some `u < n` with `d u = i` and `u = v` or `u` adjacent to `v`.  This is the same as
"domatic number `≥ K`" (Garey–Johnson GT3; surplus dominating sets can be merged into one).  A
word without any row is not in the language.

## The reduction (from 3-COLORING)

For a 3-COLORING word `x` (`ColLang`: any `pos` entry `(i, j)` forces different colours, on the
vertices `ℕ`), let `R = clauses x`, `m` the maximum of `|R|` and all row lengths (no `pos` entry
lies outside `[0, m)²`) and `M = m + 3`.  Add a triangle `T = {m, m + 1, m + 2}`; the *edges* `E i j`
are the `pos` entries of `R` and the three pairs `(m, m+1), (m+1, m+2), (m, m+2)`.  The graph
`H` has `M + M²` vertices:

* the vertices `v < M` form a clique;
* for every pair `i, j < M` a *pair vertex* `M + i * M + j`: adjacent to `i` and `j` if `E i j`,
  and to the triangle `m, m+1, m+2` otherwise.

`K = 3`.  The closed neighbourhood of the pair vertex of an edge `(i, j)` is
`{x, i, j}`, so three dominating classes force `i ≠ j` in different classes (a colouring).
Conversely a colouring `c` (with `c (m + k) = k`) gives the classes `d v = c v` (`v < M`), the
third colour on the pair vertex of an edge, and `0` on the other pair vertices.  Each edge is
written in the row of its larger end.
-/

namespace Pnp.Karp.Domatic

open Pnp.CookLevin SatSym

/-- The entry `(a, b)` of the matrix `rows`. -/
def ent (rows : List (List SatSym)) (a b : ℕ) : SatSym := (rows.getD a []).getD b zero

/-- Adjacency in the graph of `rows` (either orientation). -/
def Adj (rows : List (List SatSym)) (a b : ℕ) : Prop := ent rows a b = pos ∨ ent rows b a = pos

/-- **DOMATIC NUMBER** over `SatSym` (see the module docstring). -/
def DomLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: M => ∃ d : ℕ → ℕ, (∀ v < M.length, d v < kr.length) ∧
      ∀ v < M.length, ∀ i < kr.length, ∃ u < M.length, d u = i ∧ (u = v ∨ Adj M u v)

/-- The vertex bound `m`: the maximum of the number of rows and all row lengths. -/
def dmM (R : List (List SatSym)) : ℕ := (R.map List.length).foldr max R.length

/-- The edges of the 3-COLORING matrix `R` plus the triangle on `m, m+1, m+2`. -/
def dmE (R : List (List SatSym)) (i j : ℕ) : Prop :=
  (i < dmM R ∧ j < dmM R ∧ ent R i j = pos) ∨
  (i = dmM R ∧ j = dmM R + 1) ∨ (i = dmM R + 1 ∧ j = dmM R + 2) ∨ (i = dmM R ∧ j = dmM R + 2)

instance (R : List (List SatSym)) (i j : ℕ) : Decidable (dmE R i j) := by
  unfold dmE; infer_instance

/-- The row of the pair vertex of `(i, j)`. -/
def pairRow (R : List (List SatSym)) (i j : ℕ) : List SatSym :=
  (List.range (dmM R + 3)).map (fun u =>
    if (dmE R i j ∧ (u = i ∨ u = j)) ∨ (¬ dmE R i j ∧ dmM R ≤ u) then pos else zero)

/-- The matrix rows of `H`: the clique rows, then the pair rows (`M + i * M + j`). -/
def dmRows (R : List (List SatSym)) : List (List SatSym) :=
  (List.range (dmM R + 3)).map (fun v => List.replicate v pos) ++
    (List.range (dmM R + 3)).flatMap (fun i => (List.range (dmM R + 3)).map (pairRow R i))

/-- The generic transformer on 3-COLORING words. -/
def dmT (x : List SatSym) : List SatSym :=
  ([zero, zero, zero] :: dmRows (clauses x)).flatMap (· ++ [sep])

/-- The **DOMATIC NUMBER** instance of the formula `w`. -/
def DMI (w : List SatSym) : List SatSym := dmT (Color.G w)

end Pnp.Karp.Domatic
