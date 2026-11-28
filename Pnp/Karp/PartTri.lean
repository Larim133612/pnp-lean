import Pnp.Karp.ThreeDM

/-!
# PARTITION INTO TRIANGLES: the language and the reduction instance

## Encoding of instances

A word `w` over `SatSym` is read as its rows `rows = clauses w`, an adjacency matrix on the
vertices `[0, n)`, `n = |rows|`: vertices `a ≠ b` are adjacent iff the entry `(a, b)` or
`(b, a)` is `pos` (rows may be shorter than `n`; missing entries are `zero`).

`PTLang w` holds iff the vertices can be partitioned into triangles: there is a class map `c`
such that every class (restricted to `[0, n)`) has exactly `3` vertices and any two different
vertices of the same class are adjacent (Garey–Johnson GT11).

## The reduction (from X3C, Garey–Johnson's gadget)

For X3C data with ground set `[0, N)` and triple rows `rs` (row `r_i` of length `N` with three
`pos`), the graph has the element vertices `0, …, N - 1` (empty rows) and, for every triple
`r_i = {e₀, e₁, e₂}` (in increasing order), nine vertices `g + k`, `g = N + 9 i`, `k < 9`:

* corner `c < 3`: `g + 3c`, `g + 3c + 1` adjacent to each other and to `e_c`, and both adjacent
  to `g + 3c + 2`;
* the central triangle `{g + 2, g + 5, g + 8}`.

Each gadget is covered either by `{e_c, g+3c, g+3c+1}` (`c < 3`) and `{g+2, g+5, g+8}` (triple
chosen) or by `{g+3c, g+3c+1, g+3c+2}` (`c < 3`, triple not chosen); so partitions into
triangles correspond to exact covers.  Row `g + 3c` keeps only the `c`-th `pos` of `r_i`
(`selP c r_i`), followed by zeros; the other edges are written in the row of their larger end.
-/

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

/-- The entry `(a, b)` of the matrix `rows`. -/
def ent (rows : List (List SatSym)) (a b : ℕ) : SatSym := (rows.getD a []).getD b zero

/-- Adjacency in the graph of `rows` (either orientation). -/
def Adj (rows : List (List SatSym)) (a b : ℕ) : Prop := ent rows a b = pos ∨ ent rows b a = pos

/-- **PARTITION INTO TRIANGLES** over `SatSym` (see the module docstring). -/
def PTLang : Millennium.Language (List SatSym) := fun w =>
  ∃ c : ℕ → ℕ,
    (∀ i < (clauses w).length,
      ((List.range (clauses w).length).filter (fun j => c j = c i)).length = 3) ∧
    ∀ i < (clauses w).length, ∀ j < (clauses w).length, i ≠ j → c i = c j →
      Adj (clauses w) i j

/-- Keep only the `c`-th `pos` (counting from `0`) of a row; every other symbol becomes `zero`. -/
def selP : ℕ → List SatSym → List SatSym
  | _, [] => []
  | 0, pos :: r => pos :: r.map (fun _ => zero)
  | c + 1, pos :: r => zero :: selP c r
  | c, _ :: r => zero :: selP c r

/-- `n` zeros. -/
def zr (n : ℕ) : List SatSym := List.replicate n zero

/-- The nine rows of the gadget of triple `i` (row `r`), ground set size `N`. -/
def gad (N i : ℕ) (r : List SatSym) : List (List SatSym) :=
  [selP 0 r ++ zr (9 * i), selP 0 r ++ zr (9 * i) ++ [pos], zr (N + 9 * i) ++ [pos, pos],
   selP 1 r ++ zr (9 * i + 3), selP 1 r ++ zr (9 * i + 3) ++ [pos],
   zr (N + 9 * i) ++ [zero, zero, pos, pos, pos],
   selP 2 r ++ zr (9 * i + 6), selP 2 r ++ zr (9 * i + 6) ++ [pos],
   zr (N + 9 * i) ++ [zero, zero, pos, zero, zero, pos, pos, pos]]

/-- The matrix rows of the instance: `N` empty element rows, then the gadgets. -/
def ptRows (N : ℕ) (rs : List (List SatSym)) : List (List SatSym) :=
  List.replicate N [] ++ (List.range rs.length).flatMap (fun i => gad N i (rs.getD i []))

/-- The **PARTITION INTO TRIANGLES** instance of the X3C data `(N, rs)`. -/
def PTW (N : ℕ) (rs : List (List SatSym)) : List SatSym :=
  (ptRows N rs).flatMap (· ++ [sep])

/-- The generic transformer on X3C words `u :: rs` (ground set size `|u|`). -/
def ptT (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | u :: rs => PTW u.length rs

/-- The **PARTITION INTO TRIANGLES** instance of the formula `w`
(`= PTW (3 * qB w) (triRows w)`). -/
def PTI (w : List SatSym) : List SatSym := ptT (X3I w)

end Pnp.Karp.PartTri
