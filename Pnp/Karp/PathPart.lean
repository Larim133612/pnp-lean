import Pnp.Karp.PartTri

/-!
# PARTITION INTO PATHS OF LENGTH 2: the language and the reduction instance

## Encoding of instances

As for PARTITION INTO TRIANGLES (`Pnp/Karp/PartTri.lean`), a word `w` over `SatSym` is read as
its rows `rows = clauses w`, an adjacency matrix on the vertices `[0, n)`, `n = |rows|`
(`PartTri.Adj`: `a ≠ b` adjacent iff entry `(a, b)` or `(b, a)` is `pos`).

`PPLang w` holds iff the vertices can be partitioned into sets `V₁, …, V_q` of exactly `3`
vertices such that each `G[V_i]` contains at least two of its three possible edges
(Garey–Johnson GT13), i.e. a path of length 2.  For a `3`-set this is the same as having a
*centre* adjacent to the two other vertices; this is how `PPLang` states it, with a class map
`c` as in `PTLang`.

## The reduction (from X3C)

For X3C data with ground set `[0, N)` and triple rows `rs` (row `r_i` of length `N` with three
`pos`), the graph has the element vertices `0, …, N - 1` (empty rows) and, for every triple
`r_i = {e₀, e₁, e₂}` (in increasing order), nine vertices `g + k`, `g = N + 9 i`, `k < 9`:

* corner `k < 3`: the *port* `g + 3k` adjacent to `e_k`, the *leaf* `g + 3k + 1` and the *core*
  `g + 3k + 2`, both adjacent to the port only (inside the gadget);
* the core path `g + 2 — g + 5 — g + 8`.

A leaf has the single neighbour its port, so the leaf is always in the class of its port.
Hence each gadget is covered either by `{e_k, g+3k, g+3k+1}` (`k < 3`) and the core path
`{g+2, g+5, g+8}` (triple chosen) or by `{g+3k+1, g+3k, g+3k+2}` (`k < 3`, triple not chosen):
the cores that are not with their ports must form classes among themselves, so there are `0` or
`3` of them.  Row `g + 3k` keeps only the `k`-th `pos` of `r_i` (`selP k r_i`); every other edge
is written in the row of its larger end.
-/

namespace Pnp.Karp.PathPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.PartTri

/-- **PARTITION INTO PATHS OF LENGTH 2** over `SatSym` (see the module docstring): every class
of `c` (restricted to `[0, n)`) has exactly `3` vertices and contains a centre adjacent to every
other vertex of the class. -/
def PPLang : Millennium.Language (List SatSym) := fun w =>
  ∃ c : ℕ → ℕ,
    (∀ i < (clauses w).length,
      ((List.range (clauses w).length).filter (fun j => c j = c i)).length = 3) ∧
    ∀ i < (clauses w).length, ∃ j < (clauses w).length, c j = c i ∧
      ∀ k < (clauses w).length, c k = c i → k ≠ j → Adj (clauses w) j k

/-- The nine rows of the gadget of triple `i` (row `r`), ground set size `N`. -/
def gad (N i : ℕ) (r : List SatSym) : List (List SatSym) :=
  [selP 0 r ++ zr (9 * i), zr (N + 9 * i) ++ [pos], zr (N + 9 * i) ++ [pos],
   selP 1 r ++ zr (9 * i + 3), zr (N + 9 * i + 3) ++ [pos],
   zr (N + 9 * i) ++ [zero, zero, pos, pos],
   selP 2 r ++ zr (9 * i + 6), zr (N + 9 * i + 6) ++ [pos],
   zr (N + 9 * i) ++ [zero, zero, zero, zero, zero, pos, pos]]

/-- The matrix rows of the instance: `N` empty element rows, then the gadgets. -/
def ppRows (N : ℕ) (rs : List (List SatSym)) : List (List SatSym) :=
  List.replicate N [] ++ (List.range rs.length).flatMap (fun i => gad N i (rs.getD i []))

/-- The **PARTITION INTO PATHS OF LENGTH 2** instance of the X3C data `(N, rs)`. -/
def PPW (N : ℕ) (rs : List (List SatSym)) : List SatSym :=
  (ppRows N rs).flatMap (· ++ [sep])

/-- The generic transformer on X3C words `u :: rs` (ground set size `|u|`). -/
def ppT (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | u :: rs => PPW u.length rs

/-- The **PARTITION INTO PATHS OF LENGTH 2** instance of the formula `w`
(`= PPW (3 * qB w) (triRows w)`). -/
def PPI (w : List SatSym) : List SatSym := ppT (X3I w)

end Pnp.Karp.PathPart
