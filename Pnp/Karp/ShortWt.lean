import Pnp.Karp.Partition

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH: the language and the reduction instance

Garey–Johnson ND30.  *Instance:* a graph `G = (V, E)`, a length `l(e) ∈ ℕ` and a weight
`w(e) ∈ ℕ` for each edge, vertices `s, t ∈ V` and positive integers `K, W`.  *Question:* is
there a simple path in `G` from `s` to `t` with total length at most `K` and total weight at
most `W`?  (Numbers are written in binary; with unary numbers the problem is in P.)

## Encoding of instances

An instance is a word `w` over `SatSym`, read as its rows `clauses w = kr :: wr :: sr :: tr :: E`:
`K = bv kr`, `W = bv wr` (binary, least significant bit first, as for SUBSET SUM), `s = |sr|`,
`t = |tr|` (unary: row lengths).  The remaining rows `E` are read in groups of four: edge `e`
(for `e < |E| / 4`) has the endpoints `|E[4e]|` and `|E[4e+1]|` (unary), the length
`bv E[4e+2]` and the weight `bv E[4e+3]` (binary); a trailing incomplete group is ignored.

`SWLang w` asks for a list `σ` of distinct vertices from `s` to `t` and a list `π` of edges
(`|σ| = |π| + 1`) such that edge `π_i` joins `σ_i` and `σ_{i+1}` (in either direction), with
total length `∑ l(π_i) ≤ K` and total weight `∑ w(π_i) ≤ W`.

## The reduction (from PARTITION, M42)

For the PARTITION instance with items `a_0, …, a_{n-1}` (the rows of the word, sum `S`), the
graph has the chain vertices `0, …, n` and one side vertex `n + 1 + i` per item; for item `i`
the three edges are
* `i — i+1` with length `a_i` and weight `0`,
* `i — n+1+i` with length `0` and weight `a_i`,
* `n+1+i — i+1` with length `0` and weight `0`,

`s = 0`, `t = n` and `K = W = ⌊S/2⌋` (the binary row of `S`, `toRow (accRows [] as)` as in M42,
without its lowest bit).  Every path from `0` to `n` crosses each cut `{0, …, i} ∪ {sides < i}`
by one of the first two edges of item `i`, so its length plus its weight is at least `S`; the
items crossed by their first edge then form a half.
-/

namespace Pnp.Karp.ShortWt

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.Partition

/-! ## The language -/

/-- Field `j` (`0`: first endpoint, `1`: second endpoint, `2`: length, `3`: weight) of edge `e`. -/
def eF (E : List (List SatSym)) (e j : ℕ) : List SatSym := E.getD (4 * e + j) []

/-- The number of edges. -/
def nE (E : List (List SatSym)) : ℕ := E.length / 4

/-- The length of edge `e`. -/
def eL (E : List (List SatSym)) (e : ℕ) : ℕ := bv (eF E e 2)

/-- The weight of edge `e`. -/
def eW (E : List (List SatSym)) (e : ℕ) : ℕ := bv (eF E e 3)

/-- Edge `e` joins the vertices `a` and `b` (in either direction). -/
def Joins (E : List (List SatSym)) (e a b : ℕ) : Prop :=
  ((eF E e 0).length = a ∧ (eF E e 1).length = b) ∨
    ((eF E e 0).length = b ∧ (eF E e 1).length = a)

/-- **SHORTEST WEIGHT-CONSTRAINED PATH** over `SatSym` (see the module docstring). -/
def SWLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: wr :: sr :: tr :: E => ∃ σ π : List ℕ, σ.length = π.length + 1 ∧ σ.Nodup ∧
      σ.head? = some sr.length ∧ σ.getLast? = some tr.length ∧ (∀ e ∈ π, e < nE E) ∧
      (∀ i < π.length, Joins E (π.getD i 0) (σ.getD i 0) (σ.getD (i + 1) 0)) ∧
      (π.map (eL E)).sum ≤ bv kr ∧ (π.map (eW E)).sum ≤ bv wr
  | _ => False

/-! ## The reduction instance -/

/-- The unary row of `k`. -/
def zr (k : ℕ) : List SatSym := List.replicate k zero

/-- The edge rows of the items `a_i, a_{i+1}, …` (item `i` first), for `n` items in all. -/
def swE (n : ℕ) : ℕ → List (List SatSym) → List (List SatSym)
  | _, [] => []
  | i, a :: as =>
      [zr i, zr (i + 1), a, [], zr i, zr (n + 1 + i), [], a, zr (n + 1 + i), zr (i + 1), [], []] ++
        swE n (i + 1) as

/-- The bound `K = W = ⌊S/2⌋` (the row of the sum `S` without its lowest bit). -/
def half (as : List (List SatSym)) : List SatSym := (toRow (accRows [] as)).tail

/-- The SHORTEST WEIGHT-CONSTRAINED PATH instance of the PARTITION instance `w`. -/
def SWI (w : List SatSym) : List SatSym :=
  ([half (clauses w), half (clauses w), [], zr (clauses w).length] ++
    swE (clauses w).length 0 (clauses w)).flatMap (· ++ [sep])

end Pnp.Karp.ShortWt
