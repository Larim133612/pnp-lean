import Pnp.Karp.ThreeDM

/-!
# MINIMUM TEST COLLECTION: the language and the reduction instance

Garey–Johnson SP6.  *Instance:* a finite set `A` of "possible diagnoses", a collection `C` of
subsets of `A` ("binary tests") and a positive integer `J ≤ |C|`.  *Question:* is there a
subcollection `C' ⊆ C` with `|C'| ≤ J` such that for every pair `a ≠ a'` of elements of `A`
some test `c ∈ C'` contains exactly one of `a`, `a'`?

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w`.  A row `r` stands for the set of
positions `p` with `r.getD p zero = pos` (positions beyond the end of `r` are not in the set).
The first row `u` is a header giving the ground set `A = [0, |u|)` by its length; the second
row `kr` gives the budget `J = |kr|` (unary); the other rows `rs` are the tests.

`TCLang w` holds iff some set `S` of at most `J` test indices separates every pair of distinct
`p, p' < |u|`.  (The side condition `J ≤ |C|` of Garey–Johnson is irrelevant: a budget above
`|C|` allows the same subcollections as the budget `|C|`.)

## The reduction (from 3-DIMENSIONAL MATCHING, Garey–Johnson)

From the 3DM instance `DMI w` of M46 (block length `q = qB w`, the triple rows `triRows w`,
each of length `3 q`, coordinates `W = [0,q)`, `X = [q,2q)`, `Y = [2q,3q)`), add three new
elements `w₀ = 3q`, `x₀ = 3q + 1`, `y₀ = 3q + 2` and two new tests `tA q = W ∪ {w₀}`,
`tB q = X ∪ {x₀}`; the budget is `J = q + 2`.

`w₀, y₀` are separated only by `tA`, and `x₀, y₀` only by `tB`, so both are chosen and at most
`q` triples remain; an element `p ∈ W` is separated from `w₀` only by a triple containing it,
and every triple contains one element of `W` (likewise `X`, `Y`), so the remaining triples are
exactly `q` triples forming a perfect matching.  Conversely a matching and `tA, tB` separate
all pairs.
-/

namespace Pnp.Karp.TestColl

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

/-- **MINIMUM TEST COLLECTION** over `SatSym` (see the module docstring). -/
def TCLang : Millennium.Language (List SatSym) := fun w =>
  ∃ u kr rs, clauses w = u :: kr :: rs ∧
    ∃ S : Finset ℕ, S.card ≤ kr.length ∧ (∀ i ∈ S, i < rs.length) ∧
      ∀ p < u.length, ∀ p' < u.length, p ≠ p' →
        ∃ i ∈ S, ¬((rs.getD i []).getD p zero = pos ↔ (rs.getD i []).getD p' zero = pos)

/-- The new test `W ∪ {w₀}`. -/
def tA (q : ℕ) : List SatSym :=
  List.replicate q pos ++ List.replicate (2 * q) zero ++ [pos]

/-- The new test `X ∪ {x₀}`. -/
def tB (q : ℕ) : List SatSym :=
  List.replicate q zero ++ List.replicate q pos ++ List.replicate q zero ++ [zero, pos]

/-- The **MINIMUM TEST COLLECTION** instance of the formula `w`: header `zero^(3q+3)`, budget
`zero^(q+2)`, the tests `tA q`, `tB q` and the triple rows of the 3DM instance. -/
def TCI (w : List SatSym) : List SatSym :=
  (List.replicate (3 * qB w + 3) zero :: List.replicate (qB w + 2) zero :: tA (qB w) ::
    tB (qB w) :: triRows w).flatMap (· ++ [sep])

end Pnp.Karp.TestColl
