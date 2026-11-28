import Pnp.Karp.NumDM

/-!
# Unary NUMERICAL MATCHING WITH TARGET SUMS (strong NP-completeness): language and instance

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items`; the value of a
row is its length.  The items come in consecutive triples of rows `(b_k, x_k, y_k)`: the
targets are `{rows i | i % 3 = 0}`, the sets of NUMERICAL MATCHING WITH TARGET SUMS
(Garey–Johnson SP17) are `X = {i % 3 = 1}`, `Y = {i % 3 = 2}`, each with `m` elements.
`NMTLang w` holds iff there is an assignment `f` of the items to `m` groups (`f i < m`),
injective on each of the three classes — so every group has exactly one target, one element
of `X` and one of `Y` — such that in every group the `X`- and `Y`-element sum to the target.

## The reduction (from unary NUMERICAL 3DM, a generic row transformer)

For a unary NUMERICAL 3DM instance `u` (rows `items ++ [Bv]`) let `N = |u|` (so `N` bounds
every row length).  `nmtT u` keeps the triples of rows: `w ↦ B + N - w`, `x ↦ N + x`,
`y ↦ y`.  Then `(N + x) + y = B + N - w` iff `w + x + y = B` (as `w ≤ N`).
-/

namespace Pnp.Karp.NumTS

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU Pnp.Karp.NumDM

/-- **NUMERICAL MATCHING WITH TARGET SUMS with numbers in unary** over `SatSym` (see the
module docstring): the class of item `i` is `i % 3` (`0`: targets). -/
def NMTLang : Millennium.Language (List SatSym) := fun w =>
  (clauses w).length % 3 = 0 ∧
    ∃ f : ℕ → ℕ, (∀ i < (clauses w).length, f i < (clauses w).length / 3) ∧
      (∀ i < (clauses w).length, ∀ j < (clauses w).length, i % 3 = j % 3 → f i = f j →
        i = j) ∧
      ∀ g < (clauses w).length / 3,
        unSum (clauses w) (fun i => if i % 3 = 0 then (clauses w).length else f i) g =
          unSum (clauses w) (fun i => if i % 3 = 0 then f i else (clauses w).length) g

/-- The transformed row number `i` (value `n`) for the bound `B` and `N`. -/
def nmtR (B N i n : ℕ) : ℕ := if i % 3 = 0 then B + N - n else if i % 3 = 1 then N + n else n

/-- The **unary NUMERICAL MATCHING WITH TARGET SUMS** instance of a unary NUMERICAL 3DM
instance `u`: all rows but the last (the bound `B`), transformed by `nmtR`. -/
def nmtT (u : List SatSym) : List SatSym :=
  (((clauses u).dropLast.zipIdx).map fun p =>
      uRow (nmtR ((clauses u).getLastD []).length u.length p.2 p.1.length)).flatMap
    (· ++ [sep])

/-- The **unary NUMERICAL MATCHING WITH TARGET SUMS** instance of the formula `w`. -/
def NMTI (w : List SatSym) : List SatSym := nmtT (NDI w)

end Pnp.Karp.NumTS
