import Pnp.Karp.Ham

/-!
# HITTING STRING: the language and the reduction instance

Garey–Johnson SR12 (Fagin).  *Instance:* a finite set `A` of strings over `{0, 1, *}`, all of the
same length `n`.  *Question:* is there a string `x ∈ {0, 1}ⁿ` such that for each `a ∈ A` there
is some `i`, `1 ≤ i ≤ n`, with `aᵢ = xᵢ`?

## Encoding of instances

Rows `clauses w = hr :: A`: `n = |hr|`, and every row of `A` is a string of length `n` over the
symbols `pos` (`1`), `neg` (`0`) and `zero` (`*`) (`sep` never occurs in a row).  `HSLang w` asks
that all rows of `A` have length `n` and for some `x : ℕ → Bool` every row has a position `i < n`
with `pos` and `x i = true`, or `neg` and `x i = false` (`hits`).

## The reduction (from SAT)

A clause is a hitting-string row: positive literal `x_j` ↦ `1` at position `j`, negative ↦ `0`,
absent ↦ `*`.  For a dense CNF word `w` with `L = NV w` (every clause is shorter than `L`), `HSI w`
has `n = L` and the rows `c ++ *^(L - |c|)`; `x` hits every row iff the assignment `x` satisfies
every clause.
-/

namespace Pnp.Karp.HitStr

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- `x` hits the string `a` at a position `< n`. -/
def hits (n : ℕ) (x : ℕ → Bool) (a : List SatSym) : Prop :=
  ∃ i < n, (a.getD i zero = pos ∧ x i = true) ∨ (a.getD i zero = neg ∧ x i = false)

/-- **HITTING STRING** over `SatSym` (see the module docstring). -/
def HSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | hr :: A => (∀ a ∈ A, a.length = hr.length) ∧ ∃ x : ℕ → Bool, ∀ a ∈ A, hits hr.length x a

/-- The **HITTING STRING** instance of the formula `w`. -/
def HSI (w : List SatSym) : List SatSym :=
  (List.replicate (NV w) zero ::
    (clauses w).map fun c => c ++ List.replicate (NV w - c.length) zero).flatMap (· ++ [sep])

end Pnp.Karp.HitStr
