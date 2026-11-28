import Pnp.Karp.NAE

/-!
# SET SPLITTING: the language and the reduction instance

Garey–Johnson SP4.  *Instance:* a collection `C` of subsets of a finite set `S`.  *Question:* is
there a partition of `S` into two subsets `S₁`, `S₂` such that no subset in `C` is entirely
contained in either `S₁` or `S₂`?

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w`; each row `c` is the characteristic
vector of a subset of `S ⊆ ℕ`: `e ∈ c` iff `c.getD e zero = pos` (other symbols mean "not a
member").  A partition is given by its indicator `χ : ℕ → Bool` (`S₁ = {e | χ e}`), and `c` is
*split* iff it has a member in `S₁` and a member in `S₂`.  `SSLang w` holds iff some `χ` splits
every row.

## The reduction (from NAE-3SAT, M60)

For a dense CNF word `x`, the element `2i` stands for the literal `xᵢ` and `2i + 1` for `¬xᵢ`.
`ssT x` has the rows `dbl c` for the clauses `c` of `x` (`pos` at `i` ↦ member `2i`, `neg` at
`i` ↦ member `2i + 1`), followed by the rows `{2i, 2i + 1}`, `i < |x|` (`pairRow i`).  A split
`χ` gives the assignment `a i = χ (2i)` (the pair rows force `χ (2i + 1) = !a i`), and a clause
has a true and a false literal under `a` iff `dbl c` is split.
-/

namespace Pnp.Karp.SetSplit

open Pnp.CookLevin SatSym Pnp.Karp.NAE

/-- The row `c` is split by `χ`: it has a member in `χ⁻¹ true` and one in `χ⁻¹ false`. -/
def Split (χ : ℕ → Bool) (c : List SatSym) : Prop :=
  (∃ e, c.getD e zero = pos ∧ χ e = true) ∧ (∃ e, c.getD e zero = pos ∧ χ e = false)

/-- **SET SPLITTING** over `SatSym` (see the module docstring). -/
def SSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ χ : ℕ → Bool, ∀ c ∈ clauses w, Split χ c

/-- The two members coding one clause symbol. -/
def dblS : SatSym → List SatSym
  | pos => [pos, zero]
  | neg => [zero, pos]
  | _ => [zero, zero]

/-- The subset of literals of a clause. -/
def dbl (c : List SatSym) : List SatSym := c.flatMap dblS

/-- The subset `{2i, 2i + 1}`. -/
def pairRow (i : ℕ) : List SatSym := List.replicate (2 * i) zero ++ [pos, pos]

/-- The generic transformer on CNF words. -/
def ssT (x : List SatSym) : List SatSym :=
  ((clauses x).map dbl ++ (List.range x.length).map pairRow).flatMap (· ++ [sep])

/-- The **SET SPLITTING** instance of the formula `w`. -/
def SSI (w : List SatSym) : List SatSym := ssT (naeI w)

end Pnp.Karp.SetSplit
