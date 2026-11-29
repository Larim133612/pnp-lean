import Pnp.Karp.OneInThree

/-!
# MONOTONE ONE-IN-THREE 3SAT: the language and the reduction instance

Garey–Johnson LO4 (comment: remains NP-complete if no clause contains a negated literal).
`MOILang w`: `OILang w` (every clause has exactly three literals, some assignment makes exactly
one literal of every clause true; `Pnp/Karp/OneInThree.lean`) and no clause contains `neg`.

## The reduction (from ONE-IN-THREE 3SAT, M91)

For a word `x` with rows `c₀, …, c_{M-1}` and `L = |trunc x|` (every clause has length `≤ L`):
the variables `j < L` (originals), `L + j` (`yⱼ`, standing for `¬xⱼ`), `f = 2L` and
`a, b, c = 2L + 1, 2L + 2, 2L + 3`; every row has length `NT = 2L + 4`.

* each clause `cᵢ` becomes `posPart cᵢ ++ negPart cᵢ ++ zero⁴` (a `pos` at `j` for the literal
  `xⱼ`, at `L + j` for `¬xⱼ`; padded to length `L` each), still with exactly three literals;
* `R(xⱼ, yⱼ, f)` for every `j < L` (`yⱼ = ¬xⱼ` once `f` is false);
* `R(f, a, b)`, `R(f, a, c)`, `R(a, b, c)`: they force `f` false (if `f` then `a = b = c =` false,
  violating the last one) and are satisfied by `a` true, `f, b, c` false.

`R` = exactly one true.  (Checked by brute force: `/mnt/project-files/pnp/m114/moit.py`.)

The reduction *program* (`Pnp/Karp/MonoOITProg.lean`) prints an equivalent instance `mop_T x`
with an interleaved layout (six columns `x_j, y_j, f_j, a_j, b_j, c_j` per variable and one
forcing gadget per variable), proved correct directly (`mop_correct`).
-/

namespace Pnp.Karp.MonoOIT

open Pnp.CookLevin SatSym Pnp.Karp.OneInThree Pnp.Karp.Clique

/-- **MONOTONE ONE-IN-THREE 3SAT** over `SatSym`. -/
def MOILang : Millennium.Language (List SatSym) := fun w =>
  OILang w ∧ ∀ c ∈ clauses w, neg ∉ c

/-- The number of original variables. -/
def LV (x : List SatSym) : ℕ := (trunc x).length

/-- `pos` exactly at the given set of columns, length `n`. -/
def onesRow (n : ℕ) (S : ℕ → Prop) [DecidablePred S] : List SatSym :=
  (List.range n).map fun k => if S k then pos else zero

/-- The positive literals of `c`, padded to length `L`. -/
def posPart (L : ℕ) (c : List SatSym) : List SatSym :=
  (List.range L).map fun j => if c.getD j zero = pos then pos else zero

/-- The negative literals of `c` (as `pos`), padded to length `L`. -/
def negPart (L : ℕ) (c : List SatSym) : List SatSym :=
  (List.range L).map fun j => if c.getD j zero = neg then pos else zero

/-- The rows of the monotone instance. -/
def moRows (x : List SatSym) : List (List SatSym) :=
  (clauses x).map (fun c => posPart (LV x) c ++ negPart (LV x) c ++ List.replicate 4 zero) ++
  (List.range (LV x)).map (fun j => onesRow (2 * LV x + 4)
    (fun k => k = j ∨ k = LV x + j ∨ k = 2 * LV x)) ++
  [onesRow (2 * LV x + 4) (fun k => k = 2 * LV x ∨ k = 2 * LV x + 1 ∨ k = 2 * LV x + 2),
   onesRow (2 * LV x + 4) (fun k => k = 2 * LV x ∨ k = 2 * LV x + 1 ∨ k = 2 * LV x + 3),
   onesRow (2 * LV x + 4) (fun k => k = 2 * LV x + 1 ∨ k = 2 * LV x + 2 ∨ k = 2 * LV x + 3)]

/-- The **MONOTONE ONE-IN-THREE 3SAT** instance of the word `x`. -/
def MOI (x : List SatSym) : List SatSym := (moRows x).flatMap (· ++ [sep])

end Pnp.Karp.MonoOIT
