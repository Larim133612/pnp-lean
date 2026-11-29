import Pnp.Karp.Basic

/-!
# MONOTONE SATISFIABILITY: the language and the reduction instance

Garey–Johnson LO1 (remark): SATISFIABILITY remains NP-complete when every clause contains
only un-negated literals or only negated literals (Gold 1974).

## The language (dense CNF format of `Pnp/CookLevin/SAT.lean`)

`MonoLang w` holds iff every finished clause of `w` is monotone (`Mono`: it has no `neg` or no
`pos` symbol) and `w` is satisfiable (`SATLang`; symbols after the last `sep` are ignored).

## The reduction (from SAT)

Variable `x_j` becomes `2j`, and a new variable `2j + 1` stands for `¬x_j`.  A clause `c`
becomes `mrow c`: each symbol at position `j` becomes two symbols at positions `2j, 2j + 1`
(`pos ↦ pos zero`, `neg ↦ zero pos`, others `↦ zero zero`), so the clause is all-positive.
For every `j < |w|` (all variables of `w` are below `|w|`) the clauses `x_{2j} ∨ x_{2j+1}`
(`zero^(2j) pos pos`) and `¬x_{2j} ∨ ¬x_{2j+1}` (`zero^(2j) neg neg`) force `x_{2j+1} = ¬x_{2j}`.
-/

namespace Pnp.Karp.MonoSat

open Pnp.CookLevin SatSym

/-- A clause is monotone: no negated literal or no un-negated literal. -/
def Mono (c : List SatSym) : Prop := neg ∉ c ∨ pos ∉ c

/-- **MONOTONE SATISFIABILITY** over `SatSym` (see the module docstring). -/
def MonoLang : Millennium.Language (List SatSym) := fun w =>
  (∀ c ∈ clauses w, Mono c) ∧ SATLang w

/-- A symbol at position `j` as two symbols at positions `2j, 2j + 1`. -/
def sym2 : SatSym → List SatSym
  | pos => [pos, zero]
  | neg => [zero, pos]
  | _ => [zero, zero]

/-- The all-positive clause of the clause `c`. -/
def mrow (c : List SatSym) : List SatSym := c.flatMap sym2

/-- The two clauses tying variable `2j + 1` to `¬x_{2j}`. -/
def pairRows (j : ℕ) : List (List SatSym) := [List.replicate (2 * j) zero ++ [pos, pos], List.replicate (2 * j) zero ++ [neg, neg]]

/-- The MONOTONE SATISFIABILITY instance of the formula `w`. -/
def MSI (w : List SatSym) : List SatSym :=
  ((clauses w).map mrow ++ (List.range w.length).flatMap pairRows).flatMap (· ++ [sep])

end Pnp.Karp.MonoSat
