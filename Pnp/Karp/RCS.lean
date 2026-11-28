import Pnp.Karp.ThreePartU

/-!
# Unary RESOURCE CONSTRAINED SCHEDULING (strong NP-completeness): language and instance

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [Pv, Bv, Dv]`;
the value of a row is its length.  Every item is a unit-length task whose resource requirement
is its row's value; there are `P = |Pv|` processors, one resource with bound `B = |Bv|` and the
deadline `D = |Dv|`.  `RCSLang w` holds iff the tasks can be given time slots `f i < D` such that
every slot runs at most `P` tasks with total requirement at most `B` (Garey–Johnson SS10,
RESOURCE CONSTRAINED SCHEDULING, with unit lengths and one resource).  NP-completeness of this
language is NP-completeness in the strong sense (Garey–Johnson: even for `P = 3`).

## The reduction (from unary 3-PARTITION, a generic transformer)

For a unary 3-PARTITION instance `u` (rows `items ++ [Bv]`, `|items| = 3 m`), `rcsT u` has the
items, `P = 3`, the bound `B` and `D = m`.  A 3-partition is a schedule (its groups have three
items, sizes being in `(B/4, B/2)`); conversely, when the items total `m B` (`tpu_total`), the
`m` slots of a schedule each have requirement exactly `B`.
-/

namespace Pnp.Karp.RCS

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The number of rows in slot `b`. -/
def slotCnt : List (List SatSym) → (ℕ → ℕ) → ℕ → ℕ
  | [], _, _ => 0
  | _ :: rs, f, b => (if f 0 = b then 1 else 0) + slotCnt rs (fun i => f (i + 1)) b

/-- **RESOURCE CONSTRAINED SCHEDULING (unit tasks, one resource), numbers in unary** (see the
module docstring). -/
def RCSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items Pv Bv Dv, clauses w = items ++ [Pv, Bv, Dv] ∧
    ∃ f : ℕ → ℕ, (∀ i < items.length, f i < Dv.length) ∧
      ∀ b < Dv.length, slotCnt items f b ≤ Pv.length ∧ unSum items f b ≤ Bv.length

/-- The scheduling instance of a unary 3-PARTITION instance `u`: the items, `P = 3`, the bound
(the last row) and `D = ⌊|items| / 3⌋`. -/
def rcsT (u : List SatSym) : List SatSym :=
  ((clauses u).dropLast.map (fun r => uRow r.length) ++
      [uRow 3, uRow ((clauses u).getLastD []).length,
        uRow ((clauses u).dropLast.length / 3)]).flatMap (· ++ [sep])

/-- The **unary RESOURCE CONSTRAINED SCHEDULING** instance of the formula `w`. -/
def RCSI (w : List SatSym) : List SatSym := rcsT (TPUI w)

end Pnp.Karp.RCS
