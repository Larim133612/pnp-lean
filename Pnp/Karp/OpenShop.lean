import Pnp.Karp.ShortWt

/-!
# OPEN-SHOP SCHEDULING: the language and the reduction instance

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = mr :: dr :: J`:

* `m = |mr|` is the number of processors (unary), `D = bv dr` the deadline (binary);
* the task rows `J`: row `t` is the binary length `bv (J t)` of the task of job `t / m` on
  processor `t % m` (jobs are consecutive blocks of `m` rows; for `m = 0` every row is a task of
  the single job `0`).

`OSLang w` holds iff there are start times `s t` with `s t + ℓ t ≤ D` for every task and any two
different tasks of the same job or of the same processor run in disjoint intervals
`[s t, s t + ℓ t)` (Garey–Johnson SS14; a task of length `0` constrains nothing).

## The reduction (from PARTITION, Gonzalez–Sahni)

For a PARTITION word with rows `a₁, …, aₙ` (binary), `S = Σ aᵢ`, `T = ⌊S/2⌋` (the row
`ShortWt.half`): `m = 3`, one job `(aᵢ, aᵢ, aᵢ)` per item and an extra job `(T, T, T)`,
deadline `D = 3 T` (the row `toRow (accRows [] [half, zero :: half])`).  The three tasks of the
extra job must tile `[0, 3T)` (each processor carries `S + T ≥ 3T` work), so the processor whose
extra task is the middle one splits the items into two halves of sum `T` each; conversely a
partition `A ∪ Ā` is scheduled by the Latin square of slots `[0,T), [T,2T), [2T,3T)`:
processor 1: extra, `A`, `Ā`; processor 2: `A`, `Ā`, extra; processor 3: `Ā`, extra, `A`.
-/

namespace Pnp.Karp.OpenShop

open Pnp.CookLevin SatSym Pnp.Karp.SubsetSum Pnp.Karp.Partition Pnp.Karp.ShortWt

/-- The length of task `t`. -/
def tl (J : List (List SatSym)) (t : ℕ) : ℕ := bv (J.getD t [])

/-- **OPEN-SHOP SCHEDULING** over `SatSym` (see the module docstring). -/
def OSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | mr :: dr :: J => ∃ s : ℕ → ℕ, (∀ t < J.length, s t + tl J t ≤ bv dr) ∧
      ∀ t < J.length, ∀ u < J.length, t ≠ u →
        (t / mr.length = u / mr.length ∨ t % mr.length = u % mr.length) →
        s t + tl J t ≤ s u ∨ s u + tl J u ≤ s t
  | _ => False

/-- The deadline row `3 T` (`T = ⌊S/2⌋`). -/
def dRow (as : List (List SatSym)) : List SatSym :=
  toRow (accRows [] [half as, zero :: half as])

/-- The **OPEN-SHOP SCHEDULING** instance of the PARTITION instance `w`. -/
def OSI (w : List SatSym) : List SatSym :=
  ([zero, zero, zero] :: dRow (clauses w) ::
    ((clauses w).flatMap (fun a => [a, a, a]) ++
      [half (clauses w), half (clauses w), half (clauses w)])).flatMap (· ++ [sep])

end Pnp.Karp.OpenShop
