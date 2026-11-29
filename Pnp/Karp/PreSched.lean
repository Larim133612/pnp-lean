import Pnp.Karp.PCS

/-!
# PREEMPTIVE SCHEDULING: the language and the reduction instance

Garey–Johnson SS12.  *Instance:* a set `T` of tasks, a number `m ∈ ℤ⁺` of processors, a
partial order `<` on `T`, a length `l(t)` for each task and an overall deadline `D ∈ ℤ⁺`.
*Question:* is there an `m`-processor *preemptive* schedule for `T` (each task `t` runs in
`l(t)` unit time slots in `[0, D)`, not necessarily consecutive, at most `m` tasks in every
slot) such that `t < t'` implies that every slot of `t` is before every slot of `t'`?

## Encoding of instances

Rows `clauses w = mv :: dv :: rest`: `m = |mv|`, `D = |dv|`, `N = |rest| / 2` tasks; task `j`
has the predecessor row `rest[2j]` (`i < j` is required iff its entry `i` is `pos`, as for
`PCSLang`) and the length `l(j) = |rest[2j + 1]|` (unary).  A schedule is a set `S j` of
slots for every task.  (Lengths `0` are allowed: such a task occupies no slot.)

## The reduction (from PRECEDENCE CONSTRAINED SCHEDULING, M125)

Unit lengths: `mv :: dv :: tasks ↦ mv :: dv :: (tasks interleaved with the row [zero])`; with
unit lengths a preemptive schedule is an ordinary one.  Words with fewer than two rows (not in
`PCSLang`) go to the fixed no-instance `psNo` (`m = 0`, `D = 0`, one task of length `1`).
-/

namespace Pnp.Karp.PreSched

open Pnp.CookLevin SatSym Pnp.Karp.POKnap

/-- **PREEMPTIVE SCHEDULING** over `SatSym` (see the module docstring). -/
def PSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | mv :: dv :: rest => ∃ S : ℕ → Finset ℕ,
      (∀ j < rest.length / 2, (∀ s ∈ S j, s < dv.length) ∧
        (S j).card = (rest.getD (2 * j + 1) []).length) ∧
      (∀ s, ((List.range (rest.length / 2)).filter fun j => s ∈ S j).length ≤ mv.length) ∧
      ∀ j < rest.length / 2, ∀ i < rest.length / 2, ent rest (2 * j) i = pos →
        ∀ a ∈ S i, ∀ b ∈ S j, a < b
  | _ => False

/-- The fixed no-instance: no processor, deadline `0`, one task of length `1`. -/
def psNo : List SatSym := [sep, sep, sep, zero, sep]

/-- The **preemptive** instance of the PRECEDENCE CONSTRAINED SCHEDULING word `x`. -/
def PSI (x : List SatSym) : List SatSym :=
  match clauses x with
  | mv :: dv :: tasks => (mv :: dv :: tasks.flatMap fun r => [r, [zero]]).flatMap (· ++ [sep])
  | _ => psNo

end Pnp.Karp.PreSched
