import Pnp.Karp.PCS

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES: the language and the reduction instance

Garey–Johnson SS11.  *Instance:* a set `T` of tasks, each of length `1`, a number `m ∈ ℤ⁺` of
processors, a partial order `<` on `T` and for each task `t` a deadline `d(t) ∈ ℤ⁺`.
*Question:* is there an `m`-processor schedule `σ : T → ℕ` (at most `m` tasks in every time
slot) with `σ(t) < d(t)` for every `t` (the task is finished by time `d(t)`) and `t < t'`
implying `σ(t) < σ(t')`?

## Encoding of instances

Rows `clauses w = mv :: rest`: `m = |mv|`, `N = |rest| / 2` tasks; task `j` has the
predecessor row `rest[2j]` (`i < j` is required iff its entry `i` is `pos`, as for
`PCSLang`) and the deadline `d(j) = |rest[2j + 1]|` (unary).

## The reduction (from PRECEDENCE CONSTRAINED SCHEDULING, M125)

A common deadline: `mv :: dv :: tasks ↦ mv :: (tasks interleaved with dv)`.  Words with fewer
than two rows (not in `PCSLang`) go to the fixed no-instance `sidNo` (one task, deadline `0`).
-/

namespace Pnp.Karp.SchedID

open Pnp.CookLevin SatSym Pnp.Karp.POKnap

/-- **SCHEDULING WITH INDIVIDUAL DEADLINES** over `SatSym` (see the module docstring). -/
def SIDLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | mv :: rest => ∃ σ : ℕ → ℕ, (∀ j < rest.length / 2, σ j < (rest.getD (2 * j + 1) []).length) ∧
      (∀ s, ((List.range (rest.length / 2)).filter fun j => σ j = s).length ≤ mv.length) ∧
      ∀ j < rest.length / 2, ∀ i < rest.length / 2, ent rest (2 * j) i = pos → σ i < σ j
  | [] => False

/-- The fixed no-instance: one task with deadline `0`. -/
def sidNo : List SatSym := [sep, sep, sep]

/-- The **individual-deadlines** instance of the PRECEDENCE CONSTRAINED SCHEDULING word `x`. -/
def SIDI (x : List SatSym) : List SatSym :=
  match clauses x with
  | mv :: dv :: tasks => (mv :: tasks.flatMap fun r => [r, dv]).flatMap (· ++ [sep])
  | _ => sidNo

end Pnp.Karp.SchedID
