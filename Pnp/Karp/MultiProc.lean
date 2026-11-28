import Pnp.Karp.BinPackUNPC

/-!
# MULTIPROCESSOR SCHEDULING (numbers in unary) is NP-complete in the strong sense

Garey–Johnson SS8.  *Instance:* a finite set `T` of tasks, a length `ℓ(t) ∈ ℤ⁺` for each task,
a number `m ∈ ℤ⁺` of processors and a deadline `D ∈ ℤ⁺`.  *Question:* is there an assignment
`f : T → {0, …, m - 1}` of the tasks to the processors such that the total length of the tasks
on every processor is at most `D` (so that every processor finishes by time `D`)?

## Encoding

Rows `clauses w = tasks ++ [D, mr]`, every number in **unary** (the value of a row is its
length): the task lengths `|r|`, the deadline `|D|` and the number of processors `m = |mr|`.
`unSum tasks f b` is the total length of the tasks assigned to processor `b`
(`Pnp/Karp/ThreePartU.lean`).

## Proof

A schedule meets the deadline iff the tasks, as items, pack into `m` bins of capacity `D`:
`MSLang` is literally unary BIN PACKING `UBPLang` (`ms_eq_ubp`), so strong NP-completeness
transfers from M65 (`Pnp.Karp.BinPackU.ubp_np_complete`).
-/

namespace Pnp.Karp.MultiProc

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU Pnp.Karp.BinPackU

/-- **MULTIPROCESSOR SCHEDULING with numbers in unary** over `SatSym` (see the module
docstring). -/
def MSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ tasks D mr, clauses w = tasks ++ [D, mr] ∧
    ∃ f : ℕ → ℕ, (∀ i < tasks.length, f i < mr.length) ∧
      ∀ b < mr.length, unSum tasks f b ≤ D.length

/-- Multiprocessor scheduling with deadline `D` is bin packing with capacity `D`. -/
theorem ms_eq_ubp : MSLang = UBPLang := rfl

/-- **MULTIPROCESSOR SCHEDULING (unary) is NP-complete** for the official definitions, i.e.
strongly NP-complete. -/
theorem ms_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) MSLang :=
  ms_eq_ubp ▸ ubp_np_complete

end Pnp.Karp.MultiProc
