import Pnp.Karp.FlowShop

/-!
# Two-processor JOB-SHOP SCHEDULING (unary): the language and the instance

Garey–Johnson SS18 with `m = 2` processors, all numbers in unary (so NP-completeness of this
language is NP-completeness in the strong sense).

## The language

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [Dv]`.  Three
consecutive rows of `items` describe one task `t` (`fT1`, `fT2`, `fT3` of `Pnp/Karp/FlowShop.lean`):
* its length `ℓ t = |row 3t|`;
* its processor: processor `2` if `|row 3t+1| > 0`, processor `1` otherwise;
* whether it *continues* the job of task `t - 1` (`|row 3t+2| > 0`, for `t > 0`); otherwise it
  starts a new job.
So the jobs are the maximal runs of consecutive tasks linked by the continuation flag, and the
tasks of a job are in their list order.  `JSLang w` holds iff there are start times `s` such that
every task ends by the deadline `D = |Dv|`, every continuing task starts after the previous task
of its job ends, and two tasks on the same processor do not overlap.  (Garey–Johnson also ask
consecutive tasks of a job to use different processors; the instances `jsT u` below satisfy this,
so the reduction proves hardness for that restriction too.)

## The reduction (from unary BIN PACKING / 3-PARTITION)

For a unary 3-PARTITION word `u` (rows `items ++ [Bv]`, `n = |items|`, `m = n / 3`, `B = |Bv|`),
`jsT u` has one single-task job on processor `1` of length `a` per item `a`, and one more job `J₀`
with `2m - 1` tasks alternating `B` on processor `2`, `1` on processor `1`, `B` on processor `2`,
…; the deadline is `D = m (B + 1) - 1`, the total length of `J₀`.  Hence `J₀` runs without delay
and occupies processor `1` exactly at `[(j+1)(B+1) - 1, (j+1)(B+1))`, `j < m - 1`: the items must
fit in the `m` windows of length `B` between these unit blocks — the single-machine instance of
`Pnp/Karp/SeqRDRed.lean` (`srr_fwd`, `srr_bwd`).
-/

namespace Pnp.Karp.JobShop

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU Pnp.Karp.FlowShop

/-- **Two-processor JOB-SHOP SCHEDULING, numbers in unary** (see the module docstring). -/
def JSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items Dv, clauses w = items ++ [Dv] ∧ items.length % 3 = 0 ∧
    ∃ s : ℕ → ℕ,
      (∀ t < items.length / 3, s t + fT1 items t ≤ Dv.length) ∧
      (∀ t < items.length / 3, 0 < t → 0 < fT3 items t →
        s (t - 1) + fT1 items (t - 1) ≤ s t) ∧
      ∀ t < items.length / 3, ∀ t' < items.length / 3, t ≠ t' →
        (0 < fT2 items t ↔ 0 < fT2 items t') →
        s t + fT1 items t ≤ s t' ∨ s t' + fT1 items t' ≤ s t

/-- The task `t` of the job `J₀` as (length, processor flag, continuation flag). -/
def j0Task (B t : ℕ) : ℕ × ℕ × ℕ :=
  if t % 2 = 0 then (B, 1, if t = 0 then 0 else 1) else (1, 0, 1)

/-- The job-shop instance of a 3-PARTITION word `u` (see the module docstring). -/
def jsT (u : List SatSym) : List SatSym :=
  let items := (clauses u).dropLast
  let B := ((clauses u).getLastD []).length
  let m := items.length / 3
  (items.flatMap (fun r => job r.length 0 0) ++
      (List.range (2 * m - 1)).flatMap
        (fun t => job (j0Task B t).1 (j0Task B t).2.1 (j0Task B t).2.2) ++
      [uRow (m * (B + 1) - 1)]) |>.flatMap (· ++ [sep])

/-- The **unary two-processor job-shop** instance of the formula `w`. -/
def JSI (w : List SatSym) : List SatSym := jsT (TPUI w)

end Pnp.Karp.JobShop
