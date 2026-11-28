import Pnp.Karp.ThreePartU

/-!
# Three-machine FLOW-SHOP SCHEDULING (unary): the language and the instance

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [Dv]`; three
consecutive rows of `items` describe one job `j`: the lengths `t₁ j, t₂ j, t₃ j` of its tasks on
machines `1, 2, 3` (row lengths, i.e. unary).  `FSLang w` holds iff there are start times
`s₁, s₂, s₃` such that every job runs on machine `1`, then `2`, then `3`
(`s₁ + t₁ ≤ s₂`, `s₂ + t₂ ≤ s₃`), finishes by the deadline `D = |Dv|` (`s₃ + t₃ ≤ D`), and the
tasks on each machine do not overlap.  This is problem SS15 of Garey–Johnson with `m = 3`;
NP-completeness of the unary version is NP-completeness in the strong sense.

## The reduction (from unary BIN PACKING / 3-PARTITION; Garey–Johnson–Sethi 1976)

For a unary 3-PARTITION instance `u` (rows `items ++ [Bv]`, `m = ⌊|items| / 3⌋`, `B = |Bv|`),
`fsT u` has a job `(0, a, 0)` per item `a`, separator jobs `C_k`, `k = 0, …, m`, with
`C_k = (if k = 0 then 0 else 2B, B, if k = m then 0 else 2B)`, and `D = (2m + 1) B`.

Intended schedule: `C_k` on machine `2` at `[2kB, (2k+1)B)`, items of bin `g` on machine `2`
inside the window `[(2g+1)B, (2g+2)B)`.  Conversely, if an item runs on machine `2` at
`[x, x + a)` with `r` separators before it, the machine-`1` tasks (length `2B`) of at least
`r - 1` of them end by `x - B`, so `x ≥ (2r - 1) B`; the machine-`3` tasks of at least `m - r`
separators after it lie in `[x + a + B, D)`, so `x + a ≤ 2rB`: the item lies in window `r - 1`.
-/

namespace Pnp.Karp.FlowShop

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The lengths of the three tasks of job `j` (rows `3 j`, `3 j + 1`, `3 j + 2`). -/
def fT1 (rs : List (List SatSym)) (j : ℕ) : ℕ := (rs.getD (3 * j) []).length
def fT2 (rs : List (List SatSym)) (j : ℕ) : ℕ := (rs.getD (3 * j + 1) []).length
def fT3 (rs : List (List SatSym)) (j : ℕ) : ℕ := (rs.getD (3 * j + 2) []).length

/-- Tasks `[s i, s i + t i)` of the first `n` jobs on one machine do not overlap. -/
def NoOv (n : ℕ) (t s : ℕ → ℕ) : Prop :=
  ∀ i < n, ∀ j < n, i ≠ j → s i + t i ≤ s j ∨ s j + t j ≤ s i

/-- **Three-machine FLOW-SHOP SCHEDULING, numbers in unary** (see the module docstring). -/
def FSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items Dv, clauses w = items ++ [Dv] ∧ items.length % 3 = 0 ∧
    ∃ s₁ s₂ s₃ : ℕ → ℕ,
      (∀ j < items.length / 3, s₁ j + fT1 items j ≤ s₂ j ∧ s₂ j + fT2 items j ≤ s₃ j ∧
        s₃ j + fT3 items j ≤ Dv.length) ∧
      NoOv (items.length / 3) (fT1 items) s₁ ∧ NoOv (items.length / 3) (fT2 items) s₂ ∧
      NoOv (items.length / 3) (fT3 items) s₃

/-- The three rows of the job `(t₁, t₂, t₃)`. -/
def job (a b c : ℕ) : List (List SatSym) := [uRow a, uRow b, uRow c]

/-- The flow-shop instance of a 3-PARTITION instance `u` (see the module docstring). -/
def fsT (u : List SatSym) : List SatSym :=
  let items := (clauses u).dropLast
  let B := ((clauses u).getLastD []).length
  let m := items.length / 3
  (items.flatMap (fun r => job 0 r.length 0) ++
      (List.range (m + 1)).flatMap
        (fun k => job (if k = 0 then 0 else 2 * B) B (if k = m then 0 else 2 * B)) ++
      [uRow ((2 * m + 1) * B)]) |>.flatMap (· ++ [sep])

/-- The **unary three-machine flow-shop** instance of the formula `w`. -/
def FSI (w : List SatSym) : List SatSym := fsT (TPUI w)

end Pnp.Karp.FlowShop
