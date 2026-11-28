import Pnp.Karp.ThreePartU

/-!
# SEQUENCING TO MINIMIZE WEIGHTED TARDINESS (unary): the language and the instance

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [Kv]`; three
consecutive rows `ℓ, w, d` of `items` describe one task (its length `|ℓ|`, weight `|w|` and
deadline `|d|`; every number is a row length, i.e. in unary).  `WTLang w` holds iff there are
start times `s i` on a single machine (no two tasks overlap) with total weighted tardiness
`Σ w i · max (0, s i + ℓ i - d i) ≤ K = |Kv|` (truncated subtraction on `ℕ` is exactly the
tardiness).  This is problem SS5 of Garey–Johnson; NP-completeness of the unary version is
NP-completeness in the strong sense.

## The reduction (from unary BIN PACKING / 3-PARTITION; own design)

For a unary 3-PARTITION instance `u` (rows `items ++ [Bv]`, `m = ⌊|items| / 3⌋`, `B = |Bv|`,
items total `S = m B`), `wtT u` has a task `(a, 2 a, 0)` per item `a`, `m - 1` separator
tasks `(1, K + 1, j (B + 1))`, `j = 1, …, m - 1`, and
`K = (m B)² + m (m - 1) B + Σ a²`.

Key identity: for non-overlapping tasks, `Σ ℓ (2 s + ℓ) = Σ_{t ∈ occupied slots} (2 t + 1)`,
which is `≥ T²` for `T = Σ ℓ` occupied slots, with equality iff the slots are `[0, T)`.
An item costs `2 a (s + a) = a (2 s + a) + a²`; separators must be on time (weight `K + 1`),
so `Σ_sep (2 s + 1) ≤ Σ_j (2 j (B + 1) - 1)`, and with `T = m B + m - 1` the bound
`T² - Σ_j (2 j (B + 1) - 1) + Σ a² = K` is attained iff the separators sit exactly at
`j (B + 1) - 1` and no slot before `T` is idle, i.e. iff the items fill the `m` windows of
length `B` between the separators (a bin packing).
-/

namespace Pnp.Karp.WTard

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The length, weight and deadline of task `i` (rows `3 i`, `3 i + 1`, `3 i + 2`). -/
def wtLen (rs : List (List SatSym)) (i : ℕ) : ℕ := (rs.getD (3 * i) []).length
def wtWt (rs : List (List SatSym)) (i : ℕ) : ℕ := (rs.getD (3 * i + 1) []).length
def wtDl (rs : List (List SatSym)) (i : ℕ) : ℕ := (rs.getD (3 * i + 2) []).length

/-- The total weighted tardiness of the first `n` tasks for start times `s`. -/
def wtCost (rs : List (List SatSym)) (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map fun i => wtWt rs i * (s i + wtLen rs i - wtDl rs i)).sum

/-- **SEQUENCING TO MINIMIZE WEIGHTED TARDINESS, numbers in unary** (see the module
docstring). -/
def WTLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items Kv, clauses w = items ++ [Kv] ∧ items.length % 3 = 0 ∧
    ∃ s : ℕ → ℕ,
      (∀ i < items.length / 3, ∀ j < items.length / 3, i ≠ j →
        s i + wtLen items i ≤ s j ∨ s j + wtLen items j ≤ s i) ∧
      wtCost items s (items.length / 3) ≤ Kv.length

/-- The bound `K` of the instance built from items `items` and bin size `B`. -/
def wtK (items : List (List SatSym)) (B : ℕ) : ℕ :=
  (items.length / 3 * B) ^ 2 + items.length / 3 * (items.length / 3 - 1) * B +
    (items.map fun r => r.length ^ 2).sum

/-- The three rows of the task `(ℓ, w, d)`. -/
def wtask (l w d : ℕ) : List (List SatSym) := [uRow l, uRow w, uRow d]

/-- The weighted-tardiness instance of a 3-PARTITION instance `u` (see the module docstring). -/
def wtT (u : List SatSym) : List SatSym :=
  let items := (clauses u).dropLast
  let B := ((clauses u).getLastD []).length
  let m := items.length / 3
  let K := wtK items B
  (items.flatMap (fun r => wtask r.length (2 * r.length) 0) ++
      (List.range (m - 1)).flatMap (fun j => wtask 1 (K + 1) ((j + 1) * (B + 1))) ++
      [uRow K]) |>.flatMap (· ++ [sep])

/-- The **unary weighted-tardiness** instance of the formula `w`. -/
def WTI (w : List SatSym) : List SatSym := wtT (TPUI w)

end Pnp.Karp.WTard
