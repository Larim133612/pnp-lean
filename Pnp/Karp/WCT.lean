import Pnp.Karp.ThreePartU

/-!
# Unary SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (strong NP-completeness)

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [mv, Kv]`;
the value of a row is its length.  The items come in pairs: task `i` has length
`ℓ i = |row 2 i|` and weight `w i = |row 2 i + 1|`.  `WCTLang w` holds iff the tasks can be
scheduled on `m = |mv|` identical processors (`p i < m` the processor, `s i` the start time;
tasks on the same processor do not overlap) with total weighted completion time
`Σ w i (s i + ℓ i) ≤ K = |Kv|` (Garey–Johnson SS13).  NP-completeness of this language is
NP-completeness in the strong sense.

## The reduction (from unary 3-PARTITION, a generic transformer)

For a unary 3-PARTITION instance `u` (rows `items ++ [Bv]`, `|items| = 3 m`), `wctT u` has a
task `(a, a)` (length = weight) per item `a`, `m` processors and
`K = (m B² + Σ a²) / 2`.  On one processor with total load `S`, tasks with `w = ℓ` cost at
least `Σ_{j} a_j (Σ_{k ≤ j} a_k) = (S² + Σ a²) / 2` (tasks in start order; equality when they
run back to back from time `0`); so the optimum is `(Σ_p S_p² + Σ a²) / 2`, and when the
items total `m B` (`tpu_total`), it is `≤ K` iff every processor has load exactly `B`
(cf. MINIMUM SUM OF SQUARES, M69).
-/

namespace Pnp.Karp.WCT

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The length and the weight of task `i` (rows `2 i`, `2 i + 1`). -/
def wLen (rs : List (List SatSym)) (i : ℕ) : ℕ := (rs.getD (2 * i) []).length
def wWt (rs : List (List SatSym)) (i : ℕ) : ℕ := (rs.getD (2 * i + 1) []).length

/-- The total weighted completion time of the first `n` tasks for start times `s`. -/
def wCost (rs : List (List SatSym)) (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map fun i => wWt rs i * (s i + wLen rs i)).sum

/-- **SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME, numbers in unary** (see the module
docstring). -/
def WCTLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items mv Kv, clauses w = items ++ [mv, Kv] ∧ items.length % 2 = 0 ∧
    ∃ p s : ℕ → ℕ, (∀ i < items.length / 2, p i < mv.length) ∧
      (∀ i < items.length / 2, ∀ j < items.length / 2, i ≠ j → p i = p j →
        s i + wLen items i ≤ s j ∨ s j + wLen items j ≤ s i) ∧
      wCost items s (items.length / 2) ≤ Kv.length

/-- The scheduling instance of a unary 3-PARTITION instance `u` (see the module docstring). -/
def wctT (u : List SatSym) : List SatSym :=
  let items := (clauses u).dropLast
  let B := ((clauses u).getLastD []).length
  let m := items.length / 3
  (items.flatMap (fun r => [uRow r.length, uRow r.length]) ++
      [uRow m, uRow ((m * B ^ 2 + (items.map fun r => r.length ^ 2).sum) / 2)]).flatMap
    (· ++ [sep])

/-- The **unary weighted-completion-time** instance of the formula `w`. -/
def WCTI (w : List SatSym) : List SatSym := wctT (TPUI w)

end Pnp.Karp.WCT
