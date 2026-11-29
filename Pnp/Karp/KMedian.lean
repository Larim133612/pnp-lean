import Pnp.Karp.KCenter

/-!
# MINIMUM K-MEDIAN (unit lengths): the language and the reduction instance

Garey–Johnson ND51.  *Instance:* a graph `G = (V, E)`, a length `l(e) ∈ ℤ⁺` for each edge, a
positive integer `K ≤ |V|` and a bound `B`.  *Question:* is there a set `P ⊆ V` of at most `K`
vertices such that the sum over `v ∈ V` of the distance from `v` to its nearest vertex of `P`
is at most `B`?  Formalized here with all edge lengths `1` and `B` in unary.

## Encoding of instances

As for K-CENTER (`Pnp/Karp/KCenter.lean`): rows `clauses w = kr :: br :: rows`, `K = |kr|`,
`B = |br|`, `rows` the adjacency matrix.  The sum of distances is at most `B` iff there are
numbers `d v` (`v < n`) with `Σ d v ≤ B` such that every `v` is within `d v` steps of some
center (`KCenter.WalkLe`).

## The reduction (from SAT, via DOMINATING SET)

`KMI w` is `DSI w` (budget `K = N`, `n = 3N + m` vertices) with the row `B = n - K` inserted
after the budget row.  A non-center has distance `≥ 1`, so a solution with `|P| ≤ K` has
`n - |P| ≤ Σ d ≤ n - K`: `|P| = K` and every non-center has distance exactly `1`
(a dominating set).  Conversely a dominating set of size `≤ K ≤ n` extends to one of size `K`,
with sum of distances `n - K`.
-/

namespace Pnp.Karp.KMedian

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.KCenter Pnp.Karp.SubsetSum

/-- **MINIMUM K-MEDIAN with unit edge lengths** over `SatSym` (see the module docstring). -/
def KMLang : Millennium.Language (List SatSym) := fun w =>
  ∃ kr br rows, clauses w = kr :: br :: rows ∧
    ∃ P : Finset ℕ, P.card ≤ kr.length ∧ (∀ u ∈ P, u < rows.length) ∧
      ∃ d : ℕ → ℕ, ((List.range rows.length).map d).sum ≤ br.length ∧
        ∀ v < rows.length, ∃ u ∈ P, WalkLe rows (d v) u v

/-- The **K-MEDIAN** instance of the formula `w`: `DSI w` with the row `B = n - K` inserted. -/
def KMI (w : List SatSym) : List SatSym :=
  (List.replicate (NV w) zero :: List.replicate ((dsRows w).length - NV w) zero ::
    dsRows w).flatMap (· ++ [sep])

end Pnp.Karp.KMedian
