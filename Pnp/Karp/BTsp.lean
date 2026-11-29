import Pnp.Karp.Tsp

/-!
# BOTTLENECK TRAVELING SALESMAN: the language

Garey–Johnson ND22 (comment: the *bottleneck* version, "is there a tour all of whose steps have
weight `≤ B`?", is NP-complete).  Same encoding as TRAVELING SALESMAN (`Pnp/Karp/Tsp.lean`:
budget row `Bd` in binary, weight matrix `M` with `neg`-separated binary chunks, `wt`).
`BTSPLang w`: at least `3` cities and a tour `σ` every step `σᵢ → σᵢ₊₁` (cyclically) of which
has weight `≤ bv Bd`.

## The reduction (from HAMILTONIAN CYCLE, via TSP's instance)

The TSP instance `tspI w` (budget `0`, weight `0` on edges, `1` elsewhere) works unchanged: a sum
of weights is `≤ 0` iff every weight is `≤ 0`.  The program of TSP (`tp_redCmd`) is reused.
-/

namespace Pnp.Karp.BTsp

open Pnp.CookLevin SatSym Pnp.Karp.SubsetSum Pnp.Karp.Tsp

/-- **BOTTLENECK TRAVELING SALESMAN** over `SatSym` (see the module docstring). -/
def BTSPLang : Millennium.Language (List SatSym) := fun w =>
  ∃ Bd M, clauses w = Bd :: M ∧ 3 ≤ M.length ∧
    ∃ σ : List ℕ, σ.Perm (List.range M.length) ∧
      ∀ i < σ.length, wt M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0) ≤ bv Bd

end Pnp.Karp.BTsp
