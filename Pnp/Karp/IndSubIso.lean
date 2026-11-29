import Pnp.Karp.SubIso

/-!
# INDUCED SUBGRAPH ISOMORPHISM: the language

Garey–Johnson GT48 (comment: the induced version, "is there a subset `V' ⊆ V` with `G[V']`
isomorphic to `H`", is NP-complete as well; GT21 family).  Same encoding as SUBGRAPH ISOMORPHISM
(`Pnp/Karp/SubIso.lean`: rows `hr :: rest`, `H = rest.take |hr|` on `[0, h)`,
`G = rest.drop |hr|` on `[0, n)`, entry `pos` = edge `i → j`).

`ISILang w` holds iff there is an injective `f : [0, h) → [0, n)` such that for `i ≠ j` the entry
`(i, j)` of `H` is `pos` **iff** the entry `(f i, f j)` of `G` is `pos` (edges and non-edges are
preserved; for symmetric matrices this is the undirected problem).

## The reduction (from CLIQUE, via SUBGRAPH ISOMORPHISM's instance)

The SUBGRAPH ISOMORPHISM instance `SII w` (pattern `K_k`) works unchanged: in a complete pattern
every pair `i ≠ j` is an edge, so the induced condition is the subgraph condition.
-/

namespace Pnp.Karp.IndSubIso

open Pnp.CookLevin SatSym Pnp.Karp.SubIso

/-- **INDUCED SUBGRAPH ISOMORPHISM** over `SatSym` (see the module docstring). -/
def ISILang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | hr :: rest =>
      ∃ f : ℕ → ℕ, (∀ i < hr.length, f i < (rest.drop hr.length).length) ∧
        (∀ i < hr.length, ∀ j < hr.length, f i = f j → i = j) ∧
        ∀ i < hr.length, ∀ j < hr.length, i ≠ j →
          (ent (rest.take hr.length) i j = pos ↔ ent (rest.drop hr.length) (f i) (f j) = pos)

end Pnp.Karp.IndSubIso
