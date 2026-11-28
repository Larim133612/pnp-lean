import Pnp.Karp.MaxCutNPC

/-!
# BIPARTITE SUBGRAPH is NP-complete (official definitions)

Garey–Johnson GT25.  *Instance:* a graph `G = (V, E)` and a positive integer `K ≤ |E|`.
*Question:* is there a subset `E' ⊆ E` with `|E'| ≥ K` such that `G' = (V, E')` is bipartite?

## Encoding

As for MAX CUT (`Pnp/Karp/MaxCut.lean`): rows `clauses w = kr :: rows`, `K = |kr|`, and the graph
on `[0, n)`, `n = |rows|`, by its lower triangle (`{i, j}`, `j < i < n`, is an edge iff the entry
`(i, j)` is `pos`).  An edge set `E'` is a finset of pairs `(i, j)` with `j < i`; `(V, E')` is
bipartite iff some 2-colouring `s` separates the ends of every edge of `E'`.

## Proof

`BSLang = MCLang` (`bs_eq_mc`): the cut edges of a colouring form a bipartite subgraph, and the
edges of a bipartite subgraph are cut by its colouring.  NP-completeness then transfers from
MAX CUT (`Pnp.Karp.MaxCut.mc_np_complete`, M56).
-/

namespace Pnp.Karp.BipSub

open Pnp.CookLevin SatSym Pnp.Karp.MaxCut

/-- **BIPARTITE SUBGRAPH** over `SatSym` (see the module docstring). -/
def BSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: rows => ∃ E : Finset (ℕ × ℕ), kr.length ≤ E.card ∧
      (∀ p ∈ E, p.2 < p.1 ∧ p.1 < rows.length ∧ (rows.getD p.1 []).getD p.2 zero = pos) ∧
      ∃ s : ℕ → Bool, ∀ p ∈ E, s p.1 ≠ s p.2

/-- The cut edges of the colouring `s`, as pairs `(i, j)` with `j < i < n`. -/
def cutSet (rows : List (List SatSym)) (s : ℕ → Bool) : Finset (ℕ × ℕ) :=
  (Finset.range rows.length).biUnion fun i =>
    ((Finset.range i).filter fun j => (rows.getD i []).getD j zero = pos ∧ s i ≠ s j).image
      fun j => (i, j)

theorem mem_cutSet (rows : List (List SatSym)) (s : ℕ → Bool) (p : ℕ × ℕ) :
    p ∈ cutSet rows s ↔ p.2 < p.1 ∧ p.1 < rows.length ∧
      (rows.getD p.1 []).getD p.2 zero = pos ∧ s p.1 ≠ s p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [cutSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, he, hs⟩, rfl, rfl⟩
    exact ⟨hj, hi, he, hs⟩
  · rintro ⟨hb, ha, he, hs⟩
    exact ⟨a, ha, b, ⟨hb, he, hs⟩, rfl, rfl⟩

theorem card_cutSet (rows : List (List SatSym)) (s : ℕ → Bool) :
    (cutSet rows s).card = cutVal rows s := by
  unfold cutSet cutVal
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    rfl
  · intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, h⟩ := hp'
    exact hii' (Prod.mk.inj h).1.symm

theorem bs_eq_mc : BSLang = MCLang := by
  funext w
  apply propext
  unfold BSLang MCLang
  rcases clauses w with _ | ⟨kr, rows⟩
  · exact Iff.rfl
  · constructor
    · rintro ⟨E, hk, hE, s, hs⟩
      refine ⟨s, hk.trans ?_⟩
      rw [← card_cutSet]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨h1, h2, h3⟩ := hE p hp
      exact (mem_cutSet rows s p).2 ⟨h1, h2, h3, hs p hp⟩
    · rintro ⟨s, hs⟩
      refine ⟨cutSet rows s, (card_cutSet rows s).symm ▸ hs, fun p hp => ?_, s, fun p hp => ?_⟩
      · obtain ⟨h1, h2, h3, _⟩ := (mem_cutSet rows s p).1 hp
        exact ⟨h1, h2, h3⟩
      · exact ((mem_cutSet rows s p).1 hp).2.2.2

theorem bs_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) BSLang :=
  bs_eq_mc ▸ mc_np_complete

end Pnp.Karp.BipSub
