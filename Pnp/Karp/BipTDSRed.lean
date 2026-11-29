import Pnp.Karp.BipTDS
import Pnp.Karp.TotDSRed

/-!
# bipartite TOTAL DOMINATING SET: correctness of the reduction from DOMINATING SET

`ds_iff_btds`: `DSLang x ↔ BTDSLang (TDI x)`.  The instance `TDI x` of M132 has only edges
`u — n + v` (`u < n`, `tdr_adj`), so it is 2-coloured by `c a = decide (a < n)`; the rest is
`ds_iff_tds`.
-/

namespace Pnp.Karp.BipTDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.TotDS

/-- The instance `TDI x` is bipartite. -/
theorem btr_bip {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (_h : clauses x = kr :: rows) :
    ∃ c : ℕ → Bool, ∀ u < (tdr_R rows).length, ∀ v < (tdr_R rows).length,
      dAdj (tdr_R rows) u v → c u ≠ c v := by
  refine ⟨fun a => decide (a < rows.length), ?_⟩
  intro u _ v _ huv
  rw [tdr_adj] at huv
  unfold tdr_E at huv
  intro he
  simp only [decide_eq_decide] at he
  omega

/-- **DOMINATING SET ≤ bipartite TOTAL DOMINATING SET**: correctness of `TDI x`. -/
theorem ds_iff_btds (x : List SatSym) : DSLang x ↔ BTDSLang (TDI x) := by
  rw [ds_iff_tds]
  unfold BTDSLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : TDI x = [] := by simp only [TDI, hx]
    rw [hB]
    exact ⟨fun h => ⟨by rw [show clauses ([] : List SatSym) = [] by decide]; trivial, h⟩, fun h => h.2⟩
  · rw [tdr_clauses hx]
    exact ⟨fun h => ⟨btr_bip hx, h⟩, fun h => h.2⟩

end Pnp.Karp.BipTDS
