import Pnp.Karp.SplitCDS

/-!
# Split CONNECTED DOMINATING SET: correctness of the reduction from DOMINATING SET

`ds_iff_scds`: `DSLang x ↔ SCDSLang (cdp_CDI x)`.  The printed graph is split with
`c u = decide (u < n)`: any two `u, v < n` are adjacent (`cdp_E`, loops included), and the
vertices `≥ n` have empty rows and are adjacent only to vertices `< n`.  The rest is
`cdp_ds_iff`.
-/

namespace Pnp.Karp.SplitCDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.ConnDS

/-- **DOMINATING SET ≤ split CONNECTED DOMINATING SET**: correctness of `cdp_CDI x`. -/
theorem ds_iff_scds (x : List SatSym) : DSLang x ↔ SCDSLang (cdp_CDI x) := by
  constructor
  · intro h
    refine ⟨?_, (cdp_ds_iff x).1 h⟩
    obtain ⟨kr, rows, hx, -⟩ := h
    rw [cdp_clauses hx]
    refine ⟨fun u => decide (u < rows.length), ?_, ?_⟩
    · intro u hu v hv _ hcu hcv
      rw [cdp_len] at hu hv
      simp only [decide_eq_true_eq] at hcu hcv
      exact (cdp_adj _ _ _).2 (Or.inl ⟨hcu, hv, Or.inl hcv⟩)
    · intro u _ v _ hcu hcv hadj
      simp only [decide_eq_false_iff_not] at hcu hcv
      rw [cdp_adj] at hadj
      rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
      · exact hcu h
      · exact hcv h
  · intro h; exact (cdp_ds_iff x).2 h.2

end Pnp.Karp.SplitCDS
