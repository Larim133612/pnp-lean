import Pnp.Karp.GraphPartRedD

/-!
# GRAPH PARTITIONING: correctness of the reduction from unary 3-PARTITION

* `gpr_tpu_of`: for the instances `u = TPUI w` (bounds `tpui_wf`, total `m B` by `tpu_total`) a graph
  partition of `gpT u` is a 3-partition (`gpr_bwd`; stated for a variable `u`, since
  elaborating a hypothesis `GPLang (GPI w)` unfolds the `match` on its rows far too eagerly);
* `sat_iff_gp`: `SATLang w ↔ GPLang (GPI w)` (with `sat_iff_tpu` and `gpr_fwd`).
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.BinPacking
  Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-- For the instances `u = TPUI w`, a graph partition of `gpT u` is a 3-partition. -/
theorem gpr_tpu_of (w u : List SatSym) (hu : u = TPUI w) (h : GPLang (gpT u)) : TPULang u := by
  obtain ⟨hcl, hmod, hbd⟩ := tpui_wf w
  rw [← hu] at hcl
  have htot := tpu_total (qB w) (tris w) (dr_tris_lt w)
  have hE := tpf_len_els (qB w) (tris w)
  refine gpr_bwd u ((els (qB w) (tris w)).map
      (fun x => uRow (uval (qB w) (mT (qB w) (tris w)) x))) (uRow (uB (mT (qB w) (tris w)))) hcl
    (by rw [List.length_map]; exact hmod) ?_ ?_ h
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [tpu_uRow_len, tpu_uRow_len]
    exact hbd x hx
  · simp only [List.map_map, Function.comp_def, List.length_map, tpu_uRow_len]
    rw [show (els (qB w) (tris w)).length / 3 = 4 * (tris w).length + 3 * qB w by omega, ← htot]

/-- **GRAPH PARTITIONING** (unary): the reduction is correct. -/
theorem sat_iff_gp (w : List SatSym) : SATLang w ↔ GPLang (GPI w) := by
  rw [sat_iff_tpu]
  unfold GPI
  exact ⟨gpr_fwd _, gpr_tpu_of w _ rfl⟩

end Pnp.Karp.GraphPart
