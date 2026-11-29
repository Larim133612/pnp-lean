import Pnp.Karp.PathPartRedB
import Pnp.Karp.PathPartRedC
import Pnp.Karp.ThreeDMNPC

/-!
# PARTITION INTO PATHS OF LENGTH 2: the instance `PPI w` is a yes-instance iff `w` is satisfiable

For X3C data `(N, rs)` (rows of length `N` with exactly three `pos`), `pp_iff` shows that an
exact cover exists iff the graph `PPW N rs` (`Pnp/Karp/PathPart.lean`) can be partitioned into
paths of length `2`.

* (⇒, `ppr_fwd`, `Pnp/Karp/PathPartRedC.lean`) the class map `ptr_cl` of PARTITION INTO
  TRIANGLES: each element with the port and leaf of the corner of its selected triple, the core
  path of each selected gadget, and each corner (port, leaf, core) of an unselected gadget.
* (⇐, `ppr_bwd`, `Pnp/Karp/PathPartRedB.lean`) a leaf forces its port to be the centre of its
  class; the cores not with their ports form the core path, so the three corners of a gadget are
  free together; triple `i` is selected iff corner `0` is free, and then each element lies in
  the class of exactly one port of a selected triple.
-/

namespace Pnp.Karp.PathPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.PartTri

theorem pp_iff (N : ℕ) (rs : List (List SatSym))
    (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3) :
    (∃ y : List Bool, ∀ p < N, covC rs y p = 1) ↔ PPLang (PPW N rs) :=
  ⟨fun ⟨y, hy⟩ => ppr_fwd N rs hrs y hy, ppr_bwd N rs hrs⟩

/-- **X3C ≤ PARTITION INTO PATHS OF LENGTH 2** on the reduction instances. -/
theorem ppr_x3c_iff_pp (w : List SatSym) : X3CLang (X3I w) ↔ PPLang (PPI w) := by
  have hc : clauses (X3I w) = List.replicate (3 * qB w) zero :: triRows w := by
    rw [X3I, dr_clauses]
  have hP : PPI w = PPW (3 * qB w) (triRows w) := by
    rw [PPI, ppT, hc]; simp only [List.length_replicate]
  rw [hP, ← pp_iff _ _ (SetCover.sr_rows w)]
  constructor
  · rintro ⟨u, rs, hc', -, y, hy⟩
    rw [hc] at hc'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
    exact ⟨y, fun p hp => hy p (by simpa using hp)⟩
  · rintro ⟨y, hy⟩
    refine ⟨_, _, hc, fun r hr => ?_, y, fun p hp => hy p (by simpa using hp)⟩
    rw [List.length_replicate]; exact SetCover.sr_rows w r hr

/-- The PARTITION INTO PATHS OF LENGTH 2 reduction is correct. -/
theorem sat_iff_pp (w : List SatSym) : SATLang w ↔ PPLang (PPI w) :=
  (sat_iff_x3c w).trans (ppr_x3c_iff_pp w)

end Pnp.Karp.PathPart
