import Pnp.Karp.PartTriRedD
import Pnp.Karp.PartTriRedE
import Pnp.Karp.ThreeDMNPC

/-!
# PARTITION INTO TRIANGLES: the instance `PTI w` is a yes-instance iff `w` is satisfiable

For X3C data `(N, rs)` (rows of length `N` with exactly three `pos`), `ptr_iff` shows that an
exact cover exists iff the graph `PTW N rs` (Garey–Johnson's gadget, `Pnp/Karp/PartTri.lean`)
can be partitioned into triangles.

* (⇒, `ptr_fwd`, `Pnp/Karp/PartTriRedE.lean`) the class map `ptr_cl` puts each element `e` with
  the corner pair of the unique selected triple containing it, the central triangle of each
  selected gadget together, and each corner of an unselected gadget together.
* (⇐, `ptr_bwd`, `Pnp/Karp/PartTriRedD.lean`) a triple is selected iff `g + 2` and `g + 5` share a
  class; the neighbourhoods (`Pnp/Karp/PartTriRedC.lean`) force a selected gadget to pair each
  element with its corner and an unselected one to keep its corners to itself.
-/

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

theorem ptr_iff (N : ℕ) (rs : List (List SatSym))
    (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3) :
    (∃ y : List Bool, ∀ p < N, covC rs y p = 1) ↔ PTLang (PTW N rs) :=
  ⟨fun ⟨y, hy⟩ => ptr_fwd N rs hrs y hy, ptr_bwd N rs hrs⟩

/-- **X3C ≤ PARTITION INTO TRIANGLES** on the reduction instances. -/
theorem ptr_x3c_iff_pt (w : List SatSym) : X3CLang (X3I w) ↔ PTLang (PTI w) := by
  have hc : clauses (X3I w) = List.replicate (3 * qB w) zero :: triRows w := by
    rw [X3I, dr_clauses]
  have hP : PTI w = PTW (3 * qB w) (triRows w) := by
    rw [PTI, ptT, hc]; simp only [List.length_replicate]
  rw [hP, ← ptr_iff _ _ (SetCover.sr_rows w)]
  constructor
  · rintro ⟨u, rs, hc', -, y, hy⟩
    rw [hc] at hc'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
    exact ⟨y, fun p hp => hy p (by simpa using hp)⟩
  · rintro ⟨y, hy⟩
    refine ⟨_, _, hc, fun r hr => ?_, y, fun p hp => hy p (by simpa using hp)⟩
    rw [List.length_replicate]; exact SetCover.sr_rows w r hr

/-- The PARTITION INTO TRIANGLES reduction is correct. -/
theorem sat_iff_pt (w : List SatSym) : SATLang w ↔ PTLang (PTI w) :=
  (sat_iff_x3c w).trans (ptr_x3c_iff_pt w)

end Pnp.Karp.PartTri
