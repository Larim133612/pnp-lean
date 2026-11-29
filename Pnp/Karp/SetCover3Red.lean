import Pnp.Karp.SetCover3
import Pnp.Karp.SetCoverNPC

/-!
# SET COVER with sets of size ≤ 3: correctness of the reduction instance

`SCI w` (M47) has triple rows with exactly three `pos` entries, so the size bound holds
automatically and `S3CLang (SCI w) ↔ SCLang (SCI w)`.
-/

namespace Pnp.Karp.SetCover3

open Pnp.CookLevin SatSym Pnp.Karp.SetCover

theorem s3r_rows (w : List SatSym) :
    ∀ r ∈ (clauses (SCI w)).drop 2, r.count pos ≤ 3 := by
  intro r hr
  rw [sr_clauses] at hr
  simp only [List.drop_succ_cons, List.drop_zero] at hr
  exact (sr_rows w r hr).2.le

/-- **SAT ≤ SET COVER (sets of size ≤ 3)** on the reduction instance. -/
theorem sat_iff_s3c (w : List SatSym) : SATLang w ↔ S3CLang (SCI w) :=
  (sat_iff_sc w).trans ⟨fun h => ⟨s3r_rows w, h⟩, fun h => h.2⟩

end Pnp.Karp.SetCover3
