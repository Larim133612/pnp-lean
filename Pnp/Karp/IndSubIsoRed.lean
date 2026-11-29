import Pnp.Karp.IndSubIso
import Pnp.Karp.SubIsoRed

/-!
# INDUCED SUBGRAPH ISOMORPHISM: correctness of the reduction

The SUBGRAPH ISOMORPHISM instance `siT x` has the complete pattern `K_k` (`sir_clauses`,
`sir_ent_complete`), so on it the induced condition coincides with the subgraph condition
(`isr_si_iff_isi`); with `SubIso.sat_iff_si` this gives `sat_iff_isi`.
-/

namespace Pnp.Karp.IndSubIso

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubIso

theorem isr_si_iff_isi (x : List SatSym) : SILang (siT x) ↔ ISILang (siT x) := by
  unfold SILang ISILang siT
  have hsep := sep_not_mem_clauses x
  generalize hc : clauses x = c at hsep
  rcases c with _ | ⟨kr, rows⟩
  · simp [clauses, clausesAux]
  have hrows : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
  rw [sir_clauses kr rows hrows]
  rw [List.cons_append]; dsimp only; simp only [List.length_replicate]
  have ht : (List.replicate kr.length (List.replicate kr.length pos) ++ rows).take kr.length =
      List.replicate kr.length (List.replicate kr.length pos) := by simp
  rw [ht]
  refine exists_congr fun f => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
    forall_congr' fun hj => forall_congr' fun _ => ?_
  rw [sir_ent_complete _ _ _ hi hj]
  simp

theorem sat_iff_isi (w : List SatSym) : SATLang w ↔ ISILang (SubIso.SII w) :=
  (sat_iff_si w).trans (isr_si_iff_isi (G w))

end Pnp.Karp.IndSubIso
