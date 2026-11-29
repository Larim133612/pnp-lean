import Pnp.Karp.ShortWtProgA
import Pnp.Karp.ShortWtProgC

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH: the reduction program, PARTITION ≤ₚ SW-PATH

`SWI = swp_G ∘ swp_H`: stage 1 (`Pnp/Karp/ShortWtProgA.lean`) prints the bound row
`half as` in front of the rows `as`; stage 2 (`Pnp/Karp/ShortWtProgB.lean`,
`Pnp/Karp/ShortWtProgC.lean`) prints the graph.  Both are polynomial-time computable, and
`part_le_sw_of` composes them (`Pnp.TM2Comp.comp`).
-/

namespace Pnp.Karp.ShortWt

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.Partition

theorem swp_sep_half (as : List (List SatSym)) : sep ∉ half as := by
  intro h
  have h' := List.mem_of_mem_tail h
  simp only [toRow, List.mem_map] at h'
  obtain ⟨b, _, hb⟩ := h'
  cases b <;> simp at hb

theorem swp_clauses_H (w : List SatSym) : clauses (swp_H w) = half (clauses w) :: clauses w := by
  unfold swp_H
  refine Pnp.Karp.Clique.clauses_flatMap _ ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact swp_sep_half _
  · exact sep_not_mem_clauses w c hc

theorem swp_SWI_eq (w : List SatSym) : SWI w = swp_G (swp_H w) := by
  rw [swp_G, swp_clauses_H]
  rfl

/-- **PARTITION ≤ₚ SHORTEST WEIGHT-CONSTRAINED PATH** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `SWI`. -/
theorem part_le_sw_of (h : ∀ w, PartLang w ↔ SWLang (SWI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PartLang SWLang := by
  obtain ⟨hH⟩ := swp_H_computable
  obtain ⟨hG⟩ := swp_G_computable
  have e : swp_G ∘ swp_H = SWI := funext fun w => (swp_SWI_eq w).symm
  exact ⟨swp_G ∘ swp_H, Pnp.TM2Comp.comp hH hG, fun w => by rw [e]; exact h w⟩

end Pnp.Karp.ShortWt
