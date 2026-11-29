import Pnp.Karp.HamComp

/-!
# HAMILTONIAN CYCLE is HAMILTONIAN COMPLETION with `K = 0`

`HCI x = sep :: x` has rows `[] :: clauses x`; an ordering without gaps is a Hamiltonian cycle.
-/

namespace Pnp.Karp.HamComp

open Pnp.CookLevin SatSym Pnp.Karp.Ham

theorem hcx_clauses_sep (x : List SatSym) : clauses (sep :: x) = [] :: clauses x := by
  simp [clauses, clausesAux]

theorem hcx_adjM_clauses (x : List SatSym) (u v : ℕ) : adjM (clauses x) u v ↔ adjU x u v :=
  Iff.rfl

theorem hcx_gaps_zero (M : List (List SatSym)) (σ : List ℕ) :
    gaps M σ ≤ 0 ↔ ∀ i < σ.length, adjM M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0) := by
  unfold gaps
  rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp only [List.mem_range, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_not]

/-- **HAMILTONIAN CYCLE ↔ HAMILTONIAN COMPLETION** of `HCI x`. -/
theorem uham_iff_hc (x : List SatSym) : UHamLang x ↔ HCLang (HCI x) := by
  unfold UHamLang HCLang HCI IsHamCycle
  rw [hcx_clauses_sep]
  simp only [List.length_nil]
  constructor
  · rintro ⟨h3, σ, hp, ha⟩
    exact ⟨h3, σ, hp, (hcx_gaps_zero _ _).2 ha⟩
  · rintro ⟨h3, σ, hp, ha⟩
    exact ⟨h3, σ, hp, (hcx_gaps_zero _ _).1 ha⟩

end Pnp.Karp.HamComp
