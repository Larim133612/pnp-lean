import Pnp.Karp.RPPRedA
import Pnp.Karp.RPPRedB

/-!
# RURAL POSTMAN (unit lengths): correctness of the reduction from HAMILTONIAN CYCLE

`uham_iff_rpp`: `w ∈ UHamLang ↔ RPPI w ∈ RPPLang`.  A Hamiltonian cycle `σ` gives the walk
`τ_i = 2 σ_{i/2} + i % 2` of length `2N`; conversely the gadget sequence `τ_i / 2` of a covering
walk of length `≤ 2N` yields a Hamiltonian cycle (`rr_core`, `Pnp/Karp/RPPRedB.lean`).
-/

namespace Pnp.Karp.RPP

open Pnp.CookLevin SatSym Pnp.Karp.Ham

theorem rr_getD_lt {n : ℕ} {σ : List ℕ} (hp : σ.Perm (List.range n)) (i : ℕ) (hi : i < σ.length) :
    σ.getD i 0 < n := by
  apply List.mem_range.1
  refine hp.subset ?_
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → RURAL POSTMAN. -/
theorem uham_iff_rpp (w : List SatSym) : UHamLang w ↔ RPPLang (RPPI w) := by
  unfold UHamLang RPPLang IsHamCycle
  rw [rr_clauses]
  simp only [List.length_map, List.length_range]
  constructor
  · rintro ⟨h3, σ, hp, hc⟩
    have hlen : σ.length = (clauses w).length := by simpa using hp.length_eq
    have hσ : ∀ k < (clauses w).length, σ.getD k 0 < (clauses w).length :=
      fun k hk => rr_getD_lt hp k (hlen ▸ hk)
    have hτ : ∀ i < 2 * (clauses w).length,
        ((List.range (2 * (clauses w).length)).map
          (fun i => 2 * σ.getD (i / 2) 0 + i % 2)).getD i 0 = 2 * σ.getD (i / 2) 0 + i % 2 := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    refine ⟨(List.range (2 * (clauses w).length)).map (fun i => 2 * σ.getD (i / 2) 0 + i % 2),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg List.length h
      rw [List.length_map, List.length_range, List.length_nil] at this; omega
    · rw [if_pos h3]; simp
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hi
      have := hσ (i / 2) (by omega)
      omega
    · intro i hi
      simp only [List.length_map, List.length_range] at hi ⊢
      have hj := Nat.mod_lt (i + 1) (by omega : 0 < 2 * (clauses w).length)
      rw [hτ i hi, hτ _ hj]
      have hs := hσ (i / 2) (by omega)
      have hs' := hσ ((i + 1) % (2 * (clauses w).length) / 2) (by omega)
      rw [rr_isEdge w (by omega) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with he | ho
      · have e1 : (i + 1) % (2 * (clauses w).length) = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [e1, show (i + 1) / 2 = i / 2 by omega]
        refine ⟨by omega, Or.inl (by omega)⟩
      · have e1 : (i + 1) % (2 * (clauses w).length) = 2 * ((i / 2 + 1) % (clauses w).length) := by
          rw [← Nat.mul_mod_mul_left, show 2 * (i / 2 + 1) = i + 1 by omega]
        rw [e1, show 2 * ((i / 2 + 1) % (clauses w).length) / 2 =
          (i / 2 + 1) % (clauses w).length by omega,
          show 2 * ((i / 2 + 1) % (clauses w).length) % 2 = 0 by omega]
        have hadj := hc (i / 2) (by omega)
        rw [hlen] at hadj
        have hne : σ.getD (i / 2) 0 ≠ σ.getD ((i / 2 + 1) % (clauses w).length) 0 := by
          intro h
          have hnd := hp.nodup_iff.2 List.nodup_range
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by
            rw [hlen]; exact Nat.mod_lt _ (by omega))] at h
          have := (hnd.getElem_inj_iff).1 h
          have h4 := Nat.mod_lt (i / 2 + 1) (by omega : 0 < (clauses w).length)
          by_cases hk : i / 2 + 1 < (clauses w).length
          · rw [Nat.mod_eq_of_lt hk] at this; omega
          · rw [show i / 2 + 1 = (clauses w).length by omega, Nat.mod_self] at this; omega
        refine ⟨by omega, Or.inr ?_⟩
        rw [ho, show (2 * σ.getD (i / 2) 0 + 1) / 2 = σ.getD (i / 2) 0 by omega,
          show (2 * σ.getD ((i / 2 + 1) % (clauses w).length) 0 + 0) / 2 =
            σ.getD ((i / 2 + 1) % (clauses w).length) 0 by omega]
        exact hadj
    · intro u hu v hv hr
      rw [rr_isReq w hu hv] at hr
      have hx : u / 2 ∈ σ := hp.symm.subset (List.mem_range.2 (by omega))
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hx
      have hk' : k < (clauses w).length := by omega
      have hkd : σ.getD k 0 = u / 2 := by rw [List.getD_eq_getElem _ _ hk, hke]
      refine ⟨2 * k, by simp; omega, ?_⟩
      simp only [List.length_map, List.length_range]
      rw [hτ _ (by omega), Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 * (clauses w).length),
        hτ _ (by omega), show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, hkd]
      omega
  · rintro ⟨τ, hne, hlenB, hlt, hedge, hreq⟩
    by_cases h3 : 3 ≤ (clauses w).length
    swap
    · rw [if_neg h3] at hlenB
      exact absurd (List.length_eq_zero_iff.1 (by simpa using hlenB)) hne
    refine ⟨h3, ?_⟩
    rw [if_pos h3, List.length_replicate] at hlenB
    have hL0 : 0 < τ.length := List.length_pos_iff.2 hne
    have hmem : ∀ j, τ.getD j 0 < 2 * (clauses w).length := by
      intro j
      by_cases hj : j < τ.length
      · rw [List.getD_eq_getElem _ _ hj]; exact hlt _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    refine rr_core (g := fun i => τ.getD (i % τ.length) 0 / 2) (L := τ.length) (by omega) hlenB
      (fun i => by simp only [Nat.mod_mod]) (fun i => by have := hmem (i % τ.length); omega)
      (fun v hv => ?_) (fun i hi => ?_)
    · obtain ⟨i, hi, h⟩ := hreq (2 * v) (by omega) (2 * v + 1) (by omega)
        ((rr_isReq w (by omega) (by omega)).2 ⟨by omega, by omega⟩)
      refine ⟨i, hi, ?_⟩
      simp only [Nat.mod_eq_of_lt hi]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
    · have he := hedge (i % τ.length) (Nat.mod_lt _ hL0)
      rw [Nat.mod_add_mod, rr_isEdge w (hmem _) (hmem _)] at he
      exact he.2.resolve_left hi

end Pnp.Karp.RPP
