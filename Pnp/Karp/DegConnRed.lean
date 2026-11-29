import Pnp.Karp.DegConnRedA

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH: correctness of the reduction from HAMILTONIAN CYCLE

`uham_iff_dc`: `x ∈ UHamLang ↔ DCI x ∈ DCLang`.

*Forward:* the `n` edges `{σᵢ, σᵢ₊₁}` of a Hamiltonian cycle (`n ≥ 3`) are distinct, every
vertex lies on exactly two of them, and they connect the vertices along `σ`.

*Backward:* the degrees sum to `2|E'|` (`dcr_sum_deg`), so `max n 3 ≤ |E'| ≤ n`; hence `n ≥ 3`
and every degree is exactly `2`; a longest path closes up into a Hamiltonian cycle
(`dcr_ham_of_regular`).
-/

namespace Pnp.Karp.DegConn

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.HamComp

theorem dcr_clauses (x : List SatSym) :
    clauses (DCI x) = [zero, zero] :: List.replicate (max (clauses x).length 3) zero ::
      clauses x := by
  have e : DCI x = [zero, zero] ++ sep ::
      (List.replicate (max (clauses x).length 3) zero ++ sep :: x) := by simp [DCI]
  rw [e, clauses, Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp [List.mem_replicate])]
  rfl

theorem dcr_adjM (x : List SatSym) (u v : ℕ) : adjM (clauses x) u v ↔ adjU x u v := Iff.rfl

theorem dcr_fwd (x : List SatSym) (h3 : 3 ≤ (clauses x).length) {σ : List ℕ}
    (hσ : IsHamCycle (clauses x).length (adjU x) σ) : DCLang (DCI x) := by
  classical
  unfold DCLang; rw [dcr_clauses]
  set n := (clauses x).length with hn
  obtain ⟨hperm, hadj⟩ := hσ
  have hl : σ.length = n := by rw [hperm.length_eq, List.length_range]
  rw [hl] at hadj
  have hnd : σ.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlt : ∀ i < n, σ.getD i 0 < n := fun i hi =>
    List.mem_range.1 (hperm.subset (dcr_getD_mem (by omega)))
  have hinj : ∀ i j, i < n → j < n → σ.getD i 0 = σ.getD j 0 → i = j :=
    fun i j hi hj h => dcr_getD_inj hnd (by omega) (by omega) h
  have hsm : ∀ i < n, (i + 1) % n < n := fun i _ => Nat.mod_lt _ (by omega)
  have hne : ∀ i < n, σ.getD i 0 ≠ σ.getD ((i + 1) % n) 0 := by
    intro i hi e
    have := hinj _ _ hi (hsm i hi) e
    rw [dcr_succ_mod hi] at this; split_ifs at this <;> omega
  let f : ℕ → ℕ × ℕ := fun i =>
    (min (σ.getD i 0) (σ.getD ((i + 1) % n) 0), max (σ.getD i 0) (σ.getD ((i + 1) % n) 0))
  have hfinj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj e
    simp only [f, Prod.mk.injEq] at e
    have hi' := hne i hi
    have hj' := hne j hj
    have hsi := dcr_succ_mod hi
    have hsj := dcr_succ_mod hj
    rcases (by omega : (σ.getD i 0 = σ.getD j 0) ∨
        (σ.getD i 0 = σ.getD ((j + 1) % n) 0 ∧ σ.getD ((i + 1) % n) 0 = σ.getD j 0)) with
      e1 | ⟨e1, e2⟩
    · exact hinj _ _ hi hj e1
    · have a1 := hinj _ _ hi (hsm j hj) e1
      have a2 := hinj _ _ (hsm i hi) hj e2
      split_ifs at hsi hsj <;> omega
  refine ⟨(Finset.range n).image f, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_range] at hi
    have := hne i hi
    have a1 := hlt i hi
    have a2 := hlt _ (hsm i hi)
    refine ⟨by simp only [f]; omega, by simp only [f]; omega, ?_⟩
    rw [dcr_adjM]
    have ha := hadj i hi
    simp only [f]
    rcases le_total (σ.getD i 0) (σ.getD ((i + 1) % n) 0) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact ha
    · rw [min_eq_right hle, max_eq_left hle]; exact Or.symm ha
  · rw [Finset.card_image_of_injOn (fun i hi j hj e =>
      hfinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) e), Finset.card_range]
    simp only [List.length_replicate]; omega
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := dcr_mem_getD (hperm.symm.subset (List.mem_range.2 hv))
    rw [hl] at hk
    let k' := if k = 0 then n - 1 else k - 1
    have hk' : k' < n := by simp only [k']; split_ifs <;> omega
    have hk's : (k' + 1) % n = k := by
      rw [dcr_succ_mod hk']; simp only [k']; split_ifs <;> omega
    have hsub : ((Finset.range n).image f).filter (fun e => e.1 = σ.getD k 0 ∨
        e.2 = σ.getD k 0) ⊆ {f k, f k'} := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨he, hv'⟩ := he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : σ.getD i 0 = σ.getD k 0 ∨ σ.getD ((i + 1) % n) 0 = σ.getD k 0 := by
        simp only [f] at hv'; omega
      rcases this with e | e
      · left; rw [hinj _ _ hi hk e]
      · right
        have := hinj _ _ (hsm i hi) hk e
        rw [← hk's] at this
        have hsi := dcr_succ_mod hi
        have hsk := dcr_succ_mod hk'
        rw [show i = k' by split_ifs at hsi hsk <;> omega]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · -- connectivity along `σ`
    have hpath : ∀ i < n, Relation.ReflTransGen (link ((Finset.range n).image f))
        (σ.getD 0 0) (σ.getD i 0) := by
      intro i hi
      induction i with
      | zero => exact Relation.ReflTransGen.refl
      | succ i ih =>
        refine (ih (by omega)).tail ?_
        have hfi : f i ∈ (Finset.range n).image f :=
          Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
        have hs : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hi
        simp only [f, hs] at hfi
        rcases le_total (σ.getD i 0) (σ.getD (i + 1) 0) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hfi; exact Or.inl hfi
        · rw [min_eq_right hle, max_eq_left hle] at hfi; exact Or.inr hfi
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := dcr_mem_getD (hperm.symm.subset (List.mem_range.2 hu))
    obtain ⟨b, hb, rfl⟩ := dcr_mem_getD (hperm.symm.subset (List.mem_range.2 hv))
    rw [hl] at ha hb
    exact (dcr_rtg_symm (hpath a ha)).trans (hpath b hb)

theorem dcr_bwd (x : List SatSym) (h : DCLang (DCI x)) : UHamLang x := by
  unfold DCLang at h; rw [dcr_clauses] at h
  obtain ⟨E, hE, hK, hdeg, hcon⟩ := h
  simp only [List.length_replicate, List.length_cons, List.length_nil] at hK hdeg
  set n := (clauses x).length with hn
  have hE' : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n := fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  have hsum := dcr_sum_deg hE'
  have hle : ∑ v ∈ Finset.range n, deg E v ≤ ∑ _v ∈ Finset.range n, 2 :=
    Finset.sum_le_sum fun v hv => hdeg v (Finset.mem_range.1 hv)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have h3 : 3 ≤ n := by omega
  have hd1 : ∀ v < n, 2 ≤ deg E v := by
    intro v hv
    by_contra hc
    have : ∑ v ∈ Finset.range n, deg E v < ∑ _v ∈ Finset.range n, 2 :=
      Finset.sum_lt_sum (fun v hv => hdeg v (Finset.mem_range.1 hv))
        ⟨v, Finset.mem_range.2 hv, by omega⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  obtain ⟨σ, hperm, hcyc⟩ := dcr_ham_of_regular (by omega) hE' hdeg hd1 hcon
  refine ⟨h3, σ, hperm, fun i hi => ?_⟩
  rcases hcyc i hi with h | h
  · exact (dcr_adjM x _ _).1 (hE _ h).2.2
  · exact Or.symm ((dcr_adjM x _ _).1 (hE _ h).2.2)

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → DEGREE-BOUNDED CONNECTED SUBGRAPH. -/
theorem uham_iff_dc (x : List SatSym) : UHamLang x ↔ DCLang (DCI x) :=
  ⟨fun ⟨h3, _, hσ⟩ => dcr_fwd x h3 hσ, dcr_bwd x⟩

end Pnp.Karp.DegConn
