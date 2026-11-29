import Pnp.Karp.BiConn
import Pnp.Karp.DegConnRed

/-!
# MINIMUM 2-CONNECTED SUBGRAPH: correctness of the reduction from HAMILTONIAN CYCLE

`uham_iff_bc`: `x ∈ UHamLang ↔ BCI x ∈ BCLang`.

*Forward:* the `n` edges `{σᵢ, σᵢ₊₁}` of a Hamiltonian cycle (`n ≥ 3`) are distinct; removing
`z = σₖ`, the vertices `σ_{k+1}, …, σ_{k+n-1}` (indices mod `n`) still form a path.

*Backward:* every vertex has two distinct neighbours (one avoiding any given vertex), so all
degrees are `≥ 2`; the degrees sum to `2|E'| ≤ 2n` (`dcr_sum_deg`), so all degrees are `2`, and
the connected 2-regular graph is a Hamiltonian cycle (`dcr_ham_of_regular`).
-/

namespace Pnp.Karp.BiConn

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.HamComp Pnp.Karp.DegConn

theorem bcr_clauses (x : List SatSym) :
    clauses (BCI x) = List.replicate (clauses x).length zero :: clauses x := by
  have e : BCI x = List.replicate (clauses x).length zero ++ sep :: x := by simp [BCI]
  rw [e, clauses, Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp [List.mem_replicate])]
  rfl

theorem bcr_mod2 {m n : ℕ} (h : m < 2 * n) : m % n = if m < n then m else m - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bcr_rtg_symm {E : Finset (ℕ × ℕ)} {z a b : ℕ}
    (h : Relation.ReflTransGen (linkAv E z) a b) : Relation.ReflTransGen (linkAv E z) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨dcr_link_symm hbc.1, hbc.2.2, hbc.2.1⟩ ih

theorem bcr_first_step {r : ℕ → ℕ → Prop} {a b : ℕ} (h : Relation.ReflTransGen r a b)
    (hab : a ≠ b) : ∃ c, r a c := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨c, hc, _⟩
  · exact absurd e hab
  · exact ⟨c, hc⟩

theorem bcr_deg_two {E : Finset (ℕ × ℕ)} {v a b : ℕ} (hab : a ≠ b) (ha : link E v a)
    (hb : link E v b) : 2 ≤ deg E v := by
  unfold deg
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
  exact Finset.one_lt_card.2 ⟨_, Finset.mem_filter.2 ⟨ha, by simp⟩, _,
    Finset.mem_filter.2 ⟨hb, by simp⟩, fun e => hab (by simp only [Prod.mk.injEq] at e; omega)⟩

theorem bcr_fwd (x : List SatSym) (h3 : 3 ≤ (clauses x).length) {σ : List ℕ}
    (hσ : IsHamCycle (clauses x).length (adjU x) σ) : BCLang (BCI x) := by
  classical
  unfold BCLang; rw [bcr_clauses]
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
  set E' := (Finset.range n).image f with hE'
  have hlink : ∀ i < n, link E' (σ.getD i 0) (σ.getD ((i + 1) % n) 0) := by
    intro i hi
    have hfi : f i ∈ E' := Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    simp only [f] at hfi
    rcases le_total (σ.getD i 0) (σ.getD ((i + 1) % n) 0) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hfi; exact Or.inl hfi
    · rw [min_eq_right hle, max_eq_left hle] at hfi; exact Or.inr hfi
  refine ⟨h3, E', ?_, ?_, ?_⟩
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
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := dcr_mem_getD (hperm.symm.subset (List.mem_range.2 hz))
    rw [hl] at hk
    have hneq : ∀ d, 1 ≤ d → d < n → σ.getD ((k + d) % n) 0 ≠ σ.getD k 0 := by
      intro d h1 h2 e
      have := hinj _ _ (Nat.mod_lt _ (by omega)) hk e
      rw [bcr_mod2 (by omega : k + d < 2 * n)] at this
      split_ifs at this <;> omega
    have hpath : ∀ d, 1 ≤ d → d < n → Relation.ReflTransGen (linkAv E' (σ.getD k 0))
        (σ.getD ((k + 1) % n) 0) (σ.getD ((k + d) % n) 0) := by
      intro d h1 h2
      induction d with
      | zero => omega
      | succ d ih =>
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact Relation.ReflTransGen.refl
        refine (ih hd (by omega)).tail ⟨?_, hneq d hd (by omega), hneq (d + 1) h1 h2⟩
        have := hlink _ (Nat.mod_lt (k + d) (by omega : 0 < n))
        have e : ((k + d) % n + 1) % n = (k + (d + 1)) % n := by
          rw [← Nat.add_assoc, Nat.add_mod (k + d) 1 n, Nat.mod_eq_of_lt (show 1 < n by omega)]
        rwa [e] at this
    have hrep : ∀ a < n, a ≠ k → ∃ d, 1 ≤ d ∧ d < n ∧ (k + d) % n = a := by
      intro a ha hak
      rcases lt_or_gt_of_ne hak with h | h
      · refine ⟨a + n - k, by omega, by omega, ?_⟩
        rw [bcr_mod2 (by omega)]; split_ifs <;> omega
      · refine ⟨a - k, by omega, by omega, ?_⟩
        rw [bcr_mod2 (by omega)]; split_ifs <;> omega
    intro u hu v hv hu' hv'
    obtain ⟨a, ha, rfl⟩ := dcr_mem_getD (hperm.symm.subset (List.mem_range.2 hu))
    obtain ⟨b, hb, rfl⟩ := dcr_mem_getD (hperm.symm.subset (List.mem_range.2 hv))
    rw [hl] at ha hb
    obtain ⟨da, hda1, hda2, rfl⟩ := hrep a ha (fun e => hu' (by rw [e]))
    obtain ⟨db, hdb1, hdb2, rfl⟩ := hrep b hb (fun e => hv' (by rw [e]))
    exact (bcr_rtg_symm (hpath da hda1 hda2)).trans (hpath db hdb1 hdb2)

theorem bcr_bwd (x : List SatSym) (h : BCLang (BCI x)) : UHamLang x := by
  unfold BCLang at h; rw [bcr_clauses] at h
  obtain ⟨h3, E, hE, hK, hcon⟩ := h
  simp only [List.length_replicate] at hK
  set n := (clauses x).length with hn
  have hE' : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n := fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  have hE1 : ∀ e ∈ E, e.1 < e.2 := fun e he => (hE e he).1
  have hthird : ∀ a b, ∃ c < n, c ≠ a ∧ c ≠ b := by
    intro a b
    rcases (by omega : (0 ≠ a ∧ 0 ≠ b) ∨ (1 ≠ a ∧ 1 ≠ b) ∨ (2 ≠ a ∧ 2 ≠ b)) with h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  have hd1 : ∀ v < n, 2 ≤ deg E v := by
    intro v hv
    obtain ⟨w, hw, hwv, -⟩ := hthird v v
    obtain ⟨u, hu, huv, huw⟩ := hthird v w
    obtain ⟨a, ha⟩ := bcr_first_step (hcon w hw v hv u hu (Ne.symm hwv) huw) (Ne.symm huv)
    have hva : v ≠ a := by
      intro e; subst e; exact dcr_link_irrefl hE1 _ ha.1
    obtain ⟨b, hb⟩ := bcr_first_step
      (hcon a (dcr_link_lt hE' ha.1) v hv w hw hva (Ne.symm ha.2.2)) (Ne.symm hwv)
    exact bcr_deg_two (fun e => hb.2.2 e.symm) ha.1 hb.1
  have hsum := dcr_sum_deg hE'
  have hd2 : ∀ v < n, deg E v ≤ 2 := by
    intro v hv
    by_contra hc
    have : ∑ _v ∈ Finset.range n, 2 < ∑ v ∈ Finset.range n, deg E v :=
      Finset.sum_lt_sum (fun v hv => hd1 v (Finset.mem_range.1 hv))
        ⟨v, Finset.mem_range.2 hv, by omega⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  have hconn : ∀ u < n, ∀ v < n, Relation.ReflTransGen (link E) u v := by
    intro u hu v hv
    obtain ⟨z, hz, hzu, hzv⟩ := hthird u v
    exact Relation.ReflTransGen.mono (fun a b h => h.1)
      (hcon z hz u hu v hv (Ne.symm hzu) (Ne.symm hzv))
  obtain ⟨σ, hperm, hcyc⟩ := dcr_ham_of_regular (by omega) hE' hd2 hd1 hconn
  refine ⟨h3, σ, hperm, fun i hi => ?_⟩
  rcases hcyc i hi with h | h
  · exact (dcr_adjM x _ _).1 (hE _ h).2.2
  · exact Or.symm ((dcr_adjM x _ _).1 (hE _ h).2.2)

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → MINIMUM 2-CONNECTED SUBGRAPH. -/
theorem uham_iff_bc (x : List SatSym) : UHamLang x ↔ BCLang (BCI x) :=
  ⟨fun ⟨h3, _, hσ⟩ => bcr_fwd x h3 hσ, bcr_bwd x⟩

end Pnp.Karp.BiConn
