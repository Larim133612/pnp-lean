import Pnp.Karp.DegConnVerE

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP: the spanning tree part (connectivity)

The last part of the verifier is the DEGREE-CONSTRAINED SPANNING TREE core
(`Pnp/Karp/DegTreeVer.lean`) on the matrix `B` of the chosen entries with the degree bound `n`.

* `dcv_dt_iff`: its answer as the checks `dcv_step` of `Pnp/Karp/DegTreeVerB.lean`;
* `dcv_dt_sound`: an accepted run gives connectivity of the graph of `B` (`adjR`);
* `dcv_bfs`: a breadth-first listing of the vertices reachable from `t₀`;
* `dcv_dt_comp`: conversely, if the graph of `B` (on the vertices `< n`) is connected, a
  certificate of length `n + 2 (n - 1) n²` passes.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

theorem dcv_dt_iff (B : List (List SatSym)) (n : ℕ) (y : Str) :
    dcv_dt B n y = true ↔ n = 0 ∨
      (hv_permOk (dcv_V n n y 0) (dcv_acc (dcv_V n n y) (List.replicate n false) 0) = true ∧
        ∀ i < n - 1, dcv_step B n n y i) := by
  unfold dcv_dt
  rw [Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true]
  have h := dcv_mainF_iff B n n y (n - 1) 0
  rw [show n + 2 * 0 * (n * n) = n by simp] at h
  change dcv_mainF _ _ _ _ _ (hv_orV (hv_tk n y) (List.replicate n false)) [] = true ↔ _ at h
  rw [h]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, fun i hi => h2 i (by omega) (by omega)⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, fun i _ hi => h2 i (by omega)⟩

theorem dcv_adjR_symm (B : List (List SatSym)) (a b : ℕ) (h : adjR B a b) : adjR B b a :=
  h.symm

theorem dcv_dt_sound (B : List (List SatSym)) (n : ℕ) (y : Str) (h : dcv_dt B n y = true) :
    ∀ u < n, ∀ v < n, Relation.ReflTransGen (adjR B) u v := by
  rcases (dcv_dt_iff B n y).1 h with hn | ⟨h0, hs⟩
  · intro u hu; omega
  intro u hu v hv
  obtain ⟨σ, p, hσ, hpar, -⟩ := dcv_sound B n n (by omega) y h0 hs
  have hl : σ.length = n := by simpa using hσ.length_eq
  have hnd : σ.Nodup := hσ.nodup_iff.2 List.nodup_range
  have reach : ∀ i < σ.length, Relation.ReflTransGen (adjR B) (σ.getD 0 0) (σ.getD i 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact Relation.ReflTransGen.refl
      obtain ⟨hm, hadj⟩ := hpar i hi0 hi
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
      rw [List.length_take] at hj
      have hj' : j < i := by omega
      have e : σ.getD j 0 = p (σ.getD i 0) := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hjeq, List.getElem_take]
      exact (ih j hj' (by omega)).tail (by rw [e]; exact dcv_adjR_symm _ _ _ hadj)
  have hmem : ∀ x < n, ∃ i < σ.length, σ.getD i 0 = x := by
    intro x hx
    have : x ∈ σ := hσ.symm.subset (List.mem_range.2 hx)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 this
    exact ⟨i, hi, by rw [List.getD_eq_getElem]⟩
  obtain ⟨i, hi, rfl⟩ := hmem u hu
  obtain ⟨j, hj, rfl⟩ := hmem v hv
  have hsym : ∀ a b, Relation.ReflTransGen (adjR B) a b → Relation.ReflTransGen (adjR B) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      exact (Relation.ReflTransGen.single (dcv_adjR_symm _ _ _ hab)).trans ih
  exact (hsym _ _ (reach i hi)).trans (reach j hj)

/-- A breadth-first listing of the vertices reachable from `t₀` along `r` (each vertex after
the first is joined by `r` from an earlier one). -/
theorem dcv_bfs (r : ℕ → ℕ → Prop) (n t0 : ℕ) (hr : ∀ a b, r a b → a < n ∧ b < n)
    (ht0 : t0 < n) :
    ∃ σ : List ℕ, σ.getD 0 0 = t0 ∧ 1 ≤ σ.length ∧ σ.Nodup ∧ (∀ x ∈ σ, x < n) ∧
      (∀ i, 1 ≤ i → i < σ.length → ∃ j < i, r (σ.getD j 0) (σ.getD i 0)) ∧
      ∀ y ∈ σ, ∀ z, r y z → z ∈ σ := by
  classical
  suffices H : ∀ (m : ℕ) (σ : List ℕ), n - σ.length = m → σ.getD 0 0 = t0 → 1 ≤ σ.length →
      σ.Nodup → (∀ x ∈ σ, x < n) →
      (∀ i, 1 ≤ i → i < σ.length → ∃ j < i, r (σ.getD j 0) (σ.getD i 0)) →
      ∃ σ : List ℕ, σ.getD 0 0 = t0 ∧ 1 ≤ σ.length ∧ σ.Nodup ∧ (∀ x ∈ σ, x < n) ∧
        (∀ i, 1 ≤ i → i < σ.length → ∃ j < i, r (σ.getD j 0) (σ.getD i 0)) ∧
        ∀ y ∈ σ, ∀ z, r y z → z ∈ σ from
    H _ [t0] rfl rfl (by simp) (by simp) (by simpa using ht0)
      (fun i h1 h2 => by simp at h2; omega)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro σ hm h0 h1 hnd hlt hpar
    by_cases hcl : ∀ y ∈ σ, ∀ z, r y z → z ∈ σ
    · exact ⟨σ, h0, h1, hnd, hlt, hpar, hcl⟩
    push Not at hcl
    obtain ⟨y, hy, z, hyz, hz⟩ := hcl
    have hzn := (hr y z hyz).2
    have hlen : σ.length < n := by
      have hsub : σ.toFinset ⊆ Finset.range n := fun x hx =>
        Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
      have h1 := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at h1
      rcases Nat.lt_or_ge σ.length n with h | h
      · exact h
      · exfalso
        have : σ.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub
          (by rw [List.toFinset_card_of_nodup hnd, Finset.card_range]; exact h)
        exact hz (List.mem_toFinset.1 (this ▸ Finset.mem_range.2 hzn))
    refine ih (n - (σ.length + 1)) (by omega) (σ ++ [z]) (by simp) ?_ (by simp) ?_ ?_ ?_
    · rw [List.getD_append _ _ _ _ (by omega)]; exact h0
    · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton z, fun a ha b hb hab => hz ?_⟩
      rw [List.mem_singleton] at hb
      rw [← hb, ← hab]; exact ha
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hlt x hx
      · exact hzn
    · intro i hi1 hi2
      simp only [List.length_append, List.length_singleton] at hi2
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi | rfl
      · obtain ⟨j, hj, h⟩ := hpar i hi1 hi
        refine ⟨j, hj, ?_⟩
        rwa [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hi]
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
        refine ⟨j, hj, ?_⟩
        rw [List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ hj,
          List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        simpa using hyz

theorem dcv_countP_le (f : ℕ → Bool) (n : ℕ) :
    (List.range n).countP (fun i => decide (1 ≤ i) && f i) ≤ n - 1 := by
  rcases n with _ | n
  · simp
  · rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [Nat.le_zero, Nat.add_sub_cancel]
    exact le_trans (List.countP_le_length) (by simp)

theorem dcv_dt_comp (B : List (List SatSym)) (n : ℕ)
    (hc : ∀ u < n, ∀ v < n, Relation.ReflTransGen (fun a b => a < n ∧ b < n ∧ adjR B a b) u v) :
    ∃ y : Str, y.length = n + 2 * (n - 1) * (n * n) ∧ dcv_dt B n y = true := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact ⟨[], by simp [hn], by simp [dcv_dt, hn]⟩
  set r : ℕ → ℕ → Prop := fun a b => a < n ∧ b < n ∧ adjR B a b
  obtain ⟨σ, h0, h1, hnd, hlt, hpar, hcl⟩ := dcv_bfs r n 0 (fun a b h => ⟨h.1, h.2.1⟩) hn
  have h0m : 0 ∈ σ := by
    rw [← h0, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have key : ∀ b, Relation.ReflTransGen r 0 b → b ∈ σ := by
    intro b hb
    induction hb with
    | refl => exact h0m
    | tail _ hab ih => exact hcl _ ih _ hab
  have hall : ∀ u < n, u ∈ σ := fun u hu => key u (hc 0 hn u hu)
  have hσ : σ.Perm (List.range n) := by
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun x => ?_
    rw [List.mem_range]
    exact ⟨hlt x, hall x⟩
  have hl : σ.length = n := by simpa using hσ.length_eq
  set p : ℕ → ℕ := fun x =>
    if h : ∃ j, j < σ.idxOf x ∧ r (σ.getD j 0) x then σ.getD (Classical.choose h) 0 else 0
  have hp : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR B (σ.getD i 0) (p (σ.getD i 0)) := by
    intro i hi1 hi2
    have hidx : σ.idxOf (σ.getD i 0) = i := by
      rw [List.getD_eq_getElem _ _ hi2]; exact hnd.idxOf_getElem i hi2
    have hex : ∃ j, j < σ.idxOf (σ.getD i 0) ∧ r (σ.getD j 0) (σ.getD i 0) := by
      rw [hidx]; exact hpar i hi1 hi2
    have hpe : p (σ.getD i 0) = σ.getD (Classical.choose hex) 0 := by
      simp only [p]; rw [dif_pos hex]
    obtain ⟨hj0, hr'⟩ := Classical.choose_spec hex
    have hj : Classical.choose hex < i := lt_of_lt_of_eq hj0 hidx
    rw [hpe]
    refine ⟨?_, dcv_adjR_symm _ _ _ hr'.2.2⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    have : σ[Classical.choose hex] = (σ.take i)[Classical.choose hex]'(by rw [List.length_take]; exact lt_min hj (by omega)) := by
      rw [List.getElem_take]
    rw [this]; exact List.getElem_mem _
  have hdeg : ∀ v < n, treeDeg σ p v ≤ n := by
    intro v _
    unfold treeDeg
    have := dcv_countP_le (fun i => decide (p (σ.getD i 0) = v)) σ.length
    have e : (fun i => decide (1 ≤ i ∧ p (σ.getD i 0) = v)) =
        (fun i => decide (1 ≤ i) && decide (p (σ.getD i 0) = v)) := by
      funext i; simp
    rw [e]
    split_ifs <;> omega
  obtain ⟨y, hyl, hy0, hys⟩ := dcv_complete B n n hn σ p hσ hp hdeg
  exact ⟨y, hyl, (dcv_dt_iff B n y).2 (Or.inr ⟨hy0, hys⟩)⟩

end Pnp.Karp.DegConn
