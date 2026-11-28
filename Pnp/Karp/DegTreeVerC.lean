import Pnp.Karp.DegTreeVerB

/-!
# DEGREE-CONSTRAINED SPANNING TREE ∈ NP: soundness and completeness of the checks

* `dcv_treeDeg_eq`: the tree degree as `[v ≠ σ₀] + #{i < n - 1 | p σ_{i+1} = v}`;
* `dcv_sound`: accepted certificates give rooted spanning trees of maximum degree `≤ K`
  (`σ`: the vertex blocks; the parent of `σ_{i+1}` is the vertex of slot block `D_{i+1}`; the
  degree of `v` is the number of slot blocks at `v`, at most `K` since they are distinct);
* `dcv_complete`: a rooted spanning tree of maximum degree `≤ K` gives an accepted certificate
  (slot `0` of `σ_{i+1}` for its parent edge; for the child `σ_{j+1}` of `u` the slot
  `[u ≠ σ₀] + #{j' < j | p σ_{j'+1} = u}` of `u`).
-/

namespace Pnp.Karp.DegTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

open scoped BigOperators

/-! ## Counting -/

theorem dcv_countP_range (f : ℕ → Bool) : ∀ n,
    (List.range n).countP f = ∑ i ∈ Finset.range n, if f i = true then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.countP_append, dcv_countP_range f n, Finset.sum_range_succ]
    cases h : f n <;> simp [h]

theorem dcv_sum_pairs (f : ℕ → ℕ) : ∀ k,
    ∑ m ∈ Finset.range (2 * k), f m = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1))
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      dcv_sum_pairs f k, Finset.sum_range_succ, Nat.add_assoc]

theorem dcv_treeDeg_eq (σ : List ℕ) (p : ℕ → ℕ) (n : ℕ) (hl : σ.length = n) (hn : 1 ≤ n)
    (v : ℕ) : treeDeg σ p v = (if σ.getD 0 0 = v then 0 else 1) +
      ∑ i ∈ Finset.range (n - 1), if p (σ.getD (i + 1) 0) = v then 1 else 0 := by
  unfold treeDeg
  rcases σ with _ | ⟨a, σ'⟩
  · simp at hl; omega
  congr 1
  · simp
  · rw [hl, dcv_countP_range]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp

/-! ## Soundness -/

theorem dcv_sound (M : List (List SatSym)) (n K : ℕ) (hn1 : 1 ≤ n) (y : Str)
    (h0 : hv_permOk (dcv_V n K y 0) (dcv_acc (dcv_V n K y) (List.replicate n false) 0) = true)
    (hs : ∀ i < n - 1, dcv_step M n K y i) :
    ∃ σ : List ℕ, ∃ p : ℕ → ℕ, σ.Perm (List.range n) ∧
      (∀ i, 1 ≤ i → i < σ.length →
        p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0))) ∧
      ∀ v < n, treeDeg σ p v ≤ K := by
  classical
  set k := n - 1 with hk
  have hI : ∀ u, (List.replicate n false).getD u false = false := dcv_getD_rep n
  have hI' : ∀ u, ([] : Str).getD u false = false := fun u => by simp
  -- the vertex chain
  have hVc : ∀ i < n, hv_permOk (dcv_V n K y i)
      (dcv_acc (dcv_V n K y) (List.replicate n false) i) = true := by
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact (hs i (by omega)).2.2.2.1
  obtain ⟨g, hg1, hg2, hg3⟩ :=
    dcv_chain_sound _ _ n n (dcv_length_V n K y) hI hVc
  -- the slot chain
  have hEc : ∀ m < 2 * k, hv_permOk (dcv_E n K y m) (dcv_acc (dcv_E n K y) [] m) = true := by
    intro m hm
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
    · exact (hs i (by omega)).1
    · exact (hs i (by omega)).2.1
  obtain ⟨e, he1, he2, he3⟩ :=
    dcv_chain_sound _ _ (n * K) (2 * k) (dcv_length_E n K y) hI' hEc
  -- compressions
  have hC : ∀ m < 2 * k, ∀ u, (dcv_C n K y m).getD u false = decide (u = e m / K) := by
    intro m hm
    apply dcv_comp_onehot n K (e m) _ (he2 m hm)
    intro c hc
    have := he1 m hm c
    rw [dcv_E, hv_getD_tk, decide_eq_true hc, Bool.true_and] at this
    exact this
  have hgV : ∀ i < k, g (i + 1) = e (2 * i) / K := by
    intro i hi
    have h1 := hg1 (i + 1) (by omega) (g (i + 1))
    have h2 := hC (2 * i) (by omega) (g (i + 1))
    simp only [dcv_V] at h1
    rw [h1] at h2
    simpa using h2.symm
  have hbitV : ∀ i < n, ∀ u, (dcv_V n K y i).getD u false = true ↔ u = g i := by
    intro i hi u; rw [hg1 i hi]; simp
  have hbitC : ∀ i < k, ∀ u, (dcv_C n K y (2 * i + 1)).getD u false = true ↔
      u = e (2 * i + 1) / K := by
    intro i hi u; rw [hC _ (by omega)]; simp
  -- the ordering
  set σ : List ℕ := (List.range n).map g with hσdef
  have hσl : σ.length = n := by simp [σ]
  have hσg : ∀ i < n, σ.getD i 0 = g i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa [σ] using hi)]
    simp [σ]
  have hnd : σ.Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hg3 a (List.mem_range.1 ha) b
      (List.mem_range.1 hb) h) List.nodup_range
  have hsub : σ ⊆ List.range n := by
    intro x hx
    simp only [σ, List.mem_map, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simpa using hg2 a ha
  have hperm : σ.Perm (List.range n) :=
    (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [σ])
  -- the parents
  set par : ℕ → ℕ := fun i => e (2 * i + 1) / K with hpar
  let p : ℕ → ℕ := fun v => if h : ∃ i, i < k ∧ g (i + 1) = v then par (Classical.choose h) else 0
  have hp : ∀ i < k, p (g (i + 1)) = par i := by
    intro i hi
    have hex : ∃ i', i' < k ∧ g (i' + 1) = g (i + 1) := ⟨i, hi, rfl⟩
    have hc := Classical.choose_spec hex
    have : Classical.choose hex = i := by
      have := hg3 _ (by omega) _ (by omega) hc.2; omega
    simp only [p, dif_pos hex, this]
  refine ⟨σ, p, hperm, ?_, ?_⟩
  · intro i hi1 hi2
    rw [hσl] at hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < k := by omega
    rw [hσg _ hi2, hp j hj]
    obtain ⟨_, _, hhit, _, hedge⟩ := hs j hj
    constructor
    · obtain ⟨u, hu1, hu2⟩ := (dcv_hit_iff _ _).1 hhit
      rw [hbitC j hj] at hu1
      obtain ⟨i', hi', hb⟩ :=
        (dcv_acc_bit _ _ n (dcv_length_V n K y) hI (j + 1) u).1 hu2
      rw [hbitV i' (by omega)] at hb
      rw [List.mem_take_iff_getElem]
      refine ⟨i', by simp [σ]; omega, ?_⟩
      simp only [σ, List.getElem_map, List.getElem_range]
      rw [← hb, hu1]
    · obtain ⟨u, v, hpos, h⟩ := (hv_edgeB_iff _ _ _).1 hedge
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hbitV _ hi2] at h1; rw [hbitC j hj] at h2
        subst h1 h2
        exact Or.inl hpos
      · rw [hbitC j hj] at h1; rw [hbitV _ hi2] at h2
        subst h1 h2
        exact Or.inr hpos
  · intro v hv
    rw [dcv_treeDeg_eq σ p n hσl hn1 v, hσg 0 (by omega)]
    have e1 : (∑ i ∈ Finset.range (n - 1), if p (σ.getD (i + 1) 0) = v then 1 else 0) =
        ∑ i ∈ Finset.range k, if par i = v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hσg (i + 1) (by omega), hp i hi]
    have e2 : (if g 0 = v then 0 else 1) ≤
        ∑ i ∈ Finset.range k, if g (i + 1) = v then 1 else 0 := by
      split_ifs with h
      · exact Nat.zero_le _
      · have hm : v ∈ σ := hperm.symm.subset (List.mem_range.2 hv)
        simp only [σ, List.mem_map, List.mem_range] at hm
        obtain ⟨i0, hi0, rfl⟩ := hm
        obtain ⟨i, rfl⟩ : ∃ i, i0 = i + 1 := ⟨i0 - 1, by
          rcases i0 with _ | i0
          · exact absurd rfl h
          · omega⟩
        have := Finset.single_le_sum (f := fun j => if g (j + 1) = g (i + 1) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show i < k by omega))
        simpa using this
    have e3 : (∑ i ∈ Finset.range k, ((if g (i + 1) = v then 1 else 0) +
        (if par i = v then 1 else 0))) =
        ∑ m ∈ Finset.range (2 * k), if e m / K = v then 1 else 0 := by
      rw [dcv_sum_pairs]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hgV i hi]
    have e4 : (∑ m ∈ Finset.range (2 * k), if e m / K = v then 1 else 0) ≤ K := by
      rw [← Finset.card_filter]
      calc _ ≤ (Finset.range K).card := by
            apply Finset.card_le_card_of_injOn (fun m => e m % K)
            · intro m hm
              simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hm
              have hK : 0 < K := by
                have := he2 m hm.1
                rcases Nat.eq_zero_or_pos K with h | h
                · simp [h] at this
                · exact h
              simp only [Finset.coe_range, Set.mem_Iio]
              exact Nat.mod_lt _ hK
            · intro m1 hm1 m2 hm2 h12
              simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hm1 hm2
              have : e m1 = e m2 := by
                rw [← Nat.div_add_mod (e m1) K, ← Nat.div_add_mod (e m2) K, hm1.2, hm2.2]
                exact congrArg _ h12
              exact he3 _ hm1.1 _ hm2.1 this
        _ = K := Finset.card_range K
    rw [e1]
    calc _ ≤ (∑ i ∈ Finset.range k, if g (i + 1) = v then 1 else 0) +
          ∑ i ∈ Finset.range k, if par i = v then 1 else 0 := Nat.add_le_add_right e2 _
      _ = _ := by rw [← Finset.sum_add_distrib, e3]
      _ ≤ K := e4

end Pnp.Karp.DegTree
