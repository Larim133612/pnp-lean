import Pnp.Karp.MaxLeafVerB

/-!
# MAXIMUM LEAF SPANNING TREE ∈ NP: completeness of the checks

`mlv_complete`: a rooted spanning tree `(σ, p)` with at least `K` leaves gives a certificate of
length `2 n + 2 (n - 1) n` passing all checks: `Lf` marks the leaves, `B_0` is one-hot at `σ₀`,
`A_{j+1}` at `σ_{j+1}`, `D_{j+1}` at its parent `p σ_{j+1}` (an inner vertex for `j ≥ 1`).
-/

namespace Pnp.Karp.MaxLeaf

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

open scoped BigOperators

theorem mlv_complete (M : List (List SatSym)) (n K : ℕ) (hn1 : 1 ≤ n) (σ : List ℕ)
    (p : ℕ → ℕ) (hσ : σ.Perm (List.range n))
    (hpar : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0)))
    (hK : K ≤ leafCnt n σ p) :
    ∃ y : Str, y.length = 2 * n + 2 * (n - 1) * n ∧ K ≤ (hv_tk n y).count true ∧
      hv_permOk (mlv_V n y 0) (dcv_acc (mlv_V n y) (List.replicate n false) 0) = true ∧
      (∀ i < n - 1, mlv_step M n y i) ∧
      mlv_finB (mlv_Z n y (n - 1)) (hv_tk n y) = true := by
  classical
  set k := n - 1 with hk
  have hσl : σ.length = n := by simpa using hσ.length_eq
  have hnd : σ.Nodup := hσ.nodup_iff.mpr List.nodup_range
  set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
  have hsg : ∀ i < n, sg i < n := fun i hi => by
    have hm : σ.getD i 0 ∈ σ := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact List.mem_range.1 (hσ.subset hm)
  have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
    intro i hi j hj h
    simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
      List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
    exact (hnd.getElem_inj_iff).1 h
  -- parents
  set par : ℕ → ℕ := fun j => p (sg (j + 1)) with hpardef
  have hparmem : ∀ j < k, ∃ i' ≤ j, sg i' = par j := by
    intro j hj
    have h := (hpar (j + 1) (by omega) (by omega)).1
    rw [List.mem_take_iff_getElem] at h
    obtain ⟨i', hi', he⟩ := h
    refine ⟨i', by omega, ?_⟩
    simp only [sg, par]
    rw [List.getD_eq_getElem _ _ (by omega), he]
  have hparlt : ∀ j < k, par j < n := by
    intro j hj
    obtain ⟨i', hi', he⟩ := hparmem j hj
    rw [← he]; exact hsg _ (by omega)
  have hadj : ∀ j < k, adjR M (sg (j + 1)) (par j) := fun j hj =>
    (hpar (j + 1) (by omega) (by omega)).2
  have hdeg : ∀ u, treeDeg σ p u = (if sg 0 = u then 0 else 1) +
      ∑ i ∈ Finset.range k, if par i = u then 1 else 0 := fun u =>
    dcv_treeDeg_eq σ p n hσl hn1 u
  -- the parent of a step `i ≥ 1` is not a leaf
  have hinner : ∀ i < k, i ≠ 0 → treeDeg σ p (par i) ≠ 1 := by
    intro i hi hi0
    rw [hdeg]
    have hsub : ({0, i} : Finset ℕ) ⊆ Finset.range k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp <;> omega
    have h2 := Finset.sum_le_sum_of_subset (f := fun j => if par j = par i then 1 else 0) hsub
    rw [Finset.sum_pair (Ne.symm hi0)] at h2
    simp only [if_true] at h2
    obtain ⟨i', hi', he⟩ := hparmem 0 (by omega)
    obtain rfl : i' = 0 := by omega
    by_cases hc : sg 0 = par i
    · rw [if_pos hc]
      rw [← he, hc, if_pos rfl] at h2
      omega
    · rw [if_neg hc]
      omega
  -- the certificate
  set e : ℕ → ℕ := fun m => if m % 2 = 0 then sg (m / 2 + 1) else par (m / 2) with hedef
  have he0 : ∀ i, e (2 * i) = sg (i + 1) := by intro i; simp [e]
  have he1 : ∀ i, e (2 * i + 1) = par i := by
    intro i
    simp only [e, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    simp
  have helt : ∀ m < 2 * k, e m < n := by
    intro m hm
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [he0]; exact hsg _ (by omega)
    · rw [he1]; exact hparlt i (by omega)
  set lfb : ℕ → Bool := fun u => decide (treeDeg σ p u = 1) with hlfb
  set y : Str := (List.range n).map lfb ++ ((List.range n).map (fun u => decide (u = sg 0)) ++
    (List.range (2 * k * n)).map (fun q => decide (q % n = e (q / n)))) with hydef
  have hyl : y.length = 2 * n + 2 * (n - 1) * n := by simp [y, k]; ring
  have hyL : ∀ u < n, y.getD u false = lfb u := by
    intro u hu
    rw [List.getD_append _ _ _ _ (by simpa using hu), dcv_getD_mapRange]
    simp [hu]
  have hy0 : ∀ u < n, y.getD (n + u) false = decide (u = sg 0) := by
    intro u hu
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega),
      dcv_getD_mapRange]
    simp [hu]
  have hyE : ∀ m < 2 * k, ∀ c < n, y.getD (2 * n + m * n + c) false = decide (c = e m) := by
    intro m hm c hc
    rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), dcv_getD_mapRange]
    simp only [List.length_map, List.length_range]
    have hq : 2 * n + m * n + c - n - n = m * n + c := by omega
    rw [hq, (dcv_divmod m c _ hc).1, (dcv_divmod m c _ hc).2]
    have : m * n + c < 2 * k * n := by
      have : (m + 1) * n ≤ 2 * k * n := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    simp [this]
  have hV : ∀ i < n, ∀ u, (mlv_V n y i).getD u false = decide (u = sg i) := by
    intro i hi u
    rcases i with _ | i
    · simp only [mlv_V, hv_getD_tk, dcv_getD_drop]
      by_cases hu : u < n
      · rw [hy0 u hu]; simp [hu]
      · have := hsg 0 (by omega)
        simp only [hu, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    · simp only [mlv_V, hv_getD_tk, dcv_getD_drop]
      by_cases hu : u < n
      · rw [show 2 * n + 2 * n * i + u = 2 * n + (2 * i) * n + u by ring,
          hyE (2 * i) (by omega) u hu, he0]
        simp [hu]
      · have := hsg (i + 1) (by omega)
        simp only [hu, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
  have hD : ∀ i < k, ∀ u, (mlv_D n y i).getD u false = decide (u = par i) := by
    intro i hi u
    simp only [mlv_D, hv_getD_tk, dcv_getD_drop]
    by_cases hu : u < n
    · rw [show 3 * n + 2 * n * i + u = 2 * n + (2 * i + 1) * n + u by ring,
        hyE (2 * i + 1) (by omega) u hu, he1]
      simp [hu]
    · have := hparlt i hi
      simp only [hu, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hLf : ∀ u, (hv_tk n y).getD u false = (decide (u < n) && lfb u) := by
    intro u
    rw [hv_getD_tk]
    by_cases hu : u < n
    · rw [hyL u hu]
    · simp [hu]
  have hI : ∀ u, (List.replicate n false).getD u false = false := dcv_getD_rep n
  have hVc := dcv_chain_complete _ _ n n (mlv_length_V n y) hI sg hV hinj
  refine ⟨y, hyl, ?_, hVc 0 (by omega), fun i hi => ⟨?_, ?_, hVc _ (by omega), ?_⟩, ?_⟩
  · -- the count
    refine le_trans hK ?_
    rw [mlv_count_eq, hv_length_tk]
    unfold leafCnt
    refine List.countP_mono_left ?_
    intro v hv h
    rw [hLf]
    simp only [List.mem_range] at hv
    simp only [decide_eq_true_eq] at h
    simp [hv, lfb, h]
  · -- the parent block
    rw [hv_permOk_iff]
    refine ⟨par i, hD i hi, ?_⟩
    by_cases hi0 : i = 0
    · simp [mlv_Z, hi0]
    · simp only [mlv_Z, hi0, if_false, hLf, lfb]
      have := hinner i hi hi0
      simp [this]
  · rw [dcv_hit_iff]
    obtain ⟨i', hi', he'⟩ := hparmem i hi
    refine ⟨par i, by rw [hD i hi]; simp, ?_⟩
    rw [dcv_acc_bit _ _ n (mlv_length_V n y) hI]
    exact ⟨i', by omega, by rw [hV i' (by omega), he']; simp⟩
  · rw [hv_edgeB_iff]
    rcases hadj i hi with h | h
    · exact ⟨sg (i + 1), par i, h, Or.inl ⟨by rw [hV _ (by omega)]; simp,
        by rw [hD i hi]; simp⟩⟩
    · exact ⟨par i, sg (i + 1), h, Or.inr ⟨by rw [hD i hi]; simp,
        by rw [hV _ (by omega)]; simp⟩⟩
  · -- the final check
    by_cases hk0 : k = 0
    · rw [hk0]
      simp only [mlv_Z, if_true, mlv_finB, Bool.not_eq_true']
      rw [Bool.eq_false_iff]
      intro ha
      obtain ⟨v, hv⟩ := (dcv_anyT_iff _).1 ha
      rw [hLf] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, lfb] at hv
      obtain ⟨hvn, hv1⟩ := hv
      rw [hdeg, hk0, Finset.sum_range_zero] at hv1
      have : sg 0 = v := by have := hsg 0 (by omega); omega
      rw [if_pos this] at hv1
      omega
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : mlv_Z n y k = hv_tk n y := by simp [mlv_Z, hk0]
      rw [this, hm]
      simp [hv_tk, mlv_finB]

end Pnp.Karp.MaxLeaf
