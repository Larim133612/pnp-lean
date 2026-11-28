import Pnp.Karp.DegTreeVerC

/-!
# DEGREE-CONSTRAINED SPANNING TREE ∈ NP: completeness of the checks

`dcv_complete`: a rooted spanning tree `(σ, p)` of maximum degree `≤ K` gives a certificate of
length `n + 2 (n - 1) n K` passing all checks: `B_0` one-hot at `σ₀`; slot block `A_{j+1}` at slot
`0` of `σ_{j+1}`; slot block `D_{j+1}` at slot `[u ≠ σ₀] + #{j' < j | p σ_{j'+1} = u}` of the
parent `u = p σ_{j+1}`.
-/

namespace Pnp.Karp.DegTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

open scoped BigOperators

theorem dcv_getD_mapRange (L : ℕ) (f : ℕ → Bool) (i : ℕ) :
    ((List.range L).map f).getD i false = (decide (i < L) && f i) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  by_cases h : i < L <;> simp [h]

theorem dcv_complete (M : List (List SatSym)) (n K : ℕ) (hn1 : 1 ≤ n) (σ : List ℕ)
    (p : ℕ → ℕ) (hσ : σ.Perm (List.range n))
    (hpar : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0)))
    (hdeg : ∀ v < n, treeDeg σ p v ≤ K) :
    ∃ y : Str, y.length = n + 2 * (n - 1) * (n * K) ∧
      hv_permOk (dcv_V n K y 0) (dcv_acc (dcv_V n K y) (List.replicate n false) 0) = true ∧
      ∀ i < n - 1, dcv_step M n K y i := by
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
  -- degrees
  set cnt : ℕ → ℕ → ℕ := fun j u => ∑ i ∈ Finset.range j, if par i = u then 1 else 0
    with hcntdef
  have hdeg' : ∀ u < n, (if sg 0 = u then 0 else 1) + cnt k u ≤ K := by
    intro u hu
    have := hdeg u hu
    rw [dcv_treeDeg_eq σ p n hσl hn1 u] at this
    exact this
  have hcnt_mono : ∀ j j' u, j ≤ j' → cnt j u ≤ cnt j' u := by
    intro j j' u h
    exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hcnt_succ : ∀ j, cnt (j + 1) (par j) = cnt j (par j) + 1 := by
    intro j
    simp only [cnt]
    rw [Finset.sum_range_succ, if_pos rfl]
  set cD : ℕ → ℕ := fun j => (if par j = sg 0 then 0 else 1) + cnt j (par j) with hcDdef
  have hcD : ∀ j < k, cD j < K := by
    intro j hj
    have h1 := hdeg' (par j) (hparlt j hj)
    have h2 := hcnt_mono (j + 1) k (par j) (by omega)
    rw [hcnt_succ] at h2
    simp only [cD]
    have : (if par j = sg 0 then 0 else 1) = (if sg 0 = par j then 0 else 1) := by
      simp only [eq_comm]
    omega
  have hK : 0 < k → 0 < K := by
    intro h
    have h1 := hdeg' (sg 1) (hsg 1 (by omega))
    have : sg 0 ≠ sg 1 := fun e => by have := hinj 0 (by omega) 1 (by omega) e; omega
    simp only [this, if_false] at h1
    omega
  -- slots
  set e : ℕ → ℕ := fun m => if m % 2 = 0 then sg (m / 2 + 1) * K else par (m / 2) * K + cD (m / 2)
    with hedef
  have he0 : ∀ i, e (2 * i) = sg (i + 1) * K + 0 := by
    intro i; simp [e]
  have he1 : ∀ i, e (2 * i + 1) = par i * K + cD i := by
    intro i
    simp only [e, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    simp
  have hediv0 : ∀ i < k, e (2 * i) / K = sg (i + 1) := by
    intro i hi; rw [he0]; exact (dcv_divmod _ _ _ (hK (by omega))).1
  have hediv1 : ∀ i < k, e (2 * i + 1) / K = par i := by
    intro i hi; rw [he1]; exact (dcv_divmod _ _ _ (hcD i hi)).1
  have helt : ∀ m < 2 * k, e m < n * K := by
    intro m hm
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [he0]
      have := hsg (i + 1) (by omega)
      have hK' := hK (by omega)
      have : (sg (i + 1) + 1) * K ≤ n * K := Nat.mul_le_mul_right K (by omega)
      nlinarith
    · rw [he1]
      have := hparlt i (by omega)
      have := hcD i (by omega)
      have : (par i + 1) * K ≤ n * K := Nat.mul_le_mul_right K (by omega)
      nlinarith
  have heinj : ∀ m1 < 2 * k, ∀ m2 < 2 * k, e m1 = e m2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 h
    have hK' : 0 < K := hK (by omega)
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m1 <;>
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m2
    · rw [he0, he0] at h
      have := (dcv_divmod (sg (i + 1)) 0 K hK').1
      rw [h, (dcv_divmod (sg (j + 1)) 0 K hK').1] at this
      have := hinj _ (by omega) _ (by omega) this.symm
      omega
    · exfalso
      rw [he0, he1] at h
      have hd := (dcv_divmod (sg (i + 1)) 0 K hK')
      rw [h, (dcv_divmod _ _ K (hcD j (by omega))).1, (dcv_divmod _ _ K (hcD j (by omega))).2] at hd
      -- par j = sg (i+1) ≠ sg 0, so cD j ≥ 1
      have hne : par j ≠ sg 0 := by
        rw [hd.1]
        intro e'; have := hinj _ (by omega) 0 (by omega) e'; omega
      have : 1 ≤ cD j := by simp only [cD, hne, if_false]; omega
      omega
    · exfalso
      rw [he1, he0] at h
      have hd := (dcv_divmod (sg (j + 1)) 0 K hK')
      rw [← h, (dcv_divmod _ _ K (hcD i (by omega))).1, (dcv_divmod _ _ K (hcD i (by omega))).2] at hd
      have hne : par i ≠ sg 0 := by
        rw [hd.1]
        intro e'; have := hinj _ (by omega) 0 (by omega) e'; omega
      have : 1 ≤ cD i := by simp only [cD, hne, if_false]; omega
      omega
    · rw [he1, he1] at h
      have h1 := (dcv_divmod (par i) (cD i) K (hcD i (by omega)))
      rw [h, (dcv_divmod _ _ K (hcD j (by omega))).1, (dcv_divmod _ _ K (hcD j (by omega))).2] at h1
      obtain ⟨hp, hc⟩ := h1
      -- same parent, same slot: i = j
      by_contra hij
      have hij' : i ≠ j := fun e' => hij (by rw [e'])
      rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
      · have := hcnt_mono (i + 1) j (par i) (by omega)
        rw [hcnt_succ] at this
        simp only [cD] at hc
        rw [hp] at hc
        try rw [hp] at this
        omega
      · have := hcnt_mono (j + 1) i (par j) (by omega)
        rw [hcnt_succ] at this
        simp only [cD] at hc
        rw [hp] at hc
        try rw [hp] at this
        omega
  -- the certificate
  set y : Str := (List.range n).map (fun u => decide (u = sg 0)) ++
    (List.range (2 * k * (n * K))).map (fun q => decide (q % (n * K) = e (q / (n * K))))
    with hydef
  have hyl : y.length = n + 2 * k * (n * K) := by simp [y]
  have hy0 : ∀ u < n, y.getD u false = decide (u = sg 0) := by
    intro u hu
    rw [List.getD_append _ _ _ _ (by simpa using hu), dcv_getD_mapRange]
    simp [hu]
  have hyE : ∀ m < 2 * k, ∀ c < n * K,
      (y.drop (n + m * (n * K))).getD c false = decide (c = e m) := by
    intro m hm c hc
    rw [dcv_getD_drop, List.getD_append_right _ _ _ _ (by simp; omega), dcv_getD_mapRange]
    simp only [List.length_map, List.length_range]
    have hq : n + m * (n * K) + c - n = m * (n * K) + c := by omega
    rw [hq, (dcv_divmod m c _ hc).1, (dcv_divmod m c _ hc).2]
    have : m * (n * K) + c < 2 * k * (n * K) := by
      have : (m + 1) * (n * K) ≤ 2 * k * (n * K) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    simp [this]
  have hV0 : ∀ u, (dcv_V n K y 0).getD u false = decide (u = sg 0) := by
    intro u
    simp only [dcv_V, hv_getD_tk]
    by_cases hu : u < n
    · rw [hy0 u hu]; simp [hu]
    · have := hsg 0 (by omega)
      simp only [hu, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hE : ∀ m < 2 * k, ∀ c, (dcv_E n K y m).getD c false = decide (c = e m) := by
    intro m hm c
    simp only [dcv_E, hv_getD_tk]
    by_cases hc : c < n * K
    · rw [hyE m hm c hc]; simp [hc]
    · have := helt m hm
      simp only [hc, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hC : ∀ m < 2 * k, ∀ u, (dcv_C n K y m).getD u false = decide (u = e m / K) :=
    fun m hm => dcv_comp_onehot n K (e m) _ (helt m hm) (hyE m hm)
  have hV : ∀ i < n, ∀ u, (dcv_V n K y i).getD u false = decide (u = sg i) := by
    intro i hi u
    rcases i with _ | i
    · exact hV0 u
    · simp only [dcv_V]
      rw [hC (2 * i) (by omega), hediv0 i (by omega)]
  have hI : ∀ u, (List.replicate n false).getD u false = false := dcv_getD_rep n
  have hI' : ∀ u, ([] : Str).getD u false = false := fun u => by simp
  have hVc := dcv_chain_complete _ _ n n (dcv_length_V n K y) hI sg hV hinj
  have hEc := dcv_chain_complete _ _ (n * K) (2 * k) (dcv_length_E n K y) hI' e hE heinj
  refine ⟨y, hyl, hVc 0 (by omega), fun i hi => ⟨hEc _ (by omega), hEc _ (by omega), ?_,
    hVc _ (by omega), ?_⟩⟩
  · rw [dcv_hit_iff]
    obtain ⟨i', hi', he'⟩ := hparmem i hi
    refine ⟨par i, by rw [hC _ (by omega), hediv1 i hi]; simp, ?_⟩
    rw [dcv_acc_bit _ _ n (dcv_length_V n K y) hI]
    exact ⟨i', by omega, by rw [hV i' (by omega), he']; simp⟩
  · rw [hv_edgeB_iff]
    rcases hadj i hi with h | h
    · exact ⟨sg (i + 1), par i, h, Or.inl ⟨by rw [hV _ (by omega)]; simp,
        by rw [hC _ (by omega), hediv1 i hi]; simp⟩⟩
    · exact ⟨par i, sg (i + 1), h, Or.inr ⟨by rw [hC _ (by omega), hediv1 i hi]; simp,
        by rw [hV _ (by omega)]; simp⟩⟩

end Pnp.Karp.DegTree
