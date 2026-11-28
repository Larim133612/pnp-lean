import Pnp.Karp.IsoTreeVerD

/-!
# ISOMORPHIC SPANNING TREE ∈ NP: completeness of the checks

`isv_complete`: a rooted spanning tree `(σ, p)` of `T` using all edges of `T` and a bijection
`f` mapping the edges of `T` to edges of `G` give a certificate of length
`n² + n + 2 (n - 1) n` passing all checks: `F_u` is one-hot at `f u`, `B_0` at `σ₀`, `A_{j+1}`
at `σ_{j+1}` and `D_{j+1}` at `p σ_{j+1}`.
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

theorem isv_complete (rows : List (List SatSym)) (n : ℕ) (hn1 : 1 ≤ n) (σ : List ℕ)
    (p : ℕ → ℕ) (hσ : σ.Perm (List.range n))
    (hpar : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR (rows.drop n) (σ.getD i 0) (p (σ.getD i 0)))
    (hall : ∀ u < n, ∀ v < n, adjR (rows.drop n) u v →
      (u ∈ σ.tail ∧ p u = v) ∨ (v ∈ σ.tail ∧ p v = u))
    (f : ℕ → ℕ) (hf : ((List.range n).map f).Perm (List.range n))
    (hmap : ∀ u < n, ∀ v < n, adjR (rows.drop n) u v → adjR (rows.take n) (f u) (f v)) :
    ∃ y : Str, y.length = n * n + n + 2 * (n - 1) * n ∧
      (∀ u < n, hv_permOk (isv_Fb n y u)
        (dcv_acc (isv_Fb n y) (List.replicate n false) u) = true) ∧
      hv_permOk (isv_V n y 0) (List.replicate n false) = true ∧
      isv_eT rows n (isv_V n y 0) (isv_V n y 0) = false ∧
      ∀ i < n - 1, isv_step rows n y i := by
  classical
  set k := n - 1 with hk
  set T := rows.drop n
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
  -- the bijection
  have hfl : ∀ u < n, f u < n := by
    intro u hu
    have : f u ∈ (List.range n).map f := List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩
    exact List.mem_range.1 (hf.subset this)
  have hfinj : ∀ u < n, ∀ v < n, f u = f v → u = v := by
    intro u hu v hv h
    have hnd' : ((List.range n).map f).Nodup := hf.nodup_iff.mpr List.nodup_range
    have := (List.nodup_map_iff_inj_on List.nodup_range).1 hnd' u (List.mem_range.2 hu) v
      (List.mem_range.2 hv) h
    exact this
  -- tail membership
  have hmemtail : ∀ w ∈ σ.tail, ∃ b, 1 ≤ b ∧ b < n ∧ sg b = w := by
    intro w hw
    obtain ⟨c, hc, he⟩ := List.mem_iff_getElem.1 hw
    refine ⟨c + 1, by omega, by simp at hc; omega, ?_⟩
    simp only [sg]
    rw [List.getD_eq_getElem _ _ (by simp at hc; omega)]
    rw [← he, List.getElem_tail]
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
  have hadj : ∀ j < k, adjR T (sg (j + 1)) (par j) := fun j hj =>
    (hpar (j + 1) (by omega) (by omega)).2
  -- the certificate
  set e : ℕ → ℕ := fun m => if m % 2 = 0 then sg (m / 2 + 1) else par (m / 2) with hedef
  have he0 : ∀ i, e (2 * i) = sg (i + 1) := by intro i; simp [e]
  have he1 : ∀ i, e (2 * i + 1) = par i := by
    intro i
    simp only [e, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    simp
  set y : Str := (List.range (n * n)).map (fun q => decide (q % n = f (q / n))) ++
    ((List.range n).map (fun u => decide (u = sg 0)) ++
    (List.range (2 * k * n)).map (fun q => decide (q % n = e (q / n)))) with hydef
  have hyl : y.length = n * n + n + 2 * (n - 1) * n := by simp [y, k]; ring
  have hyF : ∀ u < n, ∀ c < n, y.getD (u * n + c) false = decide (c = f u) := by
    intro u hu c hc
    have hlt : u * n + c < n * n := by
      have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
    rw [List.getD_append _ _ _ _ (by simpa using hlt), dcv_getD_mapRange]
    rw [(dcv_divmod u c _ hc).1, (dcv_divmod u c _ hc).2]
    simp [hlt]
  have hy0 : ∀ u < n, y.getD (n * n + u) false = decide (u = sg 0) := by
    intro u hu
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega),
      dcv_getD_mapRange]
    simp [hu]
  have hyE : ∀ m < 2 * k, ∀ c < n, y.getD (n * n + n + m * n + c) false = decide (c = e m) := by
    intro m hm c hc
    rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), dcv_getD_mapRange]
    simp only [List.length_map, List.length_range]
    have hq : n * n + n + m * n + c - n * n - n = m * n + c := by omega
    rw [hq, (dcv_divmod m c _ hc).1, (dcv_divmod m c _ hc).2]
    have : m * n + c < 2 * k * n := by
      have : (m + 1) * n ≤ 2 * k * n := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    simp [this]
  have hFb : ∀ u < n, ∀ v, (isv_Fb n y u).getD v false = decide (v = f u) := by
    intro u hu v
    simp only [isv_Fb, hv_getD_tk, dcv_getD_drop]
    by_cases hv : v < n
    · rw [hyF u hu v hv]; simp [hv]
    · have := hfl u hu
      simp only [hv, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hV : ∀ i < n, ∀ u, (isv_V n y i).getD u false = decide (u = sg i) := by
    intro i hi u
    rcases i with _ | i
    · simp only [isv_V, hv_getD_tk, dcv_getD_drop]
      by_cases hu : u < n
      · rw [hy0 u hu]; simp [hu]
      · have := hsg 0 (by omega)
        simp only [hu, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    · simp only [isv_V, hv_getD_tk, dcv_getD_drop]
      by_cases hu : u < n
      · rw [show n * n + n + 2 * n * i + u = n * n + n + (2 * i) * n + u by ring,
          hyE (2 * i) (by omega) u hu, he0]
        simp [hu]
      · have := hsg (i + 1) (by omega)
        simp only [hu, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
  have hD : ∀ i < k, ∀ u, (isv_D n y i).getD u false = decide (u = par i) := by
    intro i hi u
    simp only [isv_D, hv_getD_tk, dcv_getD_drop]
    by_cases hu : u < n
    · rw [show n * n + 2 * n + 2 * n * i + u = n * n + n + (2 * i + 1) * n + u by ring,
        hyE (2 * i + 1) (by omega) u hu, he1]
      simp [hu]
    · have := hparlt i hi
      simp only [hu, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hI : ∀ u, (List.replicate n false).getD u false = false := dcv_getD_rep n
  have hFc := dcv_chain_complete _ _ n n (isv_length_Fb n y) hI f hFb hfinj
  have hVc := dcv_chain_complete _ _ n n (isv_length_V n y) hI sg hV hinj
  -- no loop at the root
  have hsg0tail : sg 0 ∉ σ.tail := by
    intro h
    obtain ⟨b, hb1, hb2, he⟩ := hmemtail _ h
    have := hinj b hb2 0 (by omega) he; omega
  refine ⟨y, hyl, hFc, hVc 0 (by omega), ?_, fun i hi => ⟨?_, ?_, hVc _ (by omega), ?_, ?_, ?_⟩⟩
  · rw [← Bool.not_eq_true, isv_eT_iff]
    rintro ⟨u, v, hpos, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · rw [hV 0 (by omega)] at h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      subst h1 h2
      rcases hall _ (hsg 0 (by omega)) _ (hsg 0 (by omega)) (Or.inl hpos) with h | h <;>
        exact hsg0tail h.1
  · -- the parent block
    rw [hv_permOk_iff]
    exact ⟨par i, hD i hi, rfl⟩
  · rw [dcv_hit_iff]
    obtain ⟨i', hi', he'⟩ := hparmem i hi
    refine ⟨par i, by rw [hD i hi]; simp, ?_⟩
    rw [dcv_acc_bit _ _ n (isv_length_V n y) hI]
    exact ⟨i', by omega, by rw [hV i' (by omega), he']; simp⟩
  · rw [isv_eT_iff]
    rcases hadj i hi with h | h
    · exact ⟨sg (i + 1), par i, h, Or.inl ⟨by rw [hV _ (by omega)]; simp,
        by rw [hD i hi]; simp⟩⟩
    · exact ⟨par i, sg (i + 1), h, Or.inr ⟨by rw [hD i hi]; simp,
        by rw [hV _ (by omega)]; simp⟩⟩
  · -- no other edge to the earlier vertices
    rw [← Bool.not_eq_true, isv_eT_iff]
    have hEb : ∀ w, (isv_mn (dcv_acc (isv_V n y) (List.replicate n false) (i + 2))
        (isv_D n y i)).getD w false = true → ∃ b ≤ i + 1, sg b = w ∧ w ≠ par i := by
      intro w hw
      rw [isv_getD_mn, Bool.and_eq_true, dcv_acc_bit _ _ n (isv_length_V n y) hI,
        hD i hi] at hw
      obtain ⟨⟨b, hb, hbw⟩, hne⟩ := hw
      rw [hV b (by omega), decide_eq_true_eq] at hbw
      refine ⟨b, by omega, hbw.symm, ?_⟩
      simpa using hne
    have hcontra : ∀ w, (∃ b ≤ i + 1, sg b = w ∧ w ≠ par i) → ¬ adjR T (sg (i + 1)) w := by
      rintro w ⟨b, hb, rfl, hne⟩ h
      rcases hall _ (hsg _ (by omega)) _ (hsg b (by omega)) h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hne h2.symm
      · obtain ⟨b', hb1, hb2, he⟩ := hmemtail _ h1
        obtain rfl : b = b' := (hinj _ hb2 _ (by omega) he).symm
        have hm := (hpar b hb1 (by omega)).1
        change p (sg b) ∈ σ.take b at hm
        rw [h2, List.mem_take_iff_getElem] at hm
        obtain ⟨c, hc, hce⟩ := hm
        have : sg c = sg (i + 1) := by
          simp only [sg]; rw [List.getD_eq_getElem _ _ (by omega), hce]
        have := hinj c (by omega) (i + 1) (by omega) this
        omega
    rintro ⟨u, v, hpos, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [hV _ (by omega), decide_eq_true_eq] at h1
      subst h1
      exact hcontra v (hEb v h2) (Or.inl hpos)
    · rw [hV _ (by omega), decide_eq_true_eq] at h2
      subst h2
      exact hcontra u (hEb u h1) (Or.inr hpos)
  · -- the image edge
    have hgl : sg (i + 1) < n := hsg _ (by omega)
    have hA := isv_getD_lk n y (y.drop (n * n + 2 * n + 2 * n * i + n)) (isv_V n y (i + 1))
      (sg (i + 1)) hgl (isv_length_V n y _) (hV _ (by omega))
    have hDl := isv_getD_lk n y (y.drop (n * n + 2 * n + 2 * n * i + n)) (isv_D n y i)
      (par i) (hparlt i hi) (isv_length_D n y _) (hD i hi)
    rw [hv_edgeB_iff]
    simp only [hA, hDl, hFb _ hgl, hFb _ (hparlt i hi), decide_eq_true_eq]
    rcases hmap _ hgl _ (hparlt i hi) (hadj i hi) with h | h
    · refine ⟨f (sg (i + 1)), f (par i), ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [← isv_entR_take _ _ _ _ (hfl _ hgl)]; exact h
    · refine ⟨f (par i), f (sg (i + 1)), ?_, Or.inr ⟨rfl, rfl⟩⟩
      rw [← isv_entR_take _ _ _ _ (hfl _ (hparlt i hi))]; exact h

end Pnp.Karp.IsoTree
