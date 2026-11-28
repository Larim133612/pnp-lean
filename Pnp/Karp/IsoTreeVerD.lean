import Pnp.Karp.IsoTreeVerC

/-!
# ISOMORPHIC SPANNING TREE ∈ NP: soundness of the checks

`isv_sound`: a certificate passing all checks gives a rooted spanning tree `(σ, p)` of `T`
using all edges of `T` (`IsTreeR`) and a bijection `f` mapping every edge of `T` to an edge of
`G`.  The edges of `T` from `σᵢ` to the earlier vertices go only to the parent (the negative
check of step `i`), which gives the last condition of `IsTreeR`.
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

theorem isv_entR_take (rows : List (List SatSym)) (n a b : ℕ) (ha : a < n) :
    entR (rows.take n) a b = (rows.getD a []).getD b zero := by
  unfold entR
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, ha]

theorem isv_adjR_symm {M : List (List SatSym)} {u v : ℕ} (h : adjR M u v) : adjR M v u :=
  h.symm

/-- A one-to-one map of `[0, n)` into `[0, n)` lists a permutation. -/
theorem isv_perm_of_inj (n : ℕ) (g : ℕ → ℕ) (hlt : ∀ i < n, g i < n)
    (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j) :
    ((List.range n).map g).Perm (List.range n) := by
  have hnd : ((List.range n).map g).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hinj a (List.mem_range.1 ha) b
      (List.mem_range.1 hb) h) List.nodup_range
  have hsub : (List.range n).map g ⊆ List.range n := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simpa using hlt a ha
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)

theorem isv_sound (rows : List (List SatSym)) (n : ℕ) (hn1 : 1 ≤ n) (y : Str)
    (hF : ∀ u < n, hv_permOk (isv_Fb n y u)
      (dcv_acc (isv_Fb n y) (List.replicate n false) u) = true)
    (h0 : hv_permOk (isv_V n y 0) (List.replicate n false) = true)
    (hloop : isv_eT rows n (isv_V n y 0) (isv_V n y 0) = false)
    (hs : ∀ i < n - 1, isv_step rows n y i) :
    IsTreeR n (rows.drop n) ∧ ∃ f : ℕ → ℕ, ((List.range n).map f).Perm (List.range n) ∧
      ∀ u < n, ∀ v < n, adjR (rows.drop n) u v → adjR (rows.take n) (f u) (f v) := by
  classical
  set k := n - 1 with hk
  set T := rows.drop n
  have hI : ∀ u, (List.replicate n false).getD u false = false := dcv_getD_rep n
  -- the bijection
  obtain ⟨f, hf1, hf2, hf3⟩ := dcv_chain_sound _ _ n n (isv_length_Fb n y) hI hF
  -- the vertex chain
  have hVc : ∀ i < n, hv_permOk (isv_V n y i)
      (dcv_acc (isv_V n y) (List.replicate n false) i) = true := by
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact (hs i (by omega)).2.2.1
  obtain ⟨g, hg1, hg2, hg3⟩ := dcv_chain_sound _ _ n n (isv_length_V n y) hI hVc
  -- the parents
  have hDex : ∀ i < k, ∃ u, (∀ v, (isv_D n y i).getD v false = decide (v = u)) ∧
      ([] : Str).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (hs i hi).1
  choose! par hpar1 _ using hDex
  have hbitV : ∀ i < n, ∀ u, (isv_V n y i).getD u false = true ↔ u = g i := by
    intro i hi u; rw [hg1 i hi]; simp
  have hbitD : ∀ i < k, ∀ u, (isv_D n y i).getD u false = true ↔ u = par i := by
    intro i hi u; rw [hpar1 i hi]; simp
  have hparlt : ∀ i < k, par i < n := by
    intro i hi
    have := dcv_getD_lt (X := isv_D n y i) (u := par i) (by rw [hpar1 i hi]; simp)
    rwa [isv_length_D] at this
  have hparmem : ∀ j < k, ∃ i' < j + 1, g i' = par j := by
    intro j hj
    obtain ⟨u, hu1, hu2⟩ := (dcv_hit_iff _ _).1 (hs j hj).2.1
    rw [hbitD j hj] at hu1
    obtain ⟨i', hi', hb⟩ := (dcv_acc_bit _ _ n (isv_length_V n y) hI (j + 1) u).1 hu2
    rw [hbitV i' (by omega)] at hb
    exact ⟨i', hi', by rw [← hb, hu1]⟩
  -- the tree edges
  have hedge : ∀ j < k, adjR T (g (j + 1)) (par j) := by
    intro j hj
    obtain ⟨u, v, hpos, h⟩ := (isv_eT_iff _ _ _ _).1 (hs j hj).2.2.2.1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hbitV _ (by omega)] at h1; rw [hbitD j hj] at h2
      subst h1 h2
      exact Or.inl hpos
    · rw [hbitD j hj] at h1; rw [hbitV _ (by omega)] at h2
      subst h1 h2
      exact Or.inr hpos
  -- no other edges to earlier vertices
  have hneg : ∀ j < k, ∀ b ≤ j + 1, adjR T (g (j + 1)) (g b) → g b = par j := by
    intro j hj b hb hadj
    by_contra hne
    have hE : (isv_mn (dcv_acc (isv_V n y) (List.replicate n false) (j + 2))
        (isv_D n y j)).getD (g b) false = true := by
      rw [isv_getD_mn, Bool.and_eq_true]
      refine ⟨(dcv_acc_bit _ _ n (isv_length_V n y) hI (j + 2) (g b)).2
        ⟨b, by omega, by rw [hbitV b (by omega)]⟩, ?_⟩
      cases hc : (isv_D n y j).getD (g b) false
      · rfl
      · exact absurd ((hbitD j hj _).1 hc) hne
    have hX : (isv_V n y (j + 1)).getD (g (j + 1)) false = true := by
      rw [hbitV _ (by omega)]
    have := (hs j hj).2.2.2.2.1
    rw [← Bool.not_eq_true, isv_eT_iff] at this
    rcases hadj with h | h
    · exact this ⟨_, _, h, Or.inl ⟨hX, hE⟩⟩
    · exact this ⟨_, _, h, Or.inr ⟨hE, hX⟩⟩
  have hroot : ¬ adjR T (g 0) (g 0) := by
    intro h
    have hX : (isv_V n y 0).getD (g 0) false = true := by rw [hbitV 0 (by omega)]
    rw [← Bool.not_eq_true, isv_eT_iff] at hloop
    rcases h with h | h <;> exact hloop ⟨_, _, h, Or.inl ⟨hX, hX⟩⟩
  -- the image edges
  have hgedge : ∀ j < k, adjR (rows.take n) (f (g (j + 1))) (f (par j)) := by
    intro j hj
    have hA := isv_getD_lk n y (y.drop (n * n + 2 * n + 2 * n * j + n)) (isv_V n y (j + 1))
      (g (j + 1)) (hg2 _ (by omega)) (isv_length_V n y _) (hg1 _ (by omega))
    have hD := isv_getD_lk n y (y.drop (n * n + 2 * n + 2 * n * j + n)) (isv_D n y j)
      (par j) (hparlt j hj) (isv_length_D n y _) (hpar1 j hj)
    obtain ⟨u, v, hpos, h⟩ := (hv_edgeB_iff _ _ _).1 (hs j hj).2.2.2.2.2
    have hgl : g (j + 1) < n := hg2 (j + 1) (by omega)
    simp only [hA, hD, hf1 (g (j + 1)) hgl, hf1 (par j) (hparlt j hj), decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rw [isv_entR_take _ _ _ _ (hf2 _ hgl)]; exact hpos
    · right; rw [isv_entR_take _ _ _ _ (hf2 _ (hparlt j hj))]; exact hpos
  -- the ordering
  set σ : List ℕ := (List.range n).map g with hσdef
  have hσl : σ.length = n := by simp [σ]
  have hσg : ∀ i < n, σ.getD i 0 = g i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa [σ] using hi)]
    simp [σ]
  have hperm : σ.Perm (List.range n) := isv_perm_of_inj n g hg2 hg3
  have hsurj : ∀ u < n, ∃ a < n, g a = u := by
    intro u hu
    have : u ∈ σ := hperm.symm.subset (List.mem_range.2 hu)
    simp only [σ, List.mem_map, List.mem_range] at this
    exact this
  have htail : ∀ a, 1 ≤ a → a < n → g a ∈ σ.tail := by
    intro a ha1 ha2
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hσdef, hm, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    exact List.mem_map.2 ⟨a - 1, List.mem_range.2 (by omega), by simp; congr 1; omega⟩
  let p : ℕ → ℕ := fun v => if h : ∃ i, i < k ∧ g (i + 1) = v then par (Classical.choose h) else 0
  have hp : ∀ i < k, p (g (i + 1)) = par i := by
    intro i hi
    have hex : ∃ i', i' < k ∧ g (i' + 1) = g (i + 1) := ⟨i, hi, rfl⟩
    have hc := Classical.choose_spec hex
    have : Classical.choose hex = i := by
      have := hg3 _ (by omega) _ (by omega) hc.2; omega
    simp only [p, dif_pos hex, this]
  -- every edge of `T` is a tree edge
  have hall : ∀ u < n, ∀ v < n, adjR T u v → (u ∈ σ.tail ∧ p u = v) ∨ (v ∈ σ.tail ∧ p v = u) := by
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := hsurj u hu
    obtain ⟨b, hb, rfl⟩ := hsurj v hv
    have key : ∀ a < n, ∀ b < n, b ≤ a → adjR T (g a) (g b) → 1 ≤ a ∧ p (g a) = g b := by
      intro a ha b hb hba h
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · obtain rfl : b = 0 := by omega
        exact absurd h hroot
      · obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
        have h1 := hneg j (by omega) b hba h
        refine ⟨by omega, ?_⟩
        rw [hp j (by omega), h1]
    rcases le_total b a with hba | hab
    · obtain ⟨h1, h2⟩ := key a ha b hb hba huv
      have hne : a ≠ b := by
        rintro rfl
        obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
        rw [hp j (by omega)] at h2
        obtain ⟨i', hi', he⟩ := hparmem j (by omega)
        rw [← he] at h2
        have := hg3 _ (by omega) _ (by omega) h2; omega
      exact Or.inl ⟨htail a h1 ha, h2⟩
    · obtain ⟨h1, h2⟩ := key b hb a ha hab (isv_adjR_symm huv)
      exact Or.inr ⟨htail b h1 hb, h2⟩
  refine ⟨⟨σ, p, hperm, ?_, ?_⟩, f, isv_perm_of_inj n f hf2 hf3, ?_⟩
  · intro i hi1 hi2
    rw [hσl] at hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < k := by omega
    rw [hσg _ hi2, hp j hj]
    refine ⟨?_, hedge j hj⟩
    obtain ⟨i', hi', hb⟩ := hparmem j hj
    rw [List.mem_take_iff_getElem]
    refine ⟨i', by simp [σ]; omega, ?_⟩
    simp only [σ, List.getElem_map, List.getElem_range]
    exact hb
  · exact hall
  · intro u hu v hv huv
    have himg : ∀ a, 1 ≤ a → a < n → adjR (rows.take n) (f (g a)) (f (p (g a))) := by
      intro a ha1 ha2
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [hp j (by omega)]
      exact hgedge j (by omega)
    have hmem : ∀ w ∈ σ.tail, ∃ a, 1 ≤ a ∧ a < n ∧ g a = w := by
      intro w hw
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hσdef, hm, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map] at hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
      exact ⟨c + 1, by omega, by rw [List.mem_range] at hc; omega, rfl⟩
    rcases hall u hu v hv huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a, ha1, ha2, rfl⟩ := hmem u h1
      rw [← h2]; exact himg a ha1 ha2
    · obtain ⟨a, ha1, ha2, rfl⟩ := hmem v h1
      rw [← h2]; exact isv_adjR_symm (himg a ha1 ha2)

end Pnp.Karp.IsoTree
