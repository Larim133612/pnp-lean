import Pnp.Karp.OpenShopRedA

/-!
# OPEN-SHOP SCHEDULING: correctness of the reduction from PARTITION

`part_iff_os`: a PARTITION instance `w` is a yes-instance iff its OPEN-SHOP SCHEDULING instance
`OSI w` is one.  With `n` items, `aᵢ = bv asᵢ`, `T = ⌊S/2⌋`: task `t < 3n` is item `t / 3` on
processor `t % 3` (length `a_{t/3}`), tasks `3n, 3n+1, 3n+2` are the extra job (length `T`),
deadline `3T`.

* (⇒) the Latin-square schedule of the half `A` (prefix sums inside the slots `[0,T)`,
  `[T,2T)`, `[2T,3T)`);
* (⇐) the processor whose extra task starts at `T` splits the items into those finishing by `T`
  and those starting at `2T`, each of total length `≤ T` (`osr_disj_sum`).
-/

namespace Pnp.Karp.OpenShop

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.Partition Pnp.Karp.ShortWt

/-- The task length of the instance in terms of `n`, the item values `a` and `T`. -/
def osr_len (n : ℕ) (a : ℕ → ℕ) (T t : ℕ) : ℕ := if t < 3 * n then a (t / 3) else T

/-- The schedule condition of the instance in terms of `n`, `a` and `T`. -/
def osr_Sch (n : ℕ) (a : ℕ → ℕ) (T : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ t < 3 * n + 3, s t + osr_len n a T t ≤ 3 * T) ∧
    ∀ t < 3 * n + 3, ∀ u < 3 * n + 3, t ≠ u → (t / 3 = u / 3 ∨ t % 3 = u % 3) →
      s t + osr_len n a T t ≤ s u ∨ s u + osr_len n a T u ≤ s t

theorem osr_os_iff (w : List SatSym) :
    OSLang (OSI w) ↔ ∃ s, osr_Sch (clauses w).length (fun i => bv ((clauses w).getD i []))
      (totSum (clauses w) / 2) s := by
  unfold OSLang
  rw [osr_clauses]
  dsimp only
  rw [osr_length_J, osr_bv_dRow, swr_bv_half]
  have htl : ∀ t < 3 * (clauses w).length + 3,
      tl (osr_trip (clauses w) ++ [half (clauses w), half (clauses w), half (clauses w)]) t =
        osr_len (clauses w).length (fun i => bv ((clauses w).getD i []))
          (totSum (clauses w) / 2) t := by
    intro t ht
    rw [osr_tl _ _ _ ht, osr_len, swr_bv_half]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  constructor
  · rintro ⟨s, h1, h2⟩
    refine ⟨s, fun t ht => ?_, fun t ht u hu htu hp => ?_⟩
    · rw [← htl t ht]; exact h1 t ht
    · rw [← htl t ht, ← htl u hu]; exact h2 t ht u hu htu hp
  · rintro ⟨s, h1, h2⟩
    refine ⟨s, fun t ht => ?_, fun t ht u hu htu hp => ?_⟩
    · rw [htl t ht]; exact h1 t ht
    · rw [htl t ht, htl u hu]; exact h2 t ht u hu htu hp

/-! ## (⇒) The Latin-square schedule -/

/-- The schedule of the selection `g` (prefix sums `PA`, `PB` of the two halves): job `i`,
processor `k`. -/
def osr_sched (n T : ℕ) (g : ℕ → Bool) (PA PB : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if i < n then
    (if g i then (if k = 0 then T + PA i else if k = 1 then PA i else 2 * T + PA i)
     else (if k = 0 then 2 * T + PB i else if k = 1 then T + PB i else PB i))
  else (if k = 0 then 0 else if k = 1 then 2 * T else T)

theorem osr_forward_core (n : ℕ) (a : ℕ → ℕ) (T : ℕ) (g : ℕ → Bool)
    (hA : ∑ j ∈ Finset.range n, (if g j then a j else 0) = T)
    (hB : ∑ j ∈ Finset.range n, (if g j then 0 else a j) = T) :
    ∃ s, osr_Sch n a T s := by
  set PA : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, (if g j then a j else 0) with hPA
  set PB : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, (if g j then 0 else a j) with hPB
  have mA : ∀ i j, i < j → PA i + (if g i then a i else 0) ≤ PA j := by
    intro i j hij
    simp only [hPA]
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hij)
  have mB : ∀ i j, i < j → PB i + (if g i then 0 else a i) ≤ PB j := by
    intro i j hij
    simp only [hPB]
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hij)
  have hAn : PA n = T := hA
  have hBn : PB n = T := hB
  refine ⟨fun t => osr_sched n T g PA PB (t / 3) (t % 3), ?_, ?_⟩
  · intro t ht
    obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 3 ∧ t = 3 * i + k := ⟨t / 3, t % 3, by omega, by omega⟩
    have e1 : (3 * i + k) / 3 = i := by omega
    have e2 : (3 * i + k) % 3 = k := by omega
    simp only [e1, e2, osr_sched, osr_len]
    by_cases hi : i < n
    · have hl : 3 * i + k < 3 * n := by omega
      have f1 := mA i n hi
      have f2 := mB i n hi
      cases hg : g i <;> simp only [hg, hi, hl, if_true, if_false, Bool.false_eq_true] at f1 f2 ⊢ <;>
        split_ifs <;> omega
    · have hl : ¬ 3 * i + k < 3 * n := by omega
      simp only [hi, hl, if_false]
      split_ifs <;> omega
  · intro t ht u hu htu hp
    obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 3 ∧ t = 3 * i + k := ⟨t / 3, t % 3, by omega, by omega⟩
    obtain ⟨j, k', hk', rfl⟩ : ∃ i k, k < 3 ∧ u = 3 * i + k := ⟨u / 3, u % 3, by omega, by omega⟩
    have e1 : (3 * i + k) / 3 = i := by omega
    have e2 : (3 * i + k) % 3 = k := by omega
    have e3 : (3 * j + k') / 3 = j := by omega
    have e4 : (3 * j + k') % 3 = k' := by omega
    rw [e1, e3, e2, e4] at hp
    simp only [e1, e2, e3, e4, osr_sched, osr_len]
    have hin : i ≤ n := by omega
    have hjn : j ≤ n := by omega
    by_cases hi : i < n <;> by_cases hj : j < n
    · have hl : 3 * i + k < 3 * n := by omega
      have hl' : 3 * j + k' < 3 * n := by omega
      have f1 := mA i n hi
      have f2 := mB i n hi
      have f3 := mA j n hj
      have f4 := mB j n hj
      rcases Nat.lt_trichotomy i j with hij | rfl | hij
      · have f5 := mA i j hij
        have f6 := mB i j hij
        cases hg : g i <;> cases hg' : g j <;>
          simp only [hg, hg', hi, hj, hl, hl', if_true, if_false, Bool.false_eq_true]
            at f1 f2 f3 f4 f5 f6 ⊢ <;> split_ifs <;> omega
      · cases hg : g i <;>
          simp only [hg, hi, hl, hl', if_true, if_false, Bool.false_eq_true] at f1 f2 ⊢ <;>
          split_ifs <;> omega
      · have f5 := mA j i hij
        have f6 := mB j i hij
        cases hg : g i <;> cases hg' : g j <;>
          simp only [hg, hg', hi, hj, hl, hl', if_true, if_false, Bool.false_eq_true]
            at f1 f2 f3 f4 f5 f6 ⊢ <;> split_ifs <;> omega
    · have hl : 3 * i + k < 3 * n := by omega
      have hl' : ¬ 3 * j + k' < 3 * n := by omega
      have f1 := mA i n hi
      have f2 := mB i n hi
      cases hg : g i <;>
        simp only [hg, hi, hj, hl, hl', if_true, if_false, Bool.false_eq_true] at f1 f2 ⊢ <;>
        split_ifs <;> omega
    · have hl : ¬ 3 * i + k < 3 * n := by omega
      have hl' : 3 * j + k' < 3 * n := by omega
      have f3 := mA j n hj
      have f4 := mB j n hj
      cases hg' : g j <;>
        simp only [hg', hi, hj, hl, hl', if_true, if_false, Bool.false_eq_true] at f3 f4 ⊢ <;>
        split_ifs <;> omega
    · have hl : ¬ 3 * i + k < 3 * n := by omega
      have hl' : ¬ 3 * j + k' < 3 * n := by omega
      simp only [hi, hj, hl, hl', if_false]
      split_ifs <;> omega

theorem osr_forward (w : List SatSym) (h : PartLang w) : OSLang (OSI w) := by
  obtain ⟨y, hy⟩ := h
  rw [osr_os_iff]
  set as := clauses w
  have hsel := osr_sel_getD as y
  have htot := osr_tot_range as
  have hsplit : ∀ j, (if y.getD j false then bv (as.getD j []) else 0) +
      (if y.getD j false then 0 else bv (as.getD j [])) = bv (as.getD j []) := by
    intro j; split_ifs <;> simp
  have hsum := Finset.sum_add_distrib (s := Finset.range as.length)
    (f := fun j => if y.getD j false then bv (as.getD j []) else 0)
    (g := fun j => if y.getD j false then 0 else bv (as.getD j []))
  simp only [hsplit] at hsum
  apply osr_forward_core _ _ _ (fun j => y.getD j false) <;> omega

/-! ## (⇐) The middle extra task splits the items -/

theorem osr_backward_core (n : ℕ) (a : ℕ → ℕ) (T : ℕ) (s : ℕ → ℕ) (hs : osr_Sch n a T s) :
    ∃ g : ℕ → Bool, ∑ j ∈ Finset.range n, (if g j then a j else 0) ≤ T ∧
      ∑ j ∈ Finset.range n, (if g j then 0 else a j) ≤ T := by
  obtain ⟨h1, h2⟩ := hs
  have lE : ∀ k < 3, osr_len n a T (3 * n + k) = T := by
    intro k _; simp [osr_len]
  have lI : ∀ i < n, ∀ k < 3, osr_len n a T (3 * i + k) = a i := by
    intro i hi k hk
    have e : (3 * i + k) / 3 = i := by omega
    simp only [osr_len, e]; rw [if_pos (by omega)]
  -- the extra task starting at `T`
  obtain ⟨p, hp, hsp⟩ : ∃ p < 3, s (3 * n + p) = T := by
    have b0 := h1 (3 * n + 0) (by omega)
    have b1 := h1 (3 * n + 1) (by omega)
    have b2 := h1 (3 * n + 2) (by omega)
    have d01 := h2 (3 * n + 0) (by omega) (3 * n + 1) (by omega) (by omega) (Or.inl (by omega))
    have d02 := h2 (3 * n + 0) (by omega) (3 * n + 2) (by omega) (by omega) (Or.inl (by omega))
    have d12 := h2 (3 * n + 1) (by omega) (3 * n + 2) (by omega) (by omega) (Or.inl (by omega))
    rw [lE 0 (by omega)] at b0 d01 d02
    rw [lE 1 (by omega)] at b1 d01 d12
    rw [lE 2 (by omega)] at b2 d02 d12
    by_cases e0 : s (3 * n + 0) = T
    · exact ⟨0, by omega, e0⟩
    by_cases e1 : s (3 * n + 1) = T
    · exact ⟨1, by omega, e1⟩
    exact ⟨2, by omega, by omega⟩
  -- the items on processor `p`
  have side : ∀ i < n, s (3 * i + p) + a i ≤ T ∨ (2 * T ≤ s (3 * i + p) ∧
      s (3 * i + p) + a i ≤ 3 * T) := by
    intro i hi
    have b := h1 (3 * i + p) (by omega)
    have d := h2 (3 * i + p) (by omega) (3 * n + p) (by omega) (by omega) (Or.inr (by omega))
    rw [lI i hi p hp] at b d
    rw [lE p hp, hsp] at d
    omega
  have dis : ∀ i < n, ∀ j < n, i ≠ j →
      s (3 * i + p) + a i ≤ s (3 * j + p) ∨ s (3 * j + p) + a j ≤ s (3 * i + p) := by
    intro i hi j hj hij
    have d := h2 (3 * i + p) (by omega) (3 * j + p) (by omega) (by omega) (Or.inr (by omega))
    rwa [lI i hi p hp, lI j hj p hp] at d
  refine ⟨fun i => decide (s (3 * i + p) + a i ≤ T), ?_, ?_⟩
  · rw [← Finset.sum_filter]
    have := osr_disj_sum ((Finset.range n).filter fun i => decide (s (3 * i + p) + a i ≤ T) = true)
      (fun i => s (3 * i + p)) a 0 T
      (fun i hi => by simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hi; omega)
      (fun i hi j hj hij => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact dis i hi.1 j hj.1 hij)
    omega
  · have e : ∀ j, (if decide (s (3 * j + p) + a j ≤ T) = true then 0 else a j) =
        if ¬ (decide (s (3 * j + p) + a j ≤ T) = true) then a j else 0 := by
      intro j; split_ifs <;> simp_all
    simp only [e]
    rw [← Finset.sum_filter]
    have := osr_disj_sum
      ((Finset.range n).filter fun i => ¬ (decide (s (3 * i + p) + a i ≤ T) = true))
      (fun i => s (3 * i + p)) a (2 * T) (3 * T)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hi
        have := side i hi.1; omega)
      (fun i hi j hj hij => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact dis i hi.1 j hj.1 hij)
    omega

theorem osr_backward (w : List SatSym) (h : OSLang (OSI w)) : PartLang w := by
  rw [osr_os_iff] at h
  obtain ⟨s, hs⟩ := h
  unfold PartLang
  set as := clauses w
  obtain ⟨g, hA, hB⟩ := osr_backward_core _ _ _ s hs
  refine ⟨(List.range as.length).map g, ?_⟩
  rw [swr_sel_range]
  have htot := osr_tot_range as
  have hsplit : ∀ j, (if g j then bv (as.getD j []) else 0) +
      (if g j then 0 else bv (as.getD j [])) = bv (as.getD j []) := by
    intro j; split_ifs <;> simp
  have hsum := Finset.sum_add_distrib (s := Finset.range as.length)
    (f := fun j => if g j then bv (as.getD j []) else 0)
    (g := fun j => if g j then 0 else bv (as.getD j []))
  simp only [hsplit] at hsum
  omega

/-- **Correctness of the reduction** PARTITION → OPEN-SHOP SCHEDULING. -/
theorem part_iff_os (w : List SatSym) : PartLang w ↔ OSLang (OSI w) :=
  ⟨osr_forward w, osr_backward w⟩

end Pnp.Karp.OpenShop
