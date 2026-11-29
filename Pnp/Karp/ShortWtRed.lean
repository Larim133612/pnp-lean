import Pnp.Karp.ShortWt
import Pnp.Karp.PartRed

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH: correctness of the reduction from PARTITION

`part_iff_sw`: a PARTITION instance `w` is a yes-instance iff its SHORTEST WEIGHT-CONSTRAINED
PATH instance `SWI w` is one.
-/

namespace Pnp.Karp.ShortWt

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.Partition

/-! ## The rows of the instance -/

/-- The twelve rows of item `i` (value row `a`). -/
def swr_blk (n i : ℕ) (a : List SatSym) : List (List SatSym) :=
  [zr i, zr (i + 1), a, [], zr i, zr (n + 1 + i), [], a, zr (n + 1 + i), zr (i + 1), [], []]

theorem swr_swE_cons (n i : ℕ) (a : List SatSym) (as : List (List SatSym)) :
    swE n i (a :: as) = swr_blk n i a ++ swE n (i + 1) as := rfl

theorem swr_length_swE (n : ℕ) : ∀ (i : ℕ) (as : List (List SatSym)),
    (swE n i as).length = 12 * as.length
  | _, [] => rfl
  | i, a :: as => by
    rw [swr_swE_cons, List.length_append, swr_length_swE n (i + 1) as]
    simp [swr_blk]; ring

theorem swr_getD_swE (n : ℕ) : ∀ (as : List (List SatSym)) (k i m : ℕ), i < as.length → m < 12 →
    (swE n k as).getD (12 * i + m) [] = (swr_blk n (k + i) (as.getD i [])).getD m []
  | [], _, _, _, h, _ => by simp at h
  | a :: as, k, 0, m, _, hm => by
    rw [swr_swE_cons, List.getD_append _ _ _ _ (by simp [swr_blk]; omega)]
    simp
  | a :: as, k, i + 1, m, h, hm => by
    rw [swr_swE_cons, List.getD_append_right _ _ _ _ (by simp [swr_blk]; omega)]
    have ih := swr_getD_swE n as (k + 1) i m (by simp at h; omega) hm
    have e1 : 12 * (i + 1) + m - (swr_blk n k a).length = 12 * i + m := by simp [swr_blk]; omega
    rw [e1, ih]; simp [Nat.add_assoc, Nat.add_comm 1 i]

/-! ## The edges -/

theorem swr_eF (as : List (List SatSym)) (k t j : ℕ) (hk : k < as.length) (ht : t < 3)
    (hj : j < 4) :
    eF (swE as.length 0 as) (3 * k + t) j = (swr_blk as.length k (as.getD k [])).getD (4 * t + j) [] := by
  unfold eF
  have e : 4 * (3 * k + t) + j = 12 * k + (4 * t + j) := by ring
  rw [e, swr_getD_swE _ _ _ _ _ hk (by omega), Nat.zero_add]

theorem swr_e0 (as : List (List SatSym)) (k : ℕ) (hk : k < as.length) :
    (eF (swE as.length 0 as) (3 * k) 0).length = k ∧
    (eF (swE as.length 0 as) (3 * k) 1).length = k + 1 ∧
    eL (swE as.length 0 as) (3 * k) = bv (as.getD k []) ∧ eW (swE as.length 0 as) (3 * k) = 0 := by
  have h := fun j hj => swr_eF as k 0 j hk (by omega) hj
  simp only [Nat.add_zero] at h
  unfold eL eW
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp [swr_blk, zr, bv]

theorem swr_e1 (as : List (List SatSym)) (k : ℕ) (hk : k < as.length) :
    (eF (swE as.length 0 as) (3 * k + 1) 0).length = k ∧
    (eF (swE as.length 0 as) (3 * k + 1) 1).length = as.length + 1 + k ∧
    eL (swE as.length 0 as) (3 * k + 1) = 0 ∧
    eW (swE as.length 0 as) (3 * k + 1) = bv (as.getD k []) := by
  have h := fun j hj => swr_eF as k 1 j hk (by omega) hj
  unfold eL eW
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp [swr_blk, zr, bv]

theorem swr_e2 (as : List (List SatSym)) (k : ℕ) (hk : k < as.length) :
    (eF (swE as.length 0 as) (3 * k + 2) 0).length = as.length + 1 + k ∧
    (eF (swE as.length 0 as) (3 * k + 2) 1).length = k + 1 ∧
    eL (swE as.length 0 as) (3 * k + 2) = 0 ∧ eW (swE as.length 0 as) (3 * k + 2) = 0 := by
  have h := fun j hj => swr_eF as k 2 j hk (by omega) hj
  unfold eL eW
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp [swr_blk, zr, bv]

theorem swr_nE (as : List (List SatSym)) : nE (swE as.length 0 as) = 3 * as.length := by
  unfold nE; rw [swr_length_swE]; omega

/-! ## Walks -/

/-- A walk from `v` through the vertices `σ` along the edges `π`. -/
def swr_Ch (E : List (List SatSym)) : ℕ → List ℕ → List ℕ → Prop
  | _, [], [] => True
  | v, u :: σ, e :: π => Joins E e v u ∧ swr_Ch E u σ π
  | _, _, _ => False

theorem swr_Ch_getD (E : List (List SatSym)) : ∀ (v : ℕ) (σ π : List ℕ), swr_Ch E v σ π →
    (v :: σ).length = π.length + 1 ∧
      ∀ i < π.length, Joins E (π.getD i 0) ((v :: σ).getD i 0) ((v :: σ).getD (i + 1) 0)
  | _, [], [], _ => by simp
  | _, [], _ :: _, h => by simp [swr_Ch] at h
  | _, _ :: _, [], h => by simp [swr_Ch] at h
  | v, u :: σ, e :: π, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := swr_Ch_getD E u σ π h2
    refine ⟨by simp at ih1 ⊢; omega, fun i hi => ?_⟩
    cases i with
    | zero => simpa using h1
    | succ i => simpa using ih2 i (by simp at hi; omega)

/-! ## The path of a half -/

/-- The vertices after `k` of the path of the selection `y` through the items `bs`. -/
def swr_rest (n : ℕ) : ℕ → List Bool → List (List SatSym) → List ℕ
  | _, _, [] => []
  | k, y, _ :: bs => if y.headD false then (k + 1) :: swr_rest n (k + 1) y.tail bs
      else (n + 1 + k) :: (k + 1) :: swr_rest n (k + 1) y.tail bs

/-- The edges of the path of the selection `y` through the items `bs`. -/
def swr_pi : ℕ → List Bool → List (List SatSym) → List ℕ
  | _, _, [] => []
  | k, y, _ :: bs => if y.headD false then (3 * k) :: swr_pi (k + 1) y.tail bs
      else (3 * k + 1) :: (3 * k + 2) :: swr_pi (k + 1) y.tail bs

theorem swr_mem_rest (n : ℕ) : ∀ (k : ℕ) (y : List Bool) (bs : List (List SatSym)) (v : ℕ),
    v ∈ swr_rest n k y bs → (k < v ∧ v ≤ k + bs.length) ∨ n + 1 + k ≤ v
  | _, _, [], v, h => by simp [swr_rest] at h
  | k, y, b :: bs, v, h => by
    have ih := swr_mem_rest n (k + 1) y.tail bs v
    simp only [List.length_cons]
    by_cases hv : v ∈ swr_rest n (k + 1) y.tail bs
    · have := ih hv; omega
    · simp only [swr_rest] at h
      split at h <;> simp [hv] at h <;> omega

theorem swr_nodup_rest (n : ℕ) : ∀ (k : ℕ) (y : List Bool) (bs : List (List SatSym)),
    k + bs.length ≤ n → (swr_rest n k y bs).Nodup
  | _, _, [], _ => by simp [swr_rest]
  | k, y, b :: bs, h => by
    have ih := swr_nodup_rest n (k + 1) y.tail bs (by simp at h; omega)
    have hm := swr_mem_rest n (k + 1) y.tail bs
    simp only [List.length_cons] at h
    simp only [swr_rest]
    split
    · refine List.nodup_cons.2 ⟨fun hv => ?_, ih⟩
      have := hm _ hv; omega
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun hv => ?_, ih⟩⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨by omega, fun hv => ?_⟩
        have := hm _ hv; omega
      · have := hm _ hv; omega

theorem swr_last_rest (n : ℕ) : ∀ (k : ℕ) (y : List Bool) (bs : List (List SatSym)),
    (k :: swr_rest n k y bs).getLast? = some (k + bs.length)
  | _, _, [] => by simp [swr_rest]
  | k, y, b :: bs => by
    have ih := swr_last_rest n (k + 1) y.tail bs
    simp only [swr_rest]
    split
    · rw [List.getLast?_cons_cons, ih]; simp; omega
    · rw [List.getLast?_cons_cons, List.getLast?_cons_cons, ih]; simp; omega

theorem swr_length_rest (n : ℕ) : ∀ (k : ℕ) (y : List Bool) (bs : List (List SatSym)),
    (swr_rest n k y bs).length = (swr_pi k y bs).length
  | _, _, [] => rfl
  | k, y, b :: bs => by
    have ih := swr_length_rest n (k + 1) y.tail bs
    simp only [swr_rest, swr_pi]
    split <;> simp [ih]

theorem swr_mem_pi : ∀ (k : ℕ) (y : List Bool) (bs : List (List SatSym)) (e : ℕ),
    e ∈ swr_pi k y bs → e < 3 * (k + bs.length)
  | _, _, [], e, h => by simp [swr_pi] at h
  | k, y, b :: bs, e, h => by
    have ih := swr_mem_pi (k + 1) y.tail bs e
    simp only [List.length_cons]
    by_cases hv : e ∈ swr_pi (k + 1) y.tail bs
    · have := ih hv; omega
    · simp only [swr_pi] at h
      split at h <;> simp [hv] at h <;> omega

theorem swr_drop_succ (as bs : List (List SatSym)) (b : List SatSym) (k : ℕ)
    (h : as.drop k = b :: bs) : k < as.length ∧ as.getD k [] = b ∧ as.drop (k + 1) = bs := by
  have hk : k < as.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  refine ⟨hk, ?_, ?_⟩
  · have := congrArg List.head? h
    rw [List.head?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  · rw [← List.tail_drop, h]; rfl

theorem swr_ch_rest (as : List (List SatSym)) : ∀ (k : ℕ) (y : List Bool) (bs : List (List SatSym)),
    as.drop k = bs →
    swr_Ch (swE as.length 0 as) k (swr_rest as.length k y bs) (swr_pi k y bs) ∧
    ((swr_pi k y bs).map (eL (swE as.length 0 as))).sum = selSum bs y ∧
    ((swr_pi k y bs).map (eW (swE as.length 0 as))).sum = selSum bs (pr_cmpl bs y)
  | _, _, [], _ => by simp [swr_rest, swr_pi, swr_Ch, selSum]
  | k, y, b :: bs, h => by
    obtain ⟨hk, hb, hd⟩ := swr_drop_succ as bs b k h
    obtain ⟨ih1, ih2, ih3⟩ := swr_ch_rest as (k + 1) y.tail bs hd
    obtain ⟨a0, a1, a2, a3⟩ := swr_e0 as k hk
    obtain ⟨b0, b1, b2, b3⟩ := swr_e1 as k hk
    obtain ⟨c0, c1, c2, c3⟩ := swr_e2 as k hk
    rw [hb] at a2 b3
    simp only [swr_rest, swr_pi, selSum, pr_cmpl, List.headD_cons, List.tail_cons]
    by_cases hy : y.headD false = true
    swap
    · simp only [hy, Bool.false_eq_true, if_false, Bool.not_false, if_true, List.map_cons,
        List.sum_cons, swr_Ch, Joins]
      refine ⟨⟨Or.inl ⟨b0, b1⟩, Or.inl ⟨c0, c1⟩, ih1⟩, ?_, ?_⟩
      · rw [ih2, b2, c2]; simp
      · rw [ih3, b3, c3]; simp
    · simp only [hy, if_true, Bool.not_true, Bool.false_eq_true, if_false, List.map_cons,
        List.sum_cons, swr_Ch, Joins]
      refine ⟨⟨Or.inl ⟨a0, a1⟩, ih1⟩, ?_, ?_⟩
      · rw [ih2, a2]
      · rw [ih3, a3]

/-! ## The rows of `SWI w` -/

theorem swr_sep_swE (n : ℕ) : ∀ (i : ℕ) (as : List (List SatSym)), (∀ a ∈ as, sep ∉ a) →
    ∀ c ∈ swE n i as, sep ∉ c
  | _, [], _, c, hc => by simp [swE] at hc
  | i, a :: as, h, c, hc => by
    rw [swr_swE_cons, List.mem_append] at hc
    rcases hc with hc | hc
    · have ha : sep ∉ a := h a (by simp)
      simp only [swr_blk, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [zr, ha]
    · exact swr_sep_swE n (i + 1) as (fun a ha => h a (by simp [ha])) c hc

theorem swr_sep_half (as : List (List SatSym)) : sep ∉ half as := fun h =>
  pr_sep_toRow _ (List.mem_of_mem_tail h)

theorem swr_clauses (w : List SatSym) :
    clauses (SWI w) = half (clauses w) :: half (clauses w) :: [] :: zr (clauses w).length ::
      swE (clauses w).length 0 (clauses w) := by
  unfold SWI
  rw [clauses_flatMap]
  · rfl
  · intro c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · exact swr_sep_half _
    · exact swr_sep_half _
    · simp
    · simp [zr]
    · exact swr_sep_swE _ _ _ (sep_not_mem_clauses w) c hc

theorem swr_bv_tail : ∀ r : List SatSym, bv r.tail = bv r / 2
  | [] => rfl
  | s :: r => by
    simp only [List.tail_cons, bv]
    split <;> omega

theorem swr_bv_half (as : List (List SatSym)) : bv (half as) = totSum as / 2 := by
  unfold half
  rw [swr_bv_tail, pr_bv_toRow, pr_bval_acc]
  simp [sv_bval]

/-! ## Selections as finite sums -/

theorem swr_sel_range : ∀ (L : List (List SatSym)) (g : ℕ → Bool),
    selSum L ((List.range L.length).map g) =
      ∑ i ∈ Finset.range L.length, if g i then bv (L.getD i []) else 0
  | [], _ => by simp [selSum]
  | a :: L, g => by
    rw [List.length_cons, List.range_succ_eq_map, Finset.sum_range_succ']
    have ih := swr_sel_range L (fun i => g (i + 1))
    simp only [List.map_cons, List.map_map, selSum, List.headD_cons, List.tail_cons]
    rw [Function.comp_def, ih]
    simp [Nat.add_comm]

theorem swr_cmpl_range : ∀ (L : List (List SatSym)) (g : ℕ → Bool),
    pr_cmpl L ((List.range L.length).map g) = (List.range L.length).map (fun i => !g i)
  | [], _ => rfl
  | a :: L, g => by
    rw [List.length_cons, List.range_succ_eq_map]
    have ih := swr_cmpl_range L (fun i => g (i + 1))
    simp only [List.map_cons, List.map_map, pr_cmpl, List.headD_cons, List.tail_cons]
    rw [Function.comp_def, ih, Function.comp_def]

theorem swr_sum_le (f : ℕ → ℕ) (π : List ℕ) (T : Finset ℕ) (h : ∀ e ∈ T, e ∈ π) :
    ∑ e ∈ T, f e ≤ (π.map f).sum := by
  rw [Finset.sum_list_map_count]
  calc ∑ e ∈ T, f e ≤ ∑ e ∈ π.toFinset, f e :=
        Finset.sum_le_sum_of_subset (fun e he => List.mem_toFinset.2 (h e he))
    _ ≤ _ := Finset.sum_le_sum fun e he => by
        have : 1 ≤ π.count e := List.count_pos_iff.2 (List.mem_toFinset.1 he)
        simp only [smul_eq_mul]; nlinarith

/-! ## The cut argument -/

theorem swr_step (P : ℕ → Prop) : ∀ m : ℕ, P 0 → ¬ P m → ∃ j < m, P j ∧ ¬ P (j + 1)
  | 0, h0, hm => absurd h0 hm
  | m + 1, h0, hm => by
    by_cases hp : P m
    · exact ⟨m, by omega, hp, hm⟩
    · obtain ⟨j, hj, h⟩ := swr_step P m h0 hp
      exact ⟨j, by omega, h⟩

theorem swr_cut_edge (as : List (List SatSym)) (i e a b : ℕ) (hi : i < as.length)
    (he : e < 3 * as.length) (hJ : Joins (swE as.length 0 as) e a b)
    (ha : a ≤ i ∨ (as.length + 1 ≤ a ∧ a < as.length + 1 + i))
    (hb : ¬ (b ≤ i ∨ (as.length + 1 ≤ b ∧ b < as.length + 1 + i))) :
    e = 3 * i ∨ e = 3 * i + 1 := by
  obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < 3 ∧ e = 3 * k + t := ⟨e / 3, e % 3, by omega, by omega⟩
  have hk : k < as.length := by omega
  unfold Joins at hJ
  interval_cases t
  · obtain ⟨h0, h1, -, -⟩ := swr_e0 as k hk
    simp only [Nat.add_zero] at hJ ⊢
    rw [h0, h1] at hJ; omega
  · obtain ⟨h0, h1, -, -⟩ := swr_e1 as k hk
    rw [h0, h1] at hJ; omega
  · obtain ⟨h0, h1, -, -⟩ := swr_e2 as k hk
    rw [h0, h1] at hJ; omega

/-! ## Correctness -/

theorem swr_forward (w : List SatSym) (h : PartLang w) : SWLang (SWI w) := by
  obtain ⟨y, hy⟩ := h
  unfold SWLang
  rw [swr_clauses]
  dsimp only
  set as := clauses w
  obtain ⟨h1, h2, h3⟩ := swr_ch_rest as 0 y as (List.drop_zero)
  obtain ⟨hl, hj⟩ := swr_Ch_getD _ _ _ _ h1
  have hc := pr_sel_add_cmpl as y
  refine ⟨0 :: swr_rest as.length 0 y as, swr_pi 0 y as, hl, ?_, rfl, ?_, ?_, hj, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨fun h0 => ?_, swr_nodup_rest _ _ _ _ (by omega)⟩
    have := swr_mem_rest _ _ _ _ _ h0; omega
  · rw [swr_last_rest]; simp [zr]
  · intro e he; rw [swr_nE]; have := swr_mem_pi _ _ _ _ he; omega
  · rw [h2, swr_bv_half]; omega
  · rw [h3, swr_bv_half]; omega

theorem swr_backward (w : List SatSym) (h : SWLang (SWI w)) : PartLang w := by
  unfold PartLang
  unfold SWLang at h
  rw [swr_clauses] at h
  dsimp only at h
  set as := clauses w
  set n := as.length with hn
  obtain ⟨σ, π, hlen, -, hhd, hlast, hπ, hJ, hL, hW⟩ := h
  rw [swr_nE] at hπ
  rw [swr_bv_half] at hL hW
  -- the cut lemma
  have h0 : σ.getD 0 0 = 0 := by
    cases σ with
    | nil => simp at hhd
    | cons v σ => simp at hhd; simp [hhd]
  have hN : σ.getD π.length 0 = n := by
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]; simp [zr]
  have cut : ∀ i < n, 3 * i ∈ π ∨ 3 * i + 1 ∈ π := by
    intro i hi
    obtain ⟨j, hj, hPj, hPj1⟩ := swr_step
      (fun m => σ.getD m 0 ≤ i ∨ (n + 1 ≤ σ.getD m 0 ∧ σ.getD m 0 < n + 1 + i)) π.length
      (by simp only [h0]; omega) (by simp only [hN]; omega)
    have hmem : π.getD j 0 ∈ π := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    rcases swr_cut_edge as i _ _ _ hi (hπ _ hmem) (hJ j hj) hPj hPj1 with he | he <;>
      rw [he] at hmem
    · exact Or.inl hmem
    · exact Or.inr hmem
  -- the selection
  let g : ℕ → Bool := fun i => decide (3 * i ∈ π)
  refine ⟨(List.range n).map g, ?_⟩
  have hc := pr_sel_add_cmpl as ((List.range n).map g)
  rw [hn, swr_cmpl_range, swr_sel_range] at hc
  rw [hn, swr_sel_range]
  rw [swr_sel_range] at hc
  have hA : (∑ i ∈ Finset.range as.length, if g i then bv (as.getD i []) else 0) ≤
      (π.map (eL (swE n 0 as))).sum := by
    rw [← Finset.sum_filter]
    calc _ = ∑ i ∈ (Finset.range as.length).filter (fun i => g i = true),
            eL (swE n 0 as) (3 * i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact (swr_e0 as i hi.1).2.2.1.symm
      _ = ∑ e ∈ ((Finset.range as.length).filter (fun i => g i = true)).image (3 * ·),
            eL (swE n 0 as) e := by
          rw [Finset.sum_image]; intro x _ y _ hxy; simp only at hxy; omega
      _ ≤ _ := swr_sum_le _ _ _ fun e he => by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at he
          obtain ⟨i, ⟨_, hg⟩, rfl⟩ := he
          simpa [g] using hg
  have hB : (∑ i ∈ Finset.range as.length, if !g i then bv (as.getD i []) else 0) ≤
      (π.map (eW (swE n 0 as))).sum := by
    rw [← Finset.sum_filter]
    calc _ = ∑ i ∈ (Finset.range as.length).filter (fun i => (!g i) = true),
            eW (swE n 0 as) (3 * i + 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact (swr_e1 as i hi.1).2.2.2.symm
      _ = ∑ e ∈ ((Finset.range as.length).filter (fun i => (!g i) = true)).image (3 * · + 1),
            eW (swE n 0 as) e := by
          rw [Finset.sum_image]; intro x _ y _ hxy; simp only at hxy; omega
      _ ≤ _ := swr_sum_le _ _ _ fun e he => by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at he
          obtain ⟨i, ⟨hi, hg⟩, rfl⟩ := he
          have hg' : 3 * i ∉ π := by simpa [g] using hg
          exact (cut i hi).resolve_left hg'
  omega

/-- **Correctness of the reduction** PARTITION → SHORTEST WEIGHT-CONSTRAINED PATH. -/
theorem part_iff_sw (w : List SatSym) : PartLang w ↔ SWLang (SWI w) :=
  ⟨swr_forward w, swr_backward w⟩

end Pnp.Karp.ShortWt
