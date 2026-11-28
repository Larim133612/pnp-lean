import Pnp.Karp.SeqRDRed

/-!
# Unary WEIGHTED TARDINESS: the arithmetic core of the reduction

* `wtr_slots`: for non-overlapping intervals, `Σ ℓ (2 s + ℓ) = Σ_{t ∈ slots} (2 t + 1)`;
* `wtr_sq`: `|X|² ≤ Σ_{t ∈ X} (2 t + 1)`, with equality only for `X = [0, |X|)`;
* `wtr_core`: a packing exists iff the task system has a schedule of cost `≤ K`.
-/

namespace Pnp.Karp.WTard

open Finset Pnp.Karp.SeqRD

theorem wtr_ico (s l : ℕ) : ∑ t ∈ Ico s (s + l), (2 * t + 1) = l * (2 * s + l) := by
  induction l with
  | zero => simp
  | succ l ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]; ring

theorem wtr_range (T : ℕ) : ∑ t ∈ range T, (2 * t + 1) = T ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, ih]; ring

theorem wtr_sq (X : Finset ℕ) : X.card ^ 2 ≤ ∑ t ∈ X, (2 * t + 1) ∧
    (∑ t ∈ X, (2 * t + 1) = X.card ^ 2 → X = range X.card) := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert x Y hlt ih =>
    have hx : x ∉ Y := fun h => lt_irrefl _ (hlt x h)
    have hc : Y.card ≤ x := by
      have : Y ⊆ range x := fun y hy => mem_range.2 (hlt y hy)
      simpa using card_le_card this
    rw [card_insert_of_notMem hx, sum_insert hx]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by nlinarith, fun h => ?_⟩
    have hY : ∑ t ∈ Y, (2 * t + 1) = Y.card ^ 2 := by nlinarith
    have hxe : x = Y.card := by nlinarith
    rw [range_add_one, ← h2 hY, hxe]

theorem wtr_slots (S : Finset ℕ) (s L : ℕ → ℕ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s i + L i ≤ s j ∨ s j + L j ≤ s i) :
    (S.biUnion fun i => Ico (s i) (s i + L i)).card = ∑ i ∈ S, L i ∧
    ∑ t ∈ S.biUnion (fun i => Ico (s i) (s i + L i)), (2 * t + 1) =
      ∑ i ∈ S, L i * (2 * s i + L i) := by
  have hpd : (S : Set ℕ).PairwiseDisjoint fun i => Ico (s i) (s i + L i) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ico] at hx hx'
    rcases hd i hi j hj hij with h | h <;> omega
  refine ⟨by rw [card_biUnion hpd]; simp, ?_⟩
  rw [sum_biUnion hpd]
  exact sum_congr rfl fun i _ => wtr_ico _ _

/-- The separator part of the slot sum. -/
def wtr_P (B k : ℕ) : ℕ := ∑ j ∈ range k, (2 * ((j + 1) * (B + 1) - 1) + 1)

theorem wtr_P_eq (B : ℕ) : ∀ k, wtr_P B k + k = (B + 1) * k * (k + 1)
  | 0 => by simp [wtr_P]
  | k + 1 => by
    have ih := wtr_P_eq B k
    unfold wtr_P at ih ⊢
    rw [sum_range_succ]
    have h1 : 1 ≤ (k + 1) * (B + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    obtain ⟨r, hr⟩ : ∃ r, (k + 1) * (B + 1) = r + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
    rw [hr, Nat.add_sub_cancel]
    nlinarith

theorem wtr_id (m B : ℕ) :
    wtr_P B (m - 1) + m * (m - 1) * B + (m * B) ^ 2 = (m * (B + 1) - 1) ^ 2 := by
  rcases m with _ | k
  · simp [wtr_P]
  · have := wtr_P_eq B k
    have hT : (k + 1) * (B + 1) - 1 = (k + 1) * B + k := by
      have : (k + 1) * (B + 1) = (k + 1) * B + k + 1 := by ring
      omega
    rw [Nat.add_sub_cancel, hT]
    nlinarith

theorem wtr_T (m B : ℕ) : m * B + (m - 1) = m * (B + 1) - 1 := by
  rcases m with _ | k
  · simp
  · have : (k + 1) * (B + 1) = (k + 1) * B + k + 1 := by ring
    omega

theorem wtr_core (n m B K : ℕ) (a : ℕ → ℕ) (hm : n = 0 ∨ 1 ≤ m)
    (htot : ∑ i ∈ range n, a i = m * B)
    (hK : K = (m * B) ^ 2 + m * (m - 1) * B + ∑ i ∈ range n, a i ^ 2)
    (L W D : ℕ → ℕ) (hI : ∀ i < n, L i = a i ∧ W i = 2 * a i ∧ D i = 0)
    (hS : ∀ j < m - 1, L (n + j) = 1 ∧ W (n + j) = K + 1 ∧ D (n + j) = (j + 1) * (B + 1)) :
    (∃ f : ℕ → ℕ, (∀ i < n, f i < m) ∧ ∀ g < m, srr_ps f g a n ≤ B) ↔
    ∃ s : ℕ → ℕ, (∀ i < n + (m - 1), ∀ j < n + (m - 1), i ≠ j →
        s i + L i ≤ s j ∨ s j + L j ≤ s i) ∧
      ∑ i ∈ range (n + (m - 1)), W i * (s i + L i - D i) ≤ K := by
  set T := m * (B + 1) - 1 with hTdef
  let R : ℕ → ℕ := fun i => if i < n then 0 else (i - n + 1) * (B + 1) - 1
  let D' : ℕ → ℕ := fun i => if i < n then m * (B + 1) - 1 else (i - n + 1) * (B + 1)
  have hI' : ∀ i < n, L i = a i ∧ R i = 0 ∧ D' i = m * (B + 1) - 1 := fun i hi => by
    simp [R, D', hi, (hI i hi).1]
  have hS' : ∀ j < m - 1, L (n + j) = 1 ∧ R (n + j) = (j + 1) * (B + 1) - 1 ∧
      D' (n + j) = (j + 1) * (B + 1) := fun j hj => by
    simp [R, D', (hS j hj).1]
  have hsepT : ∀ j < m - 1, (j + 1) * (B + 1) ≤ T := fun j hj => by
    have := Nat.mul_le_mul_right (B + 1) (show j + 2 ≤ m by omega)
    have : (j + 2) * (B + 1) = (j + 1) * (B + 1) + B + 1 := by ring
    omega
  have hpos : ∀ j : ℕ, 1 ≤ (j + 1) * (B + 1) := fun j =>
    Nat.one_le_iff_ne_zero.2 (by positivity)
  -- the slot set of a schedule
  have hslot : ∀ s : ℕ → ℕ, (∀ i < n + (m - 1), ∀ j < n + (m - 1), i ≠ j →
        s i + L i ≤ s j ∨ s j + L j ≤ s i) →
      ((range (n + (m - 1))).biUnion fun i => Ico (s i) (s i + L i)).card = T ∧
      ∑ t ∈ (range (n + (m - 1))).biUnion (fun i => Ico (s i) (s i + L i)), (2 * t + 1) =
        ∑ i ∈ range n, a i * (2 * s i + a i) +
          ∑ j ∈ range (m - 1), (2 * s (n + j) + 1) := by
    intro s hd
    obtain ⟨h1, h2⟩ := wtr_slots (range (n + (m - 1))) s L (fun i hi j hj hij =>
      hd i (mem_range.1 hi) j (mem_range.1 hj) hij)
    rw [h1, h2, sum_range_add, sum_range_add]
    have e1 : ∑ i ∈ range n, L i = m * B := by
      rw [← htot]; exact sum_congr rfl fun i hi => (hI i (mem_range.1 hi)).1
    have e2 : ∑ j ∈ range (m - 1), L (n + j) = m - 1 := by
      rw [sum_congr rfl fun j hj => (hS j (mem_range.1 hj)).1]; simp
    have e3 : ∑ i ∈ range n, L i * (2 * s i + L i) = ∑ i ∈ range n, a i * (2 * s i + a i) :=
      sum_congr rfl fun i hi => by rw [(hI i (mem_range.1 hi)).1]
    have e4 : ∑ j ∈ range (m - 1), L (n + j) * (2 * s (n + j) + L (n + j)) =
        ∑ j ∈ range (m - 1), (2 * s (n + j) + 1) :=
      sum_congr rfl fun j hj => by rw [(hS j (mem_range.1 hj)).1, one_mul]
    rw [e1, e2, e3, e4, wtr_T]
    exact ⟨rfl, rfl⟩
  -- the cost of a schedule
  have hcost : ∀ s : ℕ → ℕ, ∑ i ∈ range (n + (m - 1)), W i * (s i + L i - D i) =
      ∑ i ∈ range n, a i * (2 * s i + a i) + ∑ i ∈ range n, a i ^ 2 +
        ∑ j ∈ range (m - 1), (K + 1) * (s (n + j) + 1 - (j + 1) * (B + 1)) := by
    intro s
    rw [sum_range_add, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2, h3⟩ := hI i (mem_range.1 hi)
      rw [h1, h2, h3, Nat.sub_zero]; ring
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨h1, h2, h3⟩ := hS j (mem_range.1 hj)
      rw [h1, h2, h3]
  have hid : wtr_P B (m - 1) + m * (m - 1) * B + (m * B) ^ 2 = T ^ 2 := wtr_id m B
  constructor
  · rintro ⟨f, hf, hb⟩
    obtain ⟨s, hs1, hs2⟩ := srr_fwd n m B a f hf hb L R D' hI' hS'
    refine ⟨s, hs2, ?_⟩
    have hsep : ∀ j < m - 1, s (n + j) = (j + 1) * (B + 1) - 1 := fun j hj => by
      have := hs1 (n + j) (by omega)
      obtain ⟨h1, h2, h3⟩ := hS' j hj
      rw [h1, h2, h3] at this
      omega
    obtain ⟨hc1, hc2⟩ := hslot s hs2
    have hsub : ((range (n + (m - 1))).biUnion fun i => Ico (s i) (s i + L i)) ⊆ range T := by
      intro t ht
      simp only [mem_biUnion, mem_Ico, mem_range] at ht ⊢
      obtain ⟨i, hi, h1, h2⟩ := ht
      have := (hs1 i hi).2
      by_cases hin : i < n
      · rw [(hI' i hin).2.2] at this; omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
        rw [(hS' j (by omega)).2.2] at this
        have := hsepT j (by omega); omega
    have heq := eq_of_subset_of_card_le hsub (by rw [hc1, card_range])
    rw [heq, wtr_range] at hc2
    rw [hcost s]
    have h0 : ∑ j ∈ range (m - 1), (K + 1) * (s (n + j) + 1 - (j + 1) * (B + 1)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [hsep j (mem_range.1 hj)]
      have := hpos j
      simp only [mul_eq_zero]; right; omega
    have hP : ∑ j ∈ range (m - 1), (2 * s (n + j) + 1) = wtr_P B (m - 1) := by
      unfold wtr_P
      exact sum_congr rfl fun j hj => by rw [hsep j (mem_range.1 hj)]
    rw [h0, hK]
    rw [hP] at hc2
    omega
  · rintro ⟨s, hs2, hc⟩
    rw [hcost s] at hc
    have hon : ∀ j < m - 1, s (n + j) + 1 ≤ (j + 1) * (B + 1) := fun j hj => by
      by_contra hcon
      have := Finset.single_le_sum
        (f := fun j => (K + 1) * (s (n + j) + 1 - (j + 1) * (B + 1)))
        (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
      have : K + 1 ≤ (K + 1) * (s (n + j) + 1 - (j + 1) * (B + 1)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    obtain ⟨hc1, hc2⟩ := hslot s hs2
    set U := (range (n + (m - 1))).biUnion fun i => Ico (s i) (s i + L i) with hU
    obtain ⟨hq1, hq2⟩ := wtr_sq U
    have hle : ∀ j ∈ range (m - 1), 2 * s (n + j) + 1 ≤ 2 * ((j + 1) * (B + 1) - 1) + 1 :=
      fun j hj => by have := hon j (mem_range.1 hj); omega
    have hQs := sum_le_sum hle
    change _ ≤ wtr_P B (m - 1) at hQs
    rw [hc1] at hq1 hq2
    rw [hK] at hc
    have hQ : ∑ j ∈ range (m - 1), (2 * s (n + j) + 1) = wtr_P B (m - 1) := by omega
    have hsep : ∀ j < m - 1, s (n + j) = (j + 1) * (B + 1) - 1 := fun j hj => by
      have := (sum_eq_sum_iff_of_le hle).1 hQ j (mem_range.2 hj)
      omega
    have hUe : U = range T := hq2 (by omega)
    have hitem : ∀ i < n, 0 < a i → s i + a i ≤ T := fun i hi ha => by
      have : s i + a i - 1 ∈ U := by
        rw [hU, mem_biUnion]
        refine ⟨i, mem_range.2 (by omega), ?_⟩
        rw [mem_Ico, (hI i hi).1]; omega
      rw [hUe, mem_range] at this
      omega
    let s' : ℕ → ℕ := fun i => if i < n ∧ a i = 0 then 0 else s i
    refine srr_bwd n m B a hm L R D' hI' hS' s' (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · by_cases hin : i < n
      · obtain ⟨h1, h2, h3⟩ := hI' i hin
        rw [h1, h2, h3]
        by_cases ha : a i = 0
        · simp [s', hin, ha]
        · simp only [s', hin, ha, and_false, if_false]
          exact ⟨Nat.zero_le _, hitem i hin (by omega)⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
        have hj : j < m - 1 := by omega
        obtain ⟨h1, h2, h3⟩ := hS' j hj
        rw [h1, h2, h3]
        simp only [s', show ¬ n + j < n by omega, false_and, if_false]
        have := hsep j hj
        have := hpos j
        omega
    · by_cases hi0 : i < n ∧ a i = 0
      · left
        simp only [s', if_pos hi0, (hI i hi0.1).1, hi0.2]
        exact Nat.zero_le _
      by_cases hj0 : j < n ∧ a j = 0
      · right
        simp only [s', if_pos hj0, (hI j hj0.1).1, hj0.2]
        exact Nat.zero_le _
      simp only [s', if_neg hi0, if_neg hj0]
      exact hs2 i hi j hj hij

end Pnp.Karp.WTard
