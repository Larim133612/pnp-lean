import Pnp.Karp.OpenShop
import Pnp.Karp.ShortWtRed

/-!
# OPEN-SHOP SCHEDULING: the rows of the reduction instance

The rows of `OSI w` (`osr_clauses`), the deadline `bv (dRow as) = 3 T` (`osr_bv_dRow`), the task
lengths (`osr_tl`), and two counting lemmas: finite sums as `Finset` sums (`osr_tot_range`,
`osr_sel_getD`) and the bound on pairwise disjoint intervals inside `[L, R)` (`osr_disj_sum`).
-/

namespace Pnp.Karp.OpenShop

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.Partition Pnp.Karp.ShortWt

/-! ## The task rows -/

/-- Every row three times. -/
def osr_trip (as : List (List SatSym)) : List (List SatSym) := as.flatMap (fun a => [a, a, a])

theorem osr_trip_cons (a : List SatSym) (as : List (List SatSym)) :
    osr_trip (a :: as) = [a, a, a] ++ osr_trip as := by
  simp [osr_trip]

theorem osr_length_trip : ∀ as : List (List SatSym), (osr_trip as).length = 3 * as.length
  | [] => rfl
  | a :: as => by
    rw [osr_trip_cons, List.length_append, osr_length_trip as]; simp; ring

theorem osr_getD_trip : ∀ (as : List (List SatSym)) (t : ℕ), t < 3 * as.length →
    (osr_trip as).getD t [] = as.getD (t / 3) []
  | [], t, h => by simp at h
  | a :: as, t, h => by
    rw [osr_trip_cons]
    by_cases ht : t < 3
    · rw [List.getD_append _ _ _ _ (by simpa using ht)]
      have e : t / 3 = 0 := by omega
      rw [e]; interval_cases t <;> rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_cons, List.length_nil] at h ⊢
      rw [osr_getD_trip as (t - 3) (by omega)]
      have e : t / 3 = (t - 3) / 3 + 1 := by omega
      rw [e]; simp

theorem osr_sep_trip (as : List (List SatSym)) (h : ∀ a ∈ as, sep ∉ a) :
    ∀ c ∈ osr_trip as, sep ∉ c := by
  intro c hc
  simp only [osr_trip, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨a, ha, rfl | rfl | rfl⟩ := hc <;> exact h _ ha

theorem osr_clauses (w : List SatSym) :
    clauses (OSI w) = [zero, zero, zero] :: dRow (clauses w) ::
      (osr_trip (clauses w) ++ [half (clauses w), half (clauses w), half (clauses w)]) := by
  unfold OSI
  rw [clauses_flatMap]
  · rfl
  · intro c hc
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | hc | rfl | rfl | rfl
    · simp
    · exact pr_sep_toRow _
    · exact osr_sep_trip _ (sep_not_mem_clauses w) c hc
    all_goals exact swr_sep_half _

theorem osr_bv_dRow (as : List (List SatSym)) : bv (dRow as) = 3 * bv (half as) := by
  unfold dRow
  rw [pr_bv_toRow, pr_bval_acc]
  simp [sv_bval, totSum, bv]; ring

theorem osr_length_J (as : List (List SatSym)) (h : List SatSym) :
    (osr_trip as ++ [h, h, h]).length = 3 * as.length + 3 := by
  simp [osr_length_trip]

theorem osr_tl (as : List (List SatSym)) (h : List SatSym) (t : ℕ) (ht : t < 3 * as.length + 3) :
    tl (osr_trip as ++ [h, h, h]) t =
      if t < 3 * as.length then bv (as.getD (t / 3) []) else bv h := by
  unfold tl
  split_ifs with h1
  · rw [List.getD_append _ _ _ _ (by rw [osr_length_trip]; exact h1), osr_getD_trip _ _ h1]
  · rw [List.getD_append_right _ _ _ _ (by rw [osr_length_trip]; omega), osr_length_trip]
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < 3 ∧ t = 3 * as.length + k := ⟨t - 3 * as.length, by omega, by omega⟩
    rw [Nat.add_sub_cancel_left]
    interval_cases k <;> rfl

/-! ## Sums -/

theorem osr_tot_range : ∀ L : List (List SatSym),
    totSum L = ∑ i ∈ Finset.range L.length, bv (L.getD i [])
  | [] => by simp [totSum]
  | a :: L => by
    rw [List.length_cons, Finset.sum_range_succ', totSum, osr_tot_range L]
    simp [Nat.add_comm]

theorem osr_sel_getD : ∀ (L : List (List SatSym)) (y : List Bool),
    selSum L y = ∑ i ∈ Finset.range L.length,
      if y.getD i false then bv (L.getD i []) else 0
  | [], _ => by simp [selSum]
  | a :: L, y => by
    rw [List.length_cons, Finset.sum_range_succ', selSum, osr_sel_getD L y.tail]
    cases y with
    | nil => simp
    | cons b y => simp [Nat.add_comm]

/-! ## Disjoint intervals -/

/-- Pairwise disjoint intervals `[s i, s i + l i)` inside `[L, R)` have total length `≤ R - L`. -/
theorem osr_disj_sum (I : Finset ℕ) (s l : ℕ → ℕ) (L R : ℕ)
    (hin : ∀ i ∈ I, L ≤ s i ∧ s i + l i ≤ R)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → s i + l i ≤ s j ∨ s j + l j ≤ s i) :
    ∑ i ∈ I, l i ≤ R - L := by
  have hcard : (I.biUnion fun i => Finset.Ico (s i) (s i + l i)).card = ∑ i ∈ I, l i := by
    rw [Finset.card_biUnion]
    · simp
    · intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Ico] at hx hx'
      rcases hd i hi j hj hij with h | h <;> omega
  rw [← hcard, ← Nat.card_Ico L R]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_Ico] at hx ⊢
  obtain ⟨i, hi, h1, h2⟩ := hx
  have := hin i hi
  omega

end Pnp.Karp.OpenShop
