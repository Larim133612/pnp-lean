import Pnp.Karp.POKnap
import Pnp.Karp.CommonSubRed

/-!
# PARTIALLY ORDERED KNAPSACK: the rows of `POKI x` and the items of `pkItems rows`
-/

namespace Pnp.Karp.POKnap

open Pnp.CookLevin SatSym

theorem pkr_flatMap_length {α : Type*} (f : ℕ → List α) (hf : ∀ i, (f i).length = 3) (m : ℕ) :
    ((List.range m).flatMap f).length = 3 * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

theorem pkr_flatMap_getD {α : Type*} (f : ℕ → List α) (hf : ∀ i, (f i).length = 3) (d : α) :
    ∀ (m u t : ℕ), u < m → t < 3 → ((List.range m).flatMap f).getD (3 * u + t) d = (f u).getD t d
  | 0, _, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | m + 1, u, t, hu, ht => by
    have hlen := pkr_flatMap_length f hf m
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact pkr_flatMap_getD f hf d m u t hu ht
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]

theorem pkr_items_length (rows : List (List SatSym)) :
    (pkItems rows).length / 3 = rows.length + rows.length * rows.length := by
  unfold pkItems
  rw [List.length_append, pkr_flatMap_length _ (fun _ => rfl),
    pkr_flatMap_length _ (fun _ => by simp [pairItem])]
  omega

theorem pkr_itm_vert (rows : List (List SatSym)) (u t : ℕ) (hu : u < rows.length) (ht : t < 3) :
    itm (pkItems rows) u t = [[zero], [zero], []].getD t [] := by
  unfold itm pkItems
  rw [List.getD_append _ _ _ _ (by rw [pkr_flatMap_length _ (fun _ => rfl)]; omega)]
  exact pkr_flatMap_getD (fun _ => [[zero], [zero], []]) (fun _ => rfl) [] _ u t hu ht

theorem pkr_itm_pair (rows : List (List SatSym)) (p t : ℕ)
    (hp : p < rows.length * rows.length) (ht : t < 3) :
    itm (pkItems rows) (rows.length + p) t = (pairItem rows p).getD t [] := by
  unfold itm pkItems
  rw [List.getD_append_right _ _ _ _ (by rw [pkr_flatMap_length _ (fun _ => rfl)]; omega),
    pkr_flatMap_length _ (fun _ => rfl), show 3 * (rows.length + p) + t - 3 * rows.length =
      3 * p + t by omega]
  exact pkr_flatMap_getD (pairItem rows) (fun _ => by simp [pairItem]) [] _ p t hp ht

theorem pkr_size_vert (rows : List (List SatSym)) (u : ℕ) (hu : u < rows.length) :
    (itm (pkItems rows) u 0).length = 1 := by
  rw [pkr_itm_vert rows u 0 hu (by omega)]; rfl

theorem pkr_value_vert (rows : List (List SatSym)) (u : ℕ) (hu : u < rows.length) :
    (itm (pkItems rows) u 1).length = 1 := by
  rw [pkr_itm_vert rows u 1 hu (by omega)]; rfl

theorem pkr_pred_vert (rows : List (List SatSym)) (u u' : ℕ) (hu : u < rows.length) :
    (itm (pkItems rows) u 2).getD u' zero = zero := by
  rw [pkr_itm_vert rows u 2 hu (by omega)]; simp

theorem pkr_size_pair (rows : List (List SatSym)) (p : ℕ) (hp : p < rows.length * rows.length) :
    (itm (pkItems rows) (rows.length + p) 0).length = 0 := by
  rw [pkr_itm_pair rows p 0 hp (by omega)]; rfl

theorem pkr_value_pair (rows : List (List SatSym)) (p : ℕ) (hp : p < rows.length * rows.length) :
    (itm (pkItems rows) (rows.length + p) 1).length = if isE rows p then 1 else 0 := by
  rw [pkr_itm_pair rows p 1 hp (by omega)]
  simp only [pairItem, List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> rfl

theorem pkr_pred_pair (rows : List (List SatSym)) (p u' : ℕ) (hp : p < rows.length * rows.length) :
    (itm (pkItems rows) (rows.length + p) 2).getD u' zero = pos ↔
      u' < rows.length ∧ (u' = p / rows.length ∨ u' = p % rows.length) := by
  rw [pkr_itm_pair rows p 2 hp (by omega)]
  simp only [pairItem, List.getD_cons_succ, List.getD_cons_zero, tRow]
  by_cases h : u' < rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with h' <;> simp [h, h']
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp [h]

theorem pkr_noSep (rows : List (List SatSym)) : ∀ c ∈ pkItems rows, sep ∉ c := by
  intro c hc
  simp only [pkItems, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨_, _, hc⟩ | ⟨p, _, hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp
  · simp only [pairItem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp
    · split_ifs <;> simp
    · simp only [tRow, List.mem_map, not_exists, not_and]
      intro k _ h; split_ifs at h

theorem pkr_clauses (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) :
    clauses (POKI x) = List.replicate kr.length zero ::
      List.replicate (kr.length * (kr.length + 1) / 2) zero :: pkItems rows := by
  unfold POKI; rw [hx]; dsimp only
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · exact pkr_noSep rows c hc

end Pnp.Karp.POKnap
