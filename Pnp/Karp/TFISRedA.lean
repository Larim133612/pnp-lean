import Pnp.Karp.TFIS
import Pnp.Karp.CliqueRed

/-!
# Triangle-free INDEPENDENT SET: the rows of `TFI x` and their adjacency
-/

namespace Pnp.Karp.TFIS

open Pnp.CookLevin SatSym Pnp.Karp.IndSet Pnp.Karp.POKnap

/-- The adjacency rows of `TFI x` for the IS rows `rows`. -/
def tfr_R (rows : List (List SatSym)) : List (List SatSym) :=
  List.replicate rows.length [] ++
    (List.range (rows.length * rows.length)).flatMap (tfRows rows)

theorem tfr_flat_length {α : Type*} (f : ℕ → List α) (hf : ∀ i, (f i).length = 2) (m : ℕ) :
    ((List.range m).flatMap f).length = 2 * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

theorem tfr_flat_getD {α : Type*} (f : ℕ → List α) (hf : ∀ i, (f i).length = 2) (d : α) :
    ∀ (m u t : ℕ), u < m → t < 2 → ((List.range m).flatMap f).getD (2 * u + t) d = (f u).getD t d
  | 0, _, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | m + 1, u, t, hu, ht => by
    have hlen := tfr_flat_length f hf m
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact tfr_flat_getD f hf d m u t hu ht
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]

theorem tfr_tfRows_length (rows : List (List SatSym)) (p : ℕ) : (tfRows rows p).length = 2 := by
  simp [tfRows]

theorem tfr_R_length (rows : List (List SatSym)) :
    (tfr_R rows).length = rows.length + 2 * (rows.length * rows.length) := by
  simp [tfr_R, tfr_flat_length _ (tfr_tfRows_length rows)]

theorem tfr_R_getD_gad (rows : List (List SatSym)) (p t : ℕ)
    (hp : p < rows.length * rows.length) (ht : t < 2) :
    (tfr_R rows).getD (rows.length + (2 * p + t)) [] = (tfRows rows p).getD t [] := by
  unfold tfr_R
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  exact tfr_flat_getD _ (tfr_tfRows_length rows) [] _ p t hp ht

theorem tfr_ent_orig (rows : List (List SatSym)) (u v : ℕ) (hu : u < rows.length) :
    ent (tfr_R rows) u v = zero := by
  unfold ent tfr_R
  rw [List.getD_append _ _ _ _ (by simpa using hu)]
  simp [List.getD_eq_getElem?_getD, hu]

theorem tfr_ent_big (rows : List (List SatSym)) (u v : ℕ)
    (hu : rows.length + 2 * (rows.length * rows.length) ≤ u) :
    ent (tfr_R rows) u v = zero := by
  unfold ent
  rw [List.getD_eq_default (tfr_R rows) [] (by rw [tfr_R_length]; exact hu)]
  simp

theorem tfr_tE_lt (rows : List (List SatSym)) (p : ℕ) (hp : p < rows.length * rows.length) :
    p / rows.length < rows.length ∧ p % rows.length < rows.length := by
  have hn : 0 < rows.length := by
    rcases Nat.eq_zero_or_pos rows.length with h | h
    · rw [h] at hp; simp at hp
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul hp, Nat.mod_lt _ hn⟩

theorem tfr_ent_a (rows : List (List SatSym)) (p v : ℕ) (hp : p < rows.length * rows.length) :
    ent (tfr_R rows) (rows.length + 2 * p) v = pos ↔
      v = rows.length + 2 * p + 1 ∨ (tE rows p ∧ v = p / rows.length) := by
  unfold ent
  have := tfr_R_getD_gad rows p 0 hp (by omega)
  rw [Nat.add_zero] at this
  rw [this]
  simp only [tfRows, List.getD_cons_zero]
  have hlt := tfr_tE_lt rows p hp
  by_cases hv : v < rows.length + 2 * p + 2
  · rw [List.getD_eq_getElem _ _ (by simpa using hv)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with h <;> simp_all
  · rw [List.getD_eq_default _ _ (by simpa using hv)]
    have : ¬ v = p / rows.length := by
      have := Nat.div_le_self p rows.length; omega
    simp only [reduceCtorEq, false_iff, not_or, not_and]
    exact ⟨by omega, fun _ => this⟩

theorem tfr_ent_b (rows : List (List SatSym)) (p v : ℕ) (hp : p < rows.length * rows.length) :
    ent (tfr_R rows) (rows.length + 2 * p + 1) v = pos ↔ tE rows p ∧ v = p % rows.length := by
  unfold ent
  have := tfr_R_getD_gad rows p 1 hp (by omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  simp only [tfRows, List.getD_cons_succ, List.getD_cons_zero]
  have hlt := tfr_tE_lt rows p hp
  by_cases hv : v < rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hv)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with h <;> simp_all
  · rw [List.getD_eq_default _ _ (by simpa using hv)]
    simp only [reduceCtorEq, false_iff, not_and]
    intro _; omega

/-- The `pos` entries of `tfr_R rows`. -/
theorem tfr_ent_pos (rows : List (List SatSym)) (u v : ℕ) :
    ent (tfr_R rows) u v = pos ↔ ∃ p < rows.length * rows.length,
      (u = rows.length + 2 * p ∧
        (v = rows.length + 2 * p + 1 ∨ (tE rows p ∧ v = p / rows.length))) ∨
      (u = rows.length + 2 * p + 1 ∧ tE rows p ∧ v = p % rows.length) := by
  constructor
  · intro h
    by_cases h1 : u < rows.length
    · rw [tfr_ent_orig rows u v h1] at h; cases h
    by_cases h2 : rows.length + 2 * (rows.length * rows.length) ≤ u
    · rw [tfr_ent_big rows u v h2] at h; cases h
    refine ⟨(u - rows.length) / 2, by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (u - rows.length) with h3 | h3
    · have hu : u = rows.length + 2 * ((u - rows.length) / 2) := by omega
      rw [hu, tfr_ent_a rows _ v (by omega)] at h
      exact Or.inl ⟨hu, h⟩
    · have hu : u = rows.length + 2 * ((u - rows.length) / 2) + 1 := by omega
      rw [hu, tfr_ent_b rows _ v (by omega)] at h
      exact Or.inr ⟨hu, h⟩
  · rintro ⟨p, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact (tfr_ent_a rows p v hp).2 h
    · exact (tfr_ent_b rows p v hp).2 h

theorem tfr_noSep (rows : List (List SatSym)) : ∀ c ∈ tfr_R rows, sep ∉ c := by
  intro c hc
  simp only [tfr_R, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨_, rfl⟩ | ⟨p, _, hc⟩
  · simp
  · simp only [tfRows, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [List.mem_map, not_exists, not_and]
      intro k _ h; split_ifs at h
    · simp only [List.mem_map, not_exists, not_and]
      intro k _ h; split_ifs at h

theorem tfr_clauses (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) :
    clauses (TFI x) = List.replicate (kr.length + rows.length * rows.length) zero ::
      tfr_R rows := by
  unfold TFI; rw [hx]; dsimp only
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  · simp [List.mem_replicate]
  · exact tfr_noSep rows c hc

end Pnp.Karp.TFIS
