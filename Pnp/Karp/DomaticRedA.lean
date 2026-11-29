import Pnp.Karp.Domatic

/-!
# DOMATIC NUMBER reduction: entries and adjacency of `dmRows`

Helpers for `Pnp/Karp/DomaticRed.lean`: the bound `dmM` dominates every `pos` entry of the
source matrix, the rows of `dmT x`, the entries of the clique rows and the pair rows, and the
resulting adjacency: the vertices `< M` form a clique and a pair vertex is adjacent exactly to
its targets.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.Domatic

open Pnp.CookLevin SatSym

/-! ## The bound `dmM` -/

theorem dmr_foldr_ge (l : List ℕ) (b : ℕ) : b ≤ l.foldr max b ∧ ∀ x ∈ l, x ≤ l.foldr max b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨le_trans ih.1 (le_max_right _ _), le_max_left _ _, fun x hx => ?_⟩
    exact le_trans (ih.2 x hx) (le_max_right _ _)

theorem dmr_len_le (R : List (List SatSym)) : R.length ≤ dmM R := (dmr_foldr_ge _ _).1

theorem dmr_row_le (R : List (List SatSym)) (r : List SatSym) (hr : r ∈ R) :
    r.length ≤ dmM R :=
  (dmr_foldr_ge _ _).2 _ (List.mem_map.2 ⟨r, hr, rfl⟩)

theorem dmr_ent_lt (R : List (List SatSym)) (i j : ℕ) (h : ent R i j = pos) :
    i < dmM R ∧ j < dmM R := by
  unfold ent at h
  by_cases hi : i < R.length
  · rw [List.getD_eq_getElem _ _ hi] at h
    have hj : j < R[i].length := by
      by_contra hj; rw [List.getD_eq_default _ _ (by omega)] at h; cases h
    have := dmr_row_le R R[i] (List.getElem_mem hi)
    have := dmr_len_le R
    omega
  · rw [List.getD_eq_default R [] (by omega : R.length ≤ i)] at h; simp at h

/-! ## The rows of `dmT x` -/

theorem dmr_clauses (x : List SatSym) :
    clauses (dmT x) = [zero, zero, zero] :: dmRows (clauses x) := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [dmRows, pairRow, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at hc
  rcases hc with rfl | ⟨v, -, rfl⟩ | ⟨i, -, j, -, rfl⟩
  · simp
  · simp [List.mem_replicate]
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro u _ h; split at h <;> cases h

theorem dmr_flat_len {α : Type} (M : ℕ) (f : ℕ → List α) (hf : ∀ i, (f i).length = M) (n : ℕ) :
    ((List.range n).flatMap f).length = n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.succ_mul]

theorem dmr_flat_get {α : Type} (M : ℕ) (f : ℕ → List α) (hf : ∀ i, (f i).length = M)
    (d : α) (n i j : ℕ) (hi : i < n) (hj : j < M) :
    ((List.range n).flatMap f).getD (i * M + j) d = (f i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hin : i < n
    · have hlt : i * M + j < n * M := by
        calc i * M + j < i * M + M := by omega
          _ = (i + 1) * M := by ring
          _ ≤ n * M := Nat.mul_le_mul_right _ hin
      rw [List.getD_append _ _ _ _ (by rw [dmr_flat_len M f hf]; exact hlt), ih hin]
    · have : i = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [dmr_flat_len M f hf]; omega)]
      simp [dmr_flat_len M f hf]

section
variable (R : List (List SatSym))

theorem dmr_pairRow_len (i j : ℕ) : (pairRow R i j).length = dmM R + 3 := by simp [pairRow]

theorem dmr_rows_len :
    (dmRows R).length = (dmM R + 3) + (dmM R + 3) * (dmM R + 3) := by
  simp only [dmRows, List.length_append, List.length_map, List.length_range]
  rw [dmr_flat_len (dmM R + 3) _ (fun i => by simp [dmr_pairRow_len])]

theorem dmr_row_lo (v : ℕ) (hv : v < dmM R + 3) :
    (dmRows R).getD v [] = List.replicate v pos := by
  unfold dmRows
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hv]

theorem dmr_row_hi (i j : ℕ) (hi : i < dmM R + 3) (hj : j < dmM R + 3) :
    (dmRows R).getD (dmM R + 3 + i * (dmM R + 3) + j) [] = pairRow R i j := by
  unfold dmRows
  rw [List.getD_append_right _ _ _ _ (by
    simp only [List.length_map, List.length_range]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))]
  simp only [List.length_map, List.length_range]
  rw [Nat.add_assoc (dmM R + 3), Nat.add_sub_cancel_left]
  rw [dmr_flat_get (dmM R + 3) _ (fun i => by simp [dmr_pairRow_len]) _ _ _ _ hi hj]
  simp [List.getD_eq_getElem?_getD, hj]

theorem dmr_row_out (a : ℕ) (ha : (dmM R + 3) + (dmM R + 3) * (dmM R + 3) ≤ a) :
    (dmRows R).getD a [] = [] := by
  rw [List.getD_eq_default _ _ (by rw [dmr_rows_len]; omega)]

/-! ## Entries -/

theorem dmr_ent_lo (v b : ℕ) (hv : v < dmM R + 3) : ent (dmRows R) v b = pos ↔ b < v := by
  unfold ent; rw [dmr_row_lo R v hv]
  by_cases hb : b < v
  · simp [List.getD_eq_getElem?_getD, hb]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hb]

/-- The targets of the pair vertex of `(i, j)`. -/
def dmr_tgt (i j b : ℕ) : Prop :=
  b < dmM R + 3 ∧ ((dmE R i j ∧ (b = i ∨ b = j)) ∨ (¬ dmE R i j ∧ dmM R ≤ b))

theorem dmr_ent_hi (i j b : ℕ) (hi : i < dmM R + 3) (hj : j < dmM R + 3) :
    ent (dmRows R) (dmM R + 3 + i * (dmM R + 3) + j) b = pos ↔ dmr_tgt R i j b := by
  unfold ent dmr_tgt; rw [dmr_row_hi R i j hi hj]
  by_cases hb : b < dmM R + 3
  · simp only [pairRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
      Option.map_some, Option.getD_some, hb, true_and]
    split <;> simp_all
  · rw [List.getD_eq_default _ _ (by simp [pairRow]; omega)]; simp [hb]

theorem dmr_ent_out (a b : ℕ) (ha : (dmM R + 3) + (dmM R + 3) * (dmM R + 3) ≤ a) :
    ent (dmRows R) a b ≠ pos := by
  unfold ent; rw [dmr_row_out R a ha]; simp

/-! ## Adjacency -/

theorem dmr_dec (a : ℕ) (ha : a < (dmM R + 3) + (dmM R + 3) * (dmM R + 3)) :
    a < dmM R + 3 ∨ ∃ i < dmM R + 3, ∃ j < dmM R + 3, a = dmM R + 3 + i * (dmM R + 3) + j := by
  by_cases h : a < dmM R + 3
  · exact Or.inl h
  · right
    have hM : 0 < dmM R + 3 := by omega
    refine ⟨(a - (dmM R + 3)) / (dmM R + 3), ?_, (a - (dmM R + 3)) % (dmM R + 3),
      Nat.mod_lt _ hM, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hM]; omega
    · have := Nat.div_add_mod (a - (dmM R + 3)) (dmM R + 3)
      rw [Nat.mul_comm] at this
      omega

theorem dmr_adj_clique (u v : ℕ) (hu : u < dmM R + 3) (hv : v < dmM R + 3) (h : u ≠ v) :
    Adj (dmRows R) u v := by
  unfold Adj
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact Or.inr ((dmr_ent_lo R v u hv).2 h)
  · exact Or.inl ((dmr_ent_lo R u v hu).2 h)

theorem dmr_pv_ge (i j : ℕ) : dmM R + 3 ≤ dmM R + 3 + i * (dmM R + 3) + j := by omega

theorem dmr_pv_lt (i j : ℕ) (hi : i < dmM R + 3) (hj : j < dmM R + 3) :
    dmM R + 3 + i * (dmM R + 3) + j < (dmM R + 3) + (dmM R + 3) * (dmM R + 3) := by
  have : i * (dmM R + 3) + j < (dmM R + 3) * (dmM R + 3) := by
    calc i * (dmM R + 3) + j < i * (dmM R + 3) + (dmM R + 3) := by omega
      _ = (i + 1) * (dmM R + 3) := by ring
      _ ≤ (dmM R + 3) * (dmM R + 3) := Nat.mul_le_mul_right _ hi
  omega

/-- Adjacency of a pair vertex: exactly its targets. -/
theorem dmr_adj_pair (i j b : ℕ) (hi : i < dmM R + 3) (hj : j < dmM R + 3) :
    Adj (dmRows R) (dmM R + 3 + i * (dmM R + 3) + j) b ↔ dmr_tgt R i j b := by
  unfold Adj
  rw [dmr_ent_hi R i j b hi hj]
  have hp := dmr_pv_ge R i j
  constructor
  · rintro (h | h)
    · exact h
    · exfalso
      by_cases hb : b < (dmM R + 3) + (dmM R + 3) * (dmM R + 3)
      · rcases dmr_dec R b hb with hb' | ⟨i', hi', j', hj', rfl⟩
        · rw [dmr_ent_lo R _ _ hb'] at h; omega
        · rw [dmr_ent_hi R _ _ _ hi' hj'] at h; exact absurd h.1 (by omega)
      · exact dmr_ent_out R b _ (by omega) h
  · exact Or.inl

theorem dmr_adj_symm (G : List (List SatSym)) {a b : ℕ} (h : Adj G a b) : Adj G b a := Or.symm h

end

end Pnp.Karp.Domatic
