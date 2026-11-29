import Pnp.Karp.Between
import Pnp.Karp.NAERed

/-!
# BETWEENNESS reduction: the instance and the literal lists

* `btr_lang`: `BTLang (btT x)` iff some `f` injective on `[0, nB x)` puts every triple of
  `trips x` in betweenness order (the element bounds always hold, `btr_bounds`).
* `btr_nae`: NAE satisfaction of a clause in terms of its literal elements `lits c` and their
  truth values `btr_tv`.
-/

namespace Pnp.Karp.Between

open Pnp.CookLevin SatSym Pnp.Karp.Ham

theorem btr_clause_lt (w : List SatSym) {c : List SatSym} (hc : c ∈ clauses w) :
    c.length < NV w := by
  have h : List.Sublist (c ++ [sep]) (Pnp.Karp.Clique.trunc w) := by
    unfold Pnp.Karp.Clique.trunc
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
  have := h.length_le
  simp at this
  unfold NV; omega

/-! ## Triples of the rows -/

theorem btr_len (ts : List (ℕ × ℕ × ℕ)) : (ts.flatMap tRows).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.flatMap_cons, tRows, ih]; ring

theorem btr_trip : ∀ (ts : List (ℕ × ℕ × ℕ)) (i : ℕ) (h : i < ts.length),
    trip (ts.flatMap tRows) i = ts[i]
  | [], _, h => by simp at h
  | t :: ts, 0, _ => by simp [trip, List.flatMap_cons, tRows]
  | t :: ts, i + 1, h => by
    have ih := btr_trip ts i (by simpa using h)
    simp only [trip, List.flatMap_cons, tRows] at ih ⊢
    rw [List.getElem_cons_succ, ← ih]
    simp only [List.getD_eq_getElem?_getD]
    congr 3

theorem btr_clauses (x : List SatSym) :
    clauses (btT x) = List.replicate (nB x) zero :: (trips x).flatMap tRows := by
  apply Pnp.Karp.ThreeSAT.clauses_flatMap
  intro c hc h
  simp only [List.mem_cons, List.mem_flatMap, tRows] at hc
  rcases hc with rfl | ⟨t, -, hc⟩
  · simp [List.mem_replicate] at h
  · simp only [List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [List.mem_replicate] at h

theorem btr_bounds (x : List SatSym) :
    ∀ t ∈ trips x, t.1 < nB x ∧ t.2.1 < nB x ∧ t.2.2 < nB x := by
  intro t ht
  have hL : 1 ≤ NV x := by unfold NV; omega
  simp only [trips, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at ht
  rcases ht with ⟨j, hj, rfl⟩ | ⟨k, hk, ht⟩
  · simp only [nB]; omega
  · have hkM : k < mC x := hk
    have hc : (clauses x).getD k [] ∈ clauses x := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    have hcl := btr_clause_lt x hc
    have hlit : ∀ e ∈ lits ((clauses x).getD k []), 1 ≤ e ∧ e ≤ 2 * NV x := by
      intro e he
      simp only [lits, List.mem_map, List.mem_filter, List.mem_range] at he
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := he
      unfold litE; split <;> omega
    unfold clT at ht
    split at ht <;> simp at ht
    · rename_i a b e hl
      have ha := hlit a (by rw [hl]; simp); have hb := hlit b (by rw [hl]; simp)
      have he := hlit e (by rw [hl]; simp)
      rcases ht with rfl | rfl <;> simp only [nB] <;> omega
    · rename_i a b hl
      have ha := hlit a (by rw [hl]; simp); have hb := hlit b (by rw [hl]; simp)
      subst ht; simp only [nB]; omega
    · rcases ht with rfl | rfl <;> simp only [nB] <;> omega

theorem btr_lang (x : List SatSym) : BTLang (btT x) ↔
    ∃ f : ℕ → ℕ, Set.InjOn f (Set.Iio (nB x)) ∧ ∀ t ∈ trips x, Btw f t.1 t.2.1 t.2.2 := by
  unfold BTLang
  rw [btr_clauses]
  simp only [List.length_replicate, btr_len]
  have h3 : ∀ n, 3 * n % 3 = 0 := fun n => by omega
  have h3' : ∀ n, 3 * n / 3 = n := fun n => by omega
  simp only [h3, h3', true_and]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  constructor
  · intro h t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have := (h i hi).2.2.2
    rwa [btr_trip _ _ hi] at this
  · intro h i hi
    rw [btr_trip _ _ hi]
    exact ⟨(btr_bounds x _ (List.getElem_mem hi)).1, (btr_bounds x _ (List.getElem_mem hi)).2.1,
      (btr_bounds x _ (List.getElem_mem hi)).2.2, h _ (List.getElem_mem hi)⟩

/-! ## Literal elements -/

/-- The truth value of the literal element `e` (`x_j ↦ 1 + 2j`, `¬x_j ↦ 2 + 2j`). -/
def btr_tv (a : ℕ → Bool) (e : ℕ) : Bool := if e % 2 = 1 then a ((e - 1) / 2) else !a ((e - 1) / 2)

theorem btr_tv_odd (a : ℕ → Bool) (j : ℕ) : btr_tv a (1 + 2 * j) = a j := by
  unfold btr_tv
  rw [if_pos (by omega)]; congr 1; omega

theorem btr_tv_even (a : ℕ → Bool) (j : ℕ) : btr_tv a (2 + 2 * j) = !a j := by
  unfold btr_tv
  rw [if_neg (by omega)]; congr 2; omega

theorem btr_mem_lits {c : List SatSym} {e : ℕ} :
    e ∈ lits c ↔ ∃ j < c.length, c.getD j zero ≠ zero ∧ litE c j = e := by
  simp only [lits, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc]

theorem btr_lits_bound {c : List SatSym} {e : ℕ} (he : e ∈ lits c) :
    1 ≤ e ∧ e ≤ 2 * c.length := by
  obtain ⟨j, hj, -, rfl⟩ := btr_mem_lits.1 he
  unfold litE; split <;> omega

theorem btr_lits_pw (c : List SatSym) :
    (lits c).Pairwise (fun e e' => (e - 1) / 2 < (e' - 1) / 2) := by
  unfold lits
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range.filter _).imp ?_
  intro i j h
  unfold litE; split <;> split <;> omega

theorem btr_lits_len (c : List SatSym) : (lits c).length = (c.filter (· ≠ zero)).length := by
  have hc : c = (List.range c.length).map (fun j => c.getD j zero) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [List.getElem?_eq_getElem h1]
  unfold lits
  rw [List.length_map]
  conv_rhs => rw [hc]
  rw [List.filter_map, List.length_map]
  rfl

theorem btr_tv_litE (a : ℕ → Bool) (c : List SatSym) (j : ℕ) (hz : c.getD j zero ≠ zero)
    (hs : c.getD j zero ≠ sep) :
    (btr_tv a (litE c j) = true ↔ litTrue a j (c.getD j zero)) ∧
      (btr_tv a (litE c j) = false ↔ litTrue (fun i => !a i) j (c.getD j zero)) := by
  unfold litE
  generalize c.getD j zero = s at *
  cases s
  · simp [btr_tv_odd, litTrue]
  · simp [btr_tv_even, litTrue]
  · exact absurd rfl hz
  · exact absurd rfl hs

theorem btr_nae (a : ℕ → Bool) {c : List SatSym} (hc : sep ∉ c) :
    NAE.NAESat a c ↔ (∃ e ∈ lits c, btr_tv a e = true) ∧ (∃ e ∈ lits c, btr_tv a e = false) := by
  have hs : ∀ j < c.length, c.getD j zero ≠ sep := fun j hj h =>
    hc (by rw [List.getD_eq_getElem _ _ hj] at h; exact h ▸ List.getElem_mem hj)
  have hz : ∀ (b : ℕ → Bool) j, litTrue b j (c.getD j zero) → c.getD j zero ≠ zero :=
    fun b j h e => by rw [e] at h; exact h
  unfold NAE.NAESat ClauseSat
  simp only [btr_mem_lits]
  constructor
  · rintro ⟨⟨j, hj, h⟩, ⟨j', hj', h'⟩⟩
    exact ⟨⟨_, ⟨j, hj, hz _ _ h, rfl⟩, ((btr_tv_litE a c j (hz _ _ h) (hs j hj)).1).2 h⟩,
      ⟨_, ⟨j', hj', hz _ _ h', rfl⟩, ((btr_tv_litE a c j' (hz _ _ h') (hs j' hj')).2).2 h'⟩⟩
  · rintro ⟨⟨_, ⟨j, hj, h0, rfl⟩, h⟩, ⟨_, ⟨j', hj', h0', rfl⟩, h'⟩⟩
    exact ⟨⟨j, hj, ((btr_tv_litE a c j h0 (hs j hj)).1).1 h⟩,
      ⟨j', hj', ((btr_tv_litE a c j' h0' (hs j' hj')).2).1 h'⟩⟩

end Pnp.Karp.Between
