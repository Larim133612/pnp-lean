import Pnp.Karp.MTsp
import Pnp.Karp.TspRed

/-!
# TSP with the triangle inequality (unary): correctness of the reduction from HAMILTONIAN CYCLE

`uham_iff_mtsp`: `w ∈ UHamLang ↔ mtspI w ∈ MTSPLang`.  The rows of `mtspI w` are the budget row
`zero^N` and the rows `mRow w u`; the distance `ud` is `1` on an edge and `2` otherwise
(`mtr_ud`), so the triangle inequality holds, and a tour (with `N` steps, each of distance
`≥ 1`) has cost `≤ N` iff all its steps are edges.
-/

namespace Pnp.Karp.MTsp

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham Pnp.Karp.Tsp

theorem mtr_neg_mEnt (w : List SatSym) (u v : ℕ) : neg ∉ mEnt w u v := by
  unfold mEnt; split_ifs <;> simp

theorem mtr_sep_mRow (w : List SatSym) (u : ℕ) : sep ∉ mRow w u := by
  simp only [mRow, List.mem_flatMap, List.mem_range, not_exists, not_and]
  intro v _; unfold mEnt; split_ifs <;> simp

theorem mtr_clauses (w : List SatSym) :
    clauses (mtspI w) = List.replicate (clauses w).length zero ::
      (List.range (clauses w).length).map (mRow w) := by
  refine clauses_flatMap _ fun c hc => ?_
  rcases List.mem_cons.1 hc with rfl | hc
  · simp
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc
    exact mtr_sep_mRow w u

theorem mtr_ud (w : List SatSym) {u v : ℕ} (hu : u < (clauses w).length)
    (hv : v < (clauses w).length) :
    ud ((List.range (clauses w).length).map (mRow w)) u v =
      if ent w u v = pos ∨ ent w v u = pos then 1 else 2 := by
  unfold ud
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range]
  have e : mRow w u = ((List.range (clauses w).length).map (mEnt w u)).flatMap (· ++ [neg]) := by
    rw [mRow, List.flatMap_map]
  rw [e, tr_wchunk_flat _ (by
      intro c hc; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc; exact mtr_neg_mEnt w u v),
    List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
  unfold mEnt
  split_ifs <;> simp

theorem mtr_sum (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ f i) :
    ∀ k, ((List.range k).map f).sum ≤ k ↔ ∀ i < k, f i = 1 := by
  have hge : ∀ k, k ≤ ((List.range k).map f).sum := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append]; simp; have := hf k; omega
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor
    · intro h i hi
      have h1 := hge k; have h2 := hf k
      have hk : ((List.range k).map f).sum ≤ k := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (ih.1 hk) i hi
      · omega
    · intro h
      have := ih.2 (fun i hi => h i (by omega))
      have := h k (by omega)
      omega

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → TSP with the triangle inequality. -/
theorem uham_iff_mtsp (w : List SatSym) : UHamLang w ↔ MTSPLang (mtspI w) := by
  unfold UHamLang MTSPLang IsHamCycle
  rw [mtr_clauses]
  simp only [List.length_map, List.length_range, List.length_replicate]
  set N := (clauses w).length
  have hud : ∀ u < N, ∀ v < N, 1 ≤ ud ((List.range N).map (mRow w)) u v ∧
      ud ((List.range N).map (mRow w)) u v ≤ 2 := by
    intro u hu v hv; rw [mtr_ud w hu hv]; split_ifs <;> omega
  have key : ∀ σ : List ℕ, σ.Perm (List.range N) →
      (mCost ((List.range N).map (mRow w)) σ ≤ N ↔
        ∀ i < σ.length, adjU w (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0)) := by
    intro σ hp
    have hlen : σ.length = N := by simpa using hp.length_eq
    unfold mCost
    rw [hlen]
    have hg : ∀ i, σ.getD i 0 < N ∨ σ.getD i 0 = 0 := by
      intro i
      by_cases hi : i < σ.length
      · exact Or.inl (tr_getD_lt hp i hi)
      · right; rw [List.getD_eq_default _ _ (by omega)]
    by_cases hN : N = 0
    · simp [hN] at hlen ⊢
    have hf : ∀ i, 1 ≤ ud ((List.range N).map (mRow w)) (σ.getD i 0)
        (σ.getD ((i + 1) % N) 0) := by
      intro i
      have a : ∀ j, σ.getD j 0 < N := fun j => by rcases hg j with h | h <;> omega
      exact (hud _ (a _) _ (a _)).1
    rw [mtr_sum _ hf]
    refine forall_congr' fun i => ?_
    refine imp_congr_right fun hi => ?_
    rw [mtr_ud w (tr_getD_lt hp i (by omega)) (tr_getD_lt hp _ (by rw [hlen]; exact Nat.mod_lt _ (by omega)))]
    unfold adjU
    split_ifs with h
    · simpa using h
    · simp only [show (2:ℕ) ≠ 1 by decide, false_iff]; exact h
  constructor
  · rintro ⟨h3, σ, hp, hc⟩
    refine ⟨h3, ?_, σ, by simpa using hp, (key σ hp).2 hc⟩
    intro u hu v hv x hx _ _ _
    have := hud u hu x hx; have := hud u hu v hv; have := hud v hv x hx
    omega
  · rintro ⟨h3, -, σ, hp, hc⟩
    exact ⟨h3, σ, hp, (key σ hp).1 hc⟩

end Pnp.Karp.MTsp
