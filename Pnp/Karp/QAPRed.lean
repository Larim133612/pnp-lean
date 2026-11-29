import Pnp.Karp.QAP
import Pnp.Karp.TspRed

/-!
# QUADRATIC ASSIGNMENT: correctness of the reduction from HAMILTONIAN CYCLE

`uham_iff_qap`: `w ∈ UHamLang ↔ QAPI w ∈ QAPLang`.  The cost entry `(i, j)` is `1` iff
`j = (i + 1) % n` (`qr_uent_c`) and the distance entry `(u, v)` is `0` on an edge and `1`
otherwise (`qr_uent_d`), so an assignment has cost `≤ 0` iff every step `f i → f (i + 1)` is an
edge (`qr_key`).  A one-to-one `f : [0, n) → [0, N)` forces `n ≤ N`, so `N ≥ 3` and `n = N`,
and `f` is then the Hamiltonian cycle `[f 0, …, f (N - 1)]`.
-/

namespace Pnp.Karp.QAP

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham Pnp.Karp.Tsp

theorem qr_sep_cRow (n i : ℕ) : sep ∉ cRow n i := by
  simp only [cRow, List.mem_flatMap, List.mem_range, not_exists, not_and]
  intro j _; split_ifs <;> simp

theorem qr_clauses (w : List SatSym) :
    clauses (QAPI w) = [] :: List.replicate (max (clauses w).length 3) zero ::
      ((List.range (max (clauses w).length 3)).map (cRow (max (clauses w).length 3)) ++
        (List.range (clauses w).length).map (tRow w)) := by
  refine clauses_flatMap _ fun c hc => ?_
  rcases List.mem_cons.1 hc with rfl | hc
  · simp
  rcases List.mem_cons.1 hc with rfl | hc
  · simp [List.mem_replicate]
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; exact qr_sep_cRow _ i
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc; exact tr_sep_tRow w u

theorem qr_uent_c {n i j : ℕ} (hi : i < n) (hj : j < n) :
    uent ((List.range n).map (cRow n)) i j = if j = (i + 1) % n then 1 else 0 := by
  unfold uent
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have e : cRow n i = ((List.range n).map fun j =>
      if j = (i + 1) % n then [pos] else []).flatMap (· ++ [neg]) := by
    rw [cRow, List.flatMap_map]
  rw [e, tr_wchunk_flat _ (by
      intro c hc; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc; split_ifs <;> simp),
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  split_ifs <;> simp

theorem qr_uent_d (w : List SatSym) {u v : ℕ} (hu : u < (clauses w).length)
    (hv : v < (clauses w).length) :
    uent ((List.range (clauses w).length).map (tRow w)) u v =
      if ent w u v = pos ∨ ent w v u = pos then 0 else 1 := by
  unfold uent
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range]
  have e : tRow w u = ((List.range (clauses w).length).map (tEnt w u)).flatMap (· ++ [neg]) := by
    rw [tRow, List.flatMap_map]
  rw [e, tr_wchunk_flat _ (by
      intro c hc; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc; exact tr_neg_tEnt w u v),
    List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
  unfold tEnt
  split_ifs <;> simp

theorem qr_succ_ne {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : i ≠ (i + 1) % n := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show i + 1 = n by omega, Nat.mod_self]; omega

theorem qr_sum_eq_zero (g : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map g).sum = 0 ↔ ∀ j < k, g j = 0 := by
  rw [← Nat.le_zero]; exact tr_sum_zero g k

theorem qr_key (w : List SatSym) {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < (clauses w).length) :
    qcost n ((List.range n).map (cRow n)) ((List.range (clauses w).length).map (tRow w)) f ≤ 0 ↔
      ∀ i < n, adjU w (f i) (f ((i + 1) % n)) := by
  unfold qcost
  rw [tr_sum_zero]
  simp only [qr_sum_eq_zero]
  constructor
  · intro h i hi
    have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
    have := h i hi _ hj
    rw [if_neg (qr_succ_ne hn hi), qr_uent_c hi hj, if_pos rfl, one_mul,
      qr_uent_d w (hf i hi) (hf _ hj)] at this
    by_contra hn'
    unfold adjU at hn'
    rw [if_neg hn'] at this
    exact absurd this one_ne_zero
  · intro h i hi j hj
    split_ifs with hij
    · rfl
    · rw [qr_uent_c hi hj]
      split_ifs with hj'
      · subst hj'
        have ha := h i hi
        unfold adjU at ha
        rw [qr_uent_d w (hf i hi) (hf _ hj), if_pos ha, mul_zero]
      · rw [zero_mul]

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → QUADRATIC ASSIGNMENT. -/
theorem uham_iff_qap (w : List SatSym) : UHamLang w ↔ QAPLang (QAPI w) := by
  unfold QAPLang
  rw [qr_clauses]
  simp only [List.length_replicate]
  have hCl : ((List.range (max (clauses w).length 3)).map
      (cRow (max (clauses w).length 3))).length = max (clauses w).length 3 := by simp
  rw [List.take_left' hCl, List.drop_left' hCl, List.length_map, List.length_range]
  have hn3 : 3 ≤ max (clauses w).length 3 := le_max_right _ _
  generalize hN : (clauses w).length = N at hn3 ⊢
  have key := qr_key w (n := max N 3) (by omega)
  rw [hN] at key
  unfold UHamLang IsHamCycle
  rw [hN]
  constructor
  · rintro ⟨h3, σ, hp, hc⟩
    have hn : max N 3 = N := max_eq_left h3
    have hlen : σ.length = N := by simpa using hp.length_eq
    have hnd : σ.Nodup := hp.nodup_iff.2 List.nodup_range
    have hlt : ∀ i < max N 3, σ.getD i 0 < N := fun i hi => by
      rw [← hN]; exact tr_getD_lt (hN ▸ hp) i (by omega)
    refine ⟨fun i => σ.getD i 0, hlt, fun i hi j hj he => ?_, (key _ (hN ▸ hlt)).2 ?_⟩
    · simp only at he
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact (hnd.getElem_inj_iff).1 he
    · intro i hi
      have := hc i (by omega)
      rwa [hlen, ← hn] at this
  · rintro ⟨f, hf, hinj, hc⟩
    have hc' := (key f (hN ▸ hf)).1 hc
    have hnd : ((List.range (max N 3)).map f).Nodup :=
      List.Nodup.map_on (fun x hx y hy he =>
        hinj x (List.mem_range.1 hx) y (List.mem_range.1 hy) he) List.nodup_range
    have hsub : (List.range (max N 3)).map f ⊆ List.range N := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hf i (List.mem_range.1 hi))
    have hsp := List.subperm_of_subset hnd hsub
    have hle : max N 3 ≤ N := by simpa using hsp.length_le
    have hn : max N 3 = N := by omega
    refine ⟨by omega, (List.range (max N 3)).map f,
      hsp.perm_of_length_le (by simp only [List.length_map, List.length_range]; omega), fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi ⊢
    have hj : (i + 1) % max N 3 < max N 3 := Nat.mod_lt _ (by omega)
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
    exact hc' i hi

end Pnp.Karp.QAP
