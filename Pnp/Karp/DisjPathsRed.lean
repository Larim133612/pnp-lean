import Pnp.Karp.DisjPaths
import Pnp.Karp.CliqueRed

/-!
# DISJOINT CONNECTING PATHS: correctness of the reduction from SAT

`sat_iff_dp`: `SATLang w ↔ DPLang (dpI w)`.
-/

namespace Pnp.Karp.DisjPaths

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

/-! ## List lemmas -/

theorem dpr_getD_append {α : Type*} (l₁ l₂ : List α) (j : ℕ) (d : α) :
    (l₁ ++ l₂).getD j d = if j < l₁.length then l₁.getD j d else l₂.getD (j - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

theorem dpr_getD_map {α : Type*} (n j : ℕ) (g : ℕ → α) (hj : j < n) (d : α) :
    ((List.range n).map g).getD j d = g j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem dpr_getD_mem {l : List ℕ} {m : ℕ} (h : m < l.length) : l.getD m 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem dpr_nodup_getD {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i 0 = l.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (hl.getElem_inj_iff).1 h

/-! ## Arithmetic of the vertices -/

theorem dpr_ob_inj {L M k j d k' j' d' : ℕ} (hj : j < L) (hj' : j' < L) (hd : d < 3)
    (hd' : d' < 3) (h : ob L M k j + d = ob L M k' j' + d') : k = k' ∧ j = j' ∧ d = d' := by
  unfold ob at h
  have h1 : k * L + j = k' * L + j' := by omega
  have h2 : d = d' := by omega
  rcases lt_trichotomy k k' with hk | hk | hk
  · have := Nat.mul_le_mul_right L (show k + 1 ≤ k' by omega)
    rw [Nat.succ_mul] at this; omega
  · subst hk; exact ⟨rfl, by omega, h2⟩
  · have := Nat.mul_le_mul_right L (show k' + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this; omega

theorem dpr_ob_ge (L M k j : ℕ) : 2 * L + 2 * M ≤ ob L M k j := by unfold ob; omega

theorem dpr_ob_lt {L M k j d : ℕ} (hk : k < M) (hj : j < L) (hd : d < 3) :
    ob L M k j + d < 2 * L + 2 * M + 3 * (M * L) := by
  unfold ob
  have := Nat.mul_le_mul_right L (show k + 1 ≤ M by omega)
  rw [Nat.succ_mul] at this; omega

theorem dpr_nV (w : List SatSym) : nV w = 2 * NV w + 2 * mC w + 3 * (mC w * NV w) := rfl

/-! ## Routes -/

/-- The route of variable `j` on side `b` (`false`: positive, `true`: negative). -/
def dpr_R (w : List SatSym) (b : Bool) (j : ℕ) : ℕ → ℕ :=
  if b then rN w (NV w) (mC w) j else rP w (NV w) (mC w) j

theorem dpr_R_false (w : List SatSym) (j : ℕ) : dpr_R w false j = rP w (NV w) (mC w) j := rfl

theorem dpr_R_true (w : List SatSym) (j : ℕ) : dpr_R w true j = rN w (NV w) (mC w) j := rfl

theorem dpr_R_ob (w : List SatSym) (b : Bool) (j k : ℕ) :
    ∃ d < 3, dpr_R w b j k = ob (NV w) (mC w) k j + d ∧
      (d = 0 → sy w k j = if b then neg else pos) ∧ (b = true → d ≠ 1) ∧ (b = false → d ≠ 2) := by
  cases b
  · rw [dpr_R_false]; unfold rP
    by_cases h : sy w k j = pos
    · rw [if_pos h]; exact ⟨0, by omega, rfl, fun _ => by simpa using h, by simp, by simp⟩
    · rw [if_neg h]; exact ⟨1, by omega, rfl, by simp, by simp, by simp⟩
  · rw [dpr_R_true]; unfold rN
    by_cases h : sy w k j = neg
    · rw [if_pos h]; exact ⟨0, by omega, rfl, fun _ => by simpa using h, by simp, by simp⟩
    · rw [if_neg h]; exact ⟨2, by omega, rfl, by simp, by simp, by simp⟩

theorem dpr_R_ge (w : List SatSym) (b : Bool) (j k : ℕ) :
    2 * NV w + 2 * mC w ≤ dpr_R w b j k := by
  obtain ⟨d, _, h, _⟩ := dpr_R_ob w b j k
  have := dpr_ob_ge (NV w) (mC w) k j; omega

theorem dpr_R_inj (w : List SatSym) {b b' : Bool} {j j' k k' : ℕ} (hj : j < NV w)
    (hj' : j' < NV w) (h : dpr_R w b j k = dpr_R w b' j' k') : b = b' ∧ j = j' ∧ k = k' := by
  obtain ⟨d, hd, e, h0, h1, h2⟩ := dpr_R_ob w b j k
  obtain ⟨d', hd', e', h0', h1', h2'⟩ := dpr_R_ob w b' j' k'
  rw [e, e'] at h
  obtain ⟨rfl, rfl, rfl⟩ := dpr_ob_inj hj hj' hd hd' h
  refine ⟨?_, rfl, rfl⟩
  cases b <;> cases b'
  · rfl
  · have : d = 0 := by have := h2 rfl; have := h1' rfl; omega
    have e1 := h0 this; have e2 := h0' this
    simp only [Bool.false_eq_true, if_false, if_true] at e1 e2
    rw [e1] at e2; exact absurd e2 (by decide)
  · have : d = 0 := by have := h1 rfl; have := h2' rfl; omega
    have e1 := h0 this; have e2 := h0' this
    simp only [Bool.false_eq_true, if_false, if_true] at e1 e2
    rw [e1] at e2; exact absurd e2 (by decide)
  · rfl

/-- Position `m` of the route `b` of variable `j`. -/
def dpr_pt (w : List SatSym) (b : Bool) (j m : ℕ) : ℕ :=
  if m = 0 then 2 * j else if m ≤ mC w then dpr_R w b j (m - 1) else 2 * j + 1

theorem dpr_pt_zero (w : List SatSym) (b : Bool) (j : ℕ) : dpr_pt w b j 0 = 2 * j := by
  simp [dpr_pt]

theorem dpr_pt_last (w : List SatSym) (b : Bool) (j : ℕ) :
    dpr_pt w b j (mC w + 1) = 2 * j + 1 := by
  simp [dpr_pt]

theorem dpr_pt_mid (w : List SatSym) (b : Bool) (j m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ mC w) :
    dpr_pt w b j m = dpr_R w b j (m - 1) := by
  unfold dpr_pt; rw [if_neg (by omega), if_pos h2]

theorem dpr_route_len (M j : ℕ) (r : ℕ → ℕ) : (route M j r).length = M + 2 := by
  simp [route]

theorem dpr_route_getD (w : List SatSym) (b : Bool) (j m : ℕ) (hm : m < mC w + 2) :
    (route (mC w) j (dpr_R w b j)).getD m 0 = dpr_pt w b j m := by
  unfold route
  rcases m with _ | m
  · simp [dpr_pt]
  · rw [List.getD_cons_succ, dpr_getD_append]
    simp only [List.length_map, List.length_range]
    split_ifs with h
    · rw [dpr_getD_map _ _ _ h, dpr_pt_mid w b j _ (by omega) (by omega)]; rfl
    · rw [show m - mC w = 0 by omega, show m + 1 = mC w + 1 by omega, dpr_pt_last]; rfl

theorem dpr_mem_route (M j x : ℕ) (r : ℕ → ℕ) :
    x ∈ route M j r ↔ x = 2 * j ∨ (∃ k < M, x = r k) ∨ x = 2 * j + 1 := by
  simp only [route, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨k, hk, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨k, hk, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr h)

/-! ## The edges -/

theorem dpr_dEdge (w : List SatSym) {x y : ℕ} (h : dEdge w x y) :
    (∃ j < NV w, ∃ b : Bool, ∃ m ≤ mC w, x = dpr_pt w b j m ∧ y = dpr_pt w b j (m + 1)) ∨
    ∃ k < mC w, ∃ j < NV w, (sy w k j = pos ∨ sy w k j = neg) ∧ y = ob (NV w) (mC w) k j ∧
      (x = 2 * NV w + 2 * k ∨ x = 2 * NV w + 2 * k + 1) := by
  rcases h with ⟨j, hj, hc | hc⟩ | h
  · left
    obtain ⟨m, hm, hm1, rfl, rfl⟩ := hc
    rw [dpr_route_len] at hm1
    rw [← dpr_R_false, dpr_route_getD w _ _ _ (by omega), dpr_route_getD w _ _ _ (by omega)]
    exact ⟨j, hj, false, m, by omega, rfl, rfl⟩
  · left
    obtain ⟨m, hm, hm1, rfl, rfl⟩ := hc
    rw [dpr_route_len] at hm1
    rw [← dpr_R_true, dpr_route_getD w _ _ _ (by omega), dpr_route_getD w _ _ _ (by omega)]
    exact ⟨j, hj, true, m, by omega, rfl, rfl⟩
  · right; exact h

theorem dpr_edge_route (w : List SatSym) (b : Bool) {j m : ℕ} (hj : j < NV w)
    (hm : m + 1 < (route (mC w) j (dpr_R w b j)).length) :
    dEdge w ((route (mC w) j (dpr_R w b j)).getD m 0)
      ((route (mC w) j (dpr_R w b j)).getD (m + 1) 0) := by
  left
  refine ⟨j, hj, ?_⟩
  cases b
  · exact Or.inl ⟨m, by rw [dpr_route_len] at hm ⊢; omega, hm, rfl, rfl⟩
  · exact Or.inr ⟨m, by rw [dpr_route_len] at hm ⊢; omega, hm, rfl, rfl⟩

/-- Neighbours of an inner route vertex. -/
theorem dpr_nb_mid (w : List SatSym) {b : Bool} {j m v : ℕ} (hj : j < NV w) (hm1 : 1 ≤ m)
    (hm : m ≤ mC w) (h : dEdge w (dpr_pt w b j m) v ∨ dEdge w v (dpr_pt w b j m)) :
    v = dpr_pt w b j (m - 1) ∨ v = dpr_pt w b j (m + 1) ∨ v = 2 * NV w + 2 * (m - 1) ∨
      v = 2 * NV w + 2 * (m - 1) + 1 := by
  rw [dpr_pt_mid w b j m hm1 hm] at h
  have hge := dpr_R_ge w b j (m - 1)
  rcases h with h | h <;> rcases dpr_dEdge w h with ⟨j', hj', b', m', hm', hx, hy⟩ |
    ⟨k, hk, j', hj', _, hy, hx⟩
  · rcases Nat.eq_zero_or_pos m' with rfl | hp
    · rw [dpr_pt_zero] at hx; omega
    · rw [dpr_pt_mid w _ _ _ hp hm'] at hx
      obtain ⟨rfl, rfl, he⟩ := dpr_R_inj w hj hj' hx
      right; left; rw [hy, show m' + 1 = m + 1 by omega]
  · omega
  · rcases Nat.lt_or_ge m' (mC w) with hp | hp
    · rw [dpr_pt_mid w _ _ _ (by omega) (by omega)] at hy
      obtain ⟨rfl, rfl, he⟩ := dpr_R_inj w hj hj' hy
      left; rw [hx, show m' = m - 1 by omega]
    · rw [show m' + 1 = mC w + 1 by omega, dpr_pt_last] at hy; omega
  · obtain ⟨d, hd, e, _⟩ := dpr_R_ob w b j (m - 1)
    rw [e, show ob (NV w) (mC w) k j' = ob (NV w) (mC w) k j' + 0 by rfl] at hy
    obtain ⟨rfl, _, _⟩ := dpr_ob_inj hj hj' hd (by omega) hy
    right; right; exact hx

/-- Neighbours of a variable terminal `s_j`. -/
theorem dpr_nb_s (w : List SatSym) {j v : ℕ} (hj : j < NV w)
    (h : dEdge w (2 * j) v ∨ dEdge w v (2 * j)) : ∃ b, v = dpr_pt w b j 1 := by
  rcases h with h | h <;> rcases dpr_dEdge w h with ⟨j', hj', b', m', hm', hx, hy⟩ |
    ⟨k, hk, j', hj', _, hy, hx⟩
  · rcases Nat.eq_zero_or_pos m' with rfl | hp
    · rw [dpr_pt_zero] at hx
      obtain rfl : j = j' := by omega
      exact ⟨b', hy⟩
    · rw [dpr_pt_mid w _ _ _ hp hm'] at hx
      have := dpr_R_ge w b' j' (m' - 1); omega
  · omega
  · rcases Nat.lt_or_ge m' (mC w) with hp | hp
    · rw [dpr_pt_mid w _ _ _ (by omega) (by omega)] at hy
      have := dpr_R_ge w b' j' (m' + 1 - 1); omega
    · rw [show m' + 1 = mC w + 1 by omega, dpr_pt_last] at hy; omega
  · have := dpr_ob_ge (NV w) (mC w) k j'; omega

/-- Neighbours of a clause terminal `c_k`. -/
theorem dpr_nb_c (w : List SatSym) {k v : ℕ} (hk : k < mC w)
    (h : dEdge w (2 * NV w + 2 * k) v ∨ dEdge w v (2 * NV w + 2 * k)) :
    ∃ j < NV w, (sy w k j = pos ∨ sy w k j = neg) ∧ v = ob (NV w) (mC w) k j := by
  rcases h with h | h <;> rcases dpr_dEdge w h with ⟨j', hj', b', m', hm', hx, hy⟩ |
    ⟨k', hk', j', hj', hl, hy, hx⟩
  · rcases Nat.eq_zero_or_pos m' with rfl | hp
    · rw [dpr_pt_zero] at hx; omega
    · rw [dpr_pt_mid w _ _ _ hp hm'] at hx
      have := dpr_R_ge w b' j' (m' - 1); omega
  · obtain rfl : k = k' := by omega
    exact ⟨j', hj', hl, hy⟩
  · rcases Nat.lt_or_ge m' (mC w) with hp | hp
    · rw [dpr_pt_mid w _ _ _ (by omega) (by omega)] at hy
      have := dpr_R_ge w b' j' (m' + 1 - 1); omega
    · rw [show m' + 1 = mC w + 1 by omega, dpr_pt_last] at hy; omega
  · have := dpr_ob_ge (NV w) (mC w) k' j'; omega

/-! ## The rows of the instance -/

/-- The adjacency rows. -/
def dpr_G (w : List SatSym) : List (List SatSym) := (List.range (nV w)).map (gRow w)

/-- The pair rows. -/
def dpr_P (w : List SatSym) : List (List SatSym) :=
  (List.range (NV w)).map (fun j => pRow (nV w) (2 * j) (2 * j + 1)) ++
    (List.range (mC w)).map (fun k => pRow (nV w) (2 * NV w + 2 * k) (2 * NV w + 2 * k + 1))

theorem dpr_clauses (w : List SatSym) :
    clauses (dpI w) = List.replicate (nV w) zero :: (dpr_G w ++ dpr_P w) := by
  have : dpI w = (List.replicate (nV w) zero :: (dpr_G w ++ dpr_P w)).flatMap (· ++ [sep]) := by
    simp only [dpI, dpr_G, dpr_P, List.append_assoc]
  rw [this]
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, List.mem_append, dpr_G, dpr_P, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | ⟨u, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨k, _, rfl⟩
  · simp [List.mem_replicate]
  · simp only [gRow, List.mem_map]; rintro ⟨v, _, h⟩; split_ifs at h
  · simp only [pRow, List.mem_map]; rintro ⟨v, _, h⟩; split_ifs at h
  · simp only [pRow, List.mem_map]; rintro ⟨v, _, h⟩; split_ifs at h

theorem dpr_len_G (w : List SatSym) : (dpr_G w).length = nV w := by simp [dpr_G]

theorem dpr_len_P (w : List SatSym) : (dpr_P w).length = NV w + mC w := by simp [dpr_P]

theorem dpr_take (w : List SatSym) : (dpr_G w ++ dpr_P w).take (nV w) = dpr_G w :=
  List.take_left' (dpr_len_G w)

theorem dpr_drop (w : List SatSym) : (dpr_G w ++ dpr_P w).drop (nV w) = dpr_P w :=
  List.drop_left' (dpr_len_G w)

theorem dpr_P_getD (w : List SatSym) {i : ℕ} (hi : i < NV w + mC w) :
    (dpr_P w).getD i [] = pRow (nV w) (2 * i) (2 * i + 1) := by
  unfold dpr_P
  rw [dpr_getD_append]
  simp only [List.length_map, List.length_range]
  split_ifs with h
  · rw [dpr_getD_map _ _ _ h]
  · rw [dpr_getD_map _ _ _ (by omega)]
    congr 1 <;> omega

theorem dpr_filter (a b : ℕ) (hab : a < b) : ∀ n,
    (List.range n).filter (fun p => decide (p = a ∨ p = b)) =
      (if a < n then [a] else []) ++ (if b < n then [b] else [])
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, dpr_filter a b hab n]
    by_cases ha : n = a
    · subst ha; simp [show ¬ b < n by omega, show n ≠ b by omega] <;> omega
    · by_cases hb : n = b
      · subst hb; simp [show a < n by omega, show a < n + 1 by omega]
      · have h1 : (a < n + 1 ↔ a < n) := by omega
        have h2 : (b < n + 1 ↔ b < n) := by omega
        simp [ha, hb, h1, h2]

theorem dpr_posIdx (n a b : ℕ) (hab : a < b) (hb : b < n) : posIdx (pRow n a b) = [a, b] := by
  unfold posIdx
  have hl : (pRow n a b).length = n := by simp [pRow]
  rw [hl]
  rw [List.filter_congr (q := fun p => decide (p = a ∨ p = b)) (fun p hp => by
    rw [List.mem_range] at hp
    unfold pRow
    rw [dpr_getD_map _ _ _ hp]
    by_cases h : p = a ∨ p = b <;> simp [h])]
  rw [dpr_filter a b hab n, if_pos (by omega), if_pos hb]; rfl

theorem dpr_entR (w : List SatSym) (u v : ℕ) :
    entR (dpr_G w) u v = pos ↔ u < nV w ∧ v < nV w ∧ (dEdge w u v ∨ dEdge w v u) := by
  unfold entR dpr_G
  rcases Nat.lt_or_ge u (nV w) with hu | hu
  · rw [dpr_getD_map _ _ _ hu]
    rcases Nat.lt_or_ge v (nV w) with hv | hv
    · unfold gRow; rw [dpr_getD_map _ _ _ hv]
      by_cases h : dEdge w u v ∨ dEdge w v u <;> simp [hu, hv, h]
    · rw [List.getD_eq_default _ _ (by simp [gRow]; omega)]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨_, h, _⟩; omega
  · rw [List.getD_eq_default ((List.range (nV w)).map (gRow w)) [] (by simp; omega)]
    constructor
    · intro h; simp at h
    · rintro ⟨h, _⟩; omega

theorem dpr_adj (w : List SatSym) {u v : ℕ} (h : adjR (dpr_G w) u v) :
    dEdge w u v ∨ dEdge w v u := by
  rcases h with h | h
  · exact ((dpr_entR w u v).1 h).2.2
  · exact ((dpr_entR w v u).1 h).2.2.symm

theorem dpr_adj_of (w : List SatSym) {u v : ℕ} (hu : u < nV w) (hv : v < nV w)
    (h : dEdge w u v ∨ dEdge w v u) : adjR (dpr_G w) u v :=
  Or.inl ((dpr_entR w u v).2 ⟨hu, hv, h⟩)

/-! ## Backward direction -/

theorem dpr_pt_mid_ge (w : List SatSym) (b : Bool) (j m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ mC w) :
    2 * NV w + 2 * mC w ≤ dpr_pt w b j m := by
  rw [dpr_pt_mid w b j m h1 h2]; exact dpr_R_ge w b j _

/-- The path of a variable contains all its positive or all its negative occurrence vertices. -/
theorem dpr_var (w : List SatSym) {j : ℕ} (hj : j < NV w) (σ : List ℕ) (hnd : σ.Nodup)
    (h0 : σ.getD 0 0 = 2 * j) (hl : σ.getD (σ.length - 1) 0 = 2 * j + 1) (h2 : 2 ≤ σ.length)
    (hadj : ∀ m, m + 1 < σ.length →
      dEdge w (σ.getD m 0) (σ.getD (m + 1) 0) ∨ dEdge w (σ.getD (m + 1) 0) (σ.getD m 0))
    (hnc : ∀ k < mC w, 2 * NV w + 2 * k ∉ σ ∧ 2 * NV w + 2 * k + 1 ∉ σ) :
    (∀ k < mC w, sy w k j = pos → ob (NV w) (mC w) k j ∈ σ) ∨
      (∀ k < mC w, sy w k j = neg → ob (NV w) (mC w) k j ∈ σ) := by
  rcases Nat.eq_zero_or_pos (mC w) with hM | hM
  · left; intro k hk; omega
  obtain ⟨b, hb⟩ := dpr_nb_s w hj (h0 ▸ hadj 0 (by omega))
  have ind : ∀ m, m + 1 ≤ mC w → m + 1 < σ.length ∧ σ.getD m 0 = dpr_pt w b j m ∧
      σ.getD (m + 1) 0 = dpr_pt w b j (m + 1) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by omega, by rw [h0, dpr_pt_zero], hb⟩
    | succ m ih =>
      intro hm
      obtain ⟨hl1, e0, e1⟩ := ih (by omega)
      have hge := dpr_pt_mid_ge w b j (m + 1) (by omega) (by omega)
      have hl2 : m + 2 < σ.length := by
        by_contra hc
        have : m + 1 = σ.length - 1 := by omega
        have h3 : σ.getD (m + 1) 0 = 2 * j + 1 := by rw [this]; exact hl
        omega
      have hn := dpr_nb_mid w hj (b := b) (m := m + 1) (by omega) (by omega)
        (by rw [← e1]; exact hadj (m + 1) hl2)
      simp only [Nat.add_sub_cancel] at hn
      refine ⟨hl2, e1, ?_⟩
      rcases hn with h | h | h | h
      · rw [← e0] at h
        have := dpr_nodup_getD hnd hl2 (by omega) h; omega
      · exact h
      · exact absurd (h ▸ dpr_getD_mem hl2) (hnc m (by omega)).1
      · exact absurd (h ▸ dpr_getD_mem hl2) (hnc m (by omega)).2
  have key : ∀ k < mC w, dpr_R w b j k ∈ σ := by
    intro k hk
    obtain ⟨hl1, _, e1⟩ := ind k (by omega)
    rw [dpr_pt_mid w b j (k + 1) (by omega) (by omega), Nat.add_sub_cancel] at e1
    rw [← e1]; exact dpr_getD_mem hl1
  cases b
  · left; intro k hk hs
    have := key k hk
    rwa [dpr_R_false, rP, if_pos hs] at this
  · right; intro k hk hs
    have := key k hk
    rwa [dpr_R_true, rN, if_pos hs] at this

theorem dpr_cross {σs : List (List ℕ)} (hnd : σs.flatten.Nodup) {i i' x : ℕ}
    (hi : i < σs.length) (hi' : i' < σs.length) (h1 : x ∈ σs.getD i []) (h2 : x ∈ σs.getD i' []) :
    i = i' := by
  rw [List.getD_eq_getElem _ _ hi] at h1
  rw [List.getD_eq_getElem _ _ hi'] at h2
  have hp := List.pairwise_iff_getElem.1 (List.nodup_flatten.1 hnd).2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp i i' hi hi' h h1 h2
  · exact hp i' i hi' hi h h2 h1

theorem dpr_bwd (w : List SatSym) (h : DPLang (dpI w)) :
    ∃ a : ℕ → Bool, ∀ c ∈ clauses w, ClauseSat a c := by
  obtain ⟨hr, rest, hcl, _, σs, hlen, hnd, hσ⟩ := h
  rw [dpr_clauses] at hcl
  simp only [List.cons.injEq] at hcl
  obtain ⟨rfl, rfl⟩ := hcl
  simp only [List.length_replicate, dpr_take, dpr_drop, dpr_len_P] at hlen hσ
  set M := mC w with hM
  set L := NV w with hL
  -- facts about each path
  have hpath : ∀ i < L + M, (σs.getD i []).getD 0 0 = 2 * i ∧
      (σs.getD i []).getD ((σs.getD i []).length - 1) 0 = 2 * i + 1 ∧
      2 ≤ (σs.getD i []).length ∧ 2 * i ∈ σs.getD i [] ∧ 2 * i + 1 ∈ σs.getD i [] ∧
      (∀ m, m + 1 < (σs.getD i []).length →
        dEdge w ((σs.getD i []).getD m 0) ((σs.getD i []).getD (m + 1) 0) ∨
          dEdge w ((σs.getD i []).getD (m + 1) 0) ((σs.getD i []).getD m 0)) := by
    intro i hi
    obtain ⟨hh, hla, _, hadj⟩ := hσ i (by omega)
    rw [dpr_P_getD w hi, dpr_posIdx _ _ _ (by omega) (by rw [dpr_nV]; omega)] at hh hla
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton] at hh hla
    set σ := σs.getD i []
    have g0 : σ.getD 0 0 = 2 * i := by
      rw [List.head?_eq_getElem?] at hh; rw [List.getD_eq_getElem?_getD, hh]; rfl
    have gl : σ.getD (σ.length - 1) 0 = 2 * i + 1 := by
      rw [List.getLast?_eq_getElem?] at hla; rw [List.getD_eq_getElem?_getD, hla]; rfl
    have m0 := List.mem_of_mem_head? (show 2 * i ∈ σ.head? from hh)
    have m1 := List.mem_of_getLast? hla
    have h2 : 2 ≤ σ.length := by
      rcases Nat.lt_or_ge σ.length 2 with h | h
      · rcases Nat.lt_or_ge σ.length 1 with h' | h'
        · simp [List.length_eq_zero_iff.1 (by omega : σ.length = 0)] at m0
        · rw [show σ.length - 1 = 0 by omega, g0] at gl; omega
      · exact h
    exact ⟨g0, gl, h2, m0, m1, fun m hm => dpr_adj w (hadj m hm)⟩
  have hcr : ∀ i < L + M, ∀ i' < L + M, ∀ x, x ∈ σs.getD i [] → x ∈ σs.getD i' [] → i = i' :=
    fun i hi i' hi' x h1 h2 => dpr_cross hnd (by omega) (by omega) h1 h2
  -- the occurrence chosen by every clause path
  have hex : ∀ k, ∃ j, k < M → j < L ∧ (sy w k j = pos ∨ sy w k j = neg) ∧
      ob L M k j ∉ σs.getD j [] := by
    intro k
    by_cases hk : k < M
    · obtain ⟨g0, _, h2, _, _, hadj⟩ := hpath (L + k) (by omega)
      have := hadj 0 (by omega)
      rw [g0, show 2 * (L + k) = 2 * L + 2 * k by ring] at this
      obtain ⟨j, hj, hl, he⟩ := dpr_nb_c w hk this
      refine ⟨j, fun _ => ⟨hj, hl, fun hm => ?_⟩⟩
      have := hcr j (by omega) (L + k) (by omega) _ hm (he ▸ dpr_getD_mem (by omega))
      omega
    · exact ⟨0, fun h => absurd h hk⟩
  choose jj hjj using hex
  have hdi : ∀ j < L, (∀ k < M, sy w k j = pos → ob L M k j ∈ σs.getD j []) ∨
      (∀ k < M, sy w k j = neg → ob L M k j ∈ σs.getD j []) := by
    intro j hj
    obtain ⟨g0, gl, h2, _, _, hadj⟩ := hpath j (by omega)
    refine dpr_var w hj _ ?_ g0 gl h2 hadj fun k hk => ⟨fun hm => ?_, fun hm => ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.nodup_flatten.1 hnd |>.1 _ (List.getElem_mem _)
    · obtain ⟨_, _, _, m0, _, _⟩ := hpath (L + k) (by omega)
      rw [show 2 * (L + k) = 2 * L + 2 * k by ring] at m0
      have := hcr j (by omega) (L + k) (by omega) _ hm m0; omega
    · obtain ⟨_, _, _, _, m1, _⟩ := hpath (L + k) (by omega)
      rw [show 2 * (L + k) + 1 = 2 * L + 2 * k + 1 by ring] at m1
      have := hcr j (by omega) (L + k) (by omega) _ hm m1; omega
  refine ⟨fun j => decide (∀ k < M, sy w k j = neg → ob L M k j ∈ σs.getD j []),
    fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨hj, hl, hn⟩ := hjj k hk
  have hcm : (clauses w)[k] = (clauses w).getD k [] := (List.getD_eq_getElem _ _ hk).symm
  refine ⟨jj k, ?_, ?_⟩
  · by_contra hge
    have : sy w k (jj k) = zero := by
      unfold sy; rw [List.getD_eq_default _ _ (by rw [← hcm]; omega)]
    rw [this] at hl; rcases hl with hl | hl <;> exact absurd hl (by decide)
  · rw [hcm]
    change litTrue _ _ (sy w k (jj k))
    rcases hl with hs | hs
    · rw [hs]; simp only [litTrue, decide_eq_true_eq]
      rcases hdi (jj k) hj with hd | hd
      · exact absurd (hd k hk hs) hn
      · exact hd
    · rw [hs]; simp only [litTrue, decide_eq_false_iff_not, not_forall]
      exact ⟨k, hk, hs, hn⟩

/-! ## Forward direction -/

theorem dpr_clause_lt (w : List SatSym) {c : List SatSym} (hc : c ∈ clauses w) :
    c.length < NV w := by
  have h : List.Sublist (c ++ [sep]) (Pnp.Karp.Clique.trunc w) := by
    unfold Pnp.Karp.Clique.trunc
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
  have := h.length_le
  simp at this
  unfold NV; omega

theorem dpr_route_nodup (w : List SatSym) (b : Bool) {j : ℕ} (hj : j < NV w) :
    (route (mC w) j (dpr_R w b j)).Nodup := by
  unfold route
  have hge : ∀ k, 2 * j + 1 < dpr_R w b j k := fun k => by have := dpr_R_ge w b j k; omega
  refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨?_, by simp, ?_⟩⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, not_or]
    refine ⟨?_, by omega⟩
    rintro ⟨k, _, hk⟩; have := hge k; omega
  · refine List.Nodup.map_on (fun x _ y _ hxy => (dpr_R_inj w hj hj hxy).2.2) List.nodup_range
  · intro x hx y hy
    simp only [List.mem_map, List.mem_singleton] at hx hy
    obtain ⟨k, _, rfl⟩ := hx
    have := hge k; omega

theorem dpr_fwd (w : List SatSym) (a : ℕ → Bool) (ha : ∀ c ∈ clauses w, ClauseSat a c) :
    DPLang (dpI w) := by
  set M := mC w with hM
  set L := NV w with hL
  have hex : ∀ k, ∃ j, k < M → j < L ∧ (sy w k j = pos ∨ sy w k j = neg) ∧
      litTrue a j (sy w k j) := by
    intro k
    by_cases hk : k < M
    · have hc : (clauses w).getD k [] ∈ clauses w := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
      obtain ⟨j, hj, hl⟩ := ha _ hc
      refine ⟨j, fun _ => ⟨by have := dpr_clause_lt w hc; omega, ?_, hl⟩⟩
      change litTrue a j (sy w k j) at hl
      revert hl; cases sy w k j <;> simp [litTrue]
    · exact ⟨0, fun h => absurd h hk⟩
  choose jj hjj using hex
  let F : ℕ → List ℕ := fun i => if i < L then route M i (dpr_R w (a i) i) else
    [2 * i, ob L M (i - L) (jj (i - L)), 2 * i + 1]
  let σs := (List.range (L + M)).map F
  have hlen : σs.length = L + M := by simp [σs]
  have hget : ∀ i < L + M, σs.getD i [] = F i := fun i hi => dpr_getD_map _ _ _ hi _
  have hn : nV w = 2 * L + 2 * M + 3 * (M * L) := rfl
  -- owners of the vertices
  have own : ∀ i < L + M, ∀ x ∈ F i, (x < 2 * L + 2 * M ∧ x / 2 = i) ∨
      ∃ k < M, ∃ j < L, ∃ d < 3, x = ob L M k j + d ∧
        (i < L → j = i ∧ (d = 0 → sy w k j = if a j then neg else pos)) ∧
        (L ≤ i → k = i - L ∧ j = jj k ∧ d = 0) := by
    intro i hi x hx
    by_cases hiL : i < L
    · simp only [F, if_pos hiL] at hx
      rcases (dpr_mem_route _ _ _ _).1 hx with rfl | ⟨k, hk, rfl⟩ | rfl
      · left; omega
      · right
        obtain ⟨d, hd, e, h0, _⟩ := dpr_R_ob w (a i) i k
        exact ⟨k, hk, i, hiL, d, hd, e, fun _ => ⟨rfl, h0⟩, fun h => absurd h (by omega)⟩
      · left; omega
    · simp only [F, if_neg hiL, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · left; omega
      · right
        exact ⟨i - L, by omega, jj (i - L), (hjj _ (by omega)).1, 0, by omega, rfl,
          fun h => absurd h hiL, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · left; omega
  have hdisj : ∀ i < L + M, ∀ i' < L + M, ∀ x, x ∈ F i → x ∈ F i' → i = i' := by
    intro i hi i' hi' x h1 h2
    rcases own i hi x h1 with ⟨hx, e⟩ | ⟨k, hk, j, hj, d, hd, e, hA, hB⟩ <;>
      rcases own i' hi' x h2 with ⟨hx', e'⟩ | ⟨k', hk', j', hj', d', hd', e', hA', hB'⟩
    · omega
    · have := dpr_ob_ge L M k' j'; omega
    · have := dpr_ob_ge L M k j; omega
    · rw [e] at e'
      obtain ⟨rfl, rfl, rfl⟩ := dpr_ob_inj hj hj' hd hd' e'
      by_cases hiL : i < L <;> by_cases hiL' : i' < L
      · rw [← (hA hiL).1, (hA' hiL').1]
      · obtain ⟨_, hjk, hd0⟩ := hB' (by omega)
        have hs := (hA hiL).2 hd0
        have ht := (hjj k hk).2.2
        rw [← hjk] at ht
        rw [hs] at ht
        cases h : a j <;> simp [h, litTrue] at ht
      · obtain ⟨_, hjk, hd0⟩ := hB (by omega)
        have hs := (hA' hiL').2 hd0
        have ht := (hjj k hk).2.2
        rw [← hjk] at ht
        rw [hs] at ht
        cases h : a j <;> simp [h, litTrue] at ht
      · have := (hB (by omega)).1; have := (hB' (by omega)).1; omega
  have hnodF : ∀ i < L + M, (F i).Nodup := by
    intro i hi
    by_cases hiL : i < L
    · simp only [F, if_pos hiL]; exact dpr_route_nodup w _ hiL
    · simp only [F, if_neg hiL]
      have := dpr_ob_ge L M (i - L) (jj (i - L))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨by omega, by omega⟩, by omega, by simp⟩
  have hltF : ∀ i < L + M, ∀ x ∈ F i, x < nV w := by
    intro i hi x hx
    rcases own i hi x hx with ⟨h1, _⟩ | ⟨k, hk, j, hj, d, hd, e, _⟩
    · omega
    · rw [e, hn]; exact dpr_ob_lt hk hj hd
  refine ⟨_, _, dpr_clauses w, ?_, σs, ?_, ?_, ?_⟩
  · simp only [List.length_replicate, dpr_drop]
    intro r hr
    simp only [dpr_P, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [dpr_posIdx _ _ _ (by omega) (by omega)]; rfl
    · rw [dpr_posIdx _ _ _ (by omega) (by omega)]; rfl
  · simp only [List.length_replicate, dpr_drop, dpr_len_P, hlen]; omega
  · refine List.nodup_flatten.2 ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      exact hnodF i (List.mem_range.1 hi)
    · refine List.pairwise_map.2 (List.nodup_range.pairwise_of_forall_ne fun i hi i' hi' hne => ?_)
      rw [List.mem_range] at hi hi'
      intro x h1 h2
      exact hne (hdisj i hi i' hi' x h1 h2)
  · simp only [List.length_replicate, dpr_drop, dpr_take]
    intro i hi
    rw [hlen] at hi
    rw [hget i hi, dpr_P_getD w hi, dpr_posIdx _ _ _ (by omega) (by omega)]
    refine ⟨?_, ?_, hltF i hi, ?_⟩
    · by_cases hiL : i < L
      · simp [F, hiL, route]
      · simp [F, hiL]
    · by_cases hiL : i < L
      · simp [F, hiL, route, List.getLast?_cons, List.getLast?_append]
      · simp [F, hiL]
    · intro m hm
      have hu := hltF i hi _ (dpr_getD_mem (m := m) (by omega))
      have hv := hltF i hi _ (dpr_getD_mem hm)
      refine dpr_adj_of w hu hv ?_
      by_cases hiL : i < L
      · simp only [F, if_pos hiL] at hm ⊢
        exact Or.inl (dpr_edge_route w _ hiL hm)
      · simp only [F, if_neg hiL] at hm ⊢
        simp only [List.length_cons, List.length_singleton, List.length_nil] at hm
        obtain ⟨hj, hl, _⟩ := hjj (i - L) (by omega)
        have hc : dEdge w (2 * i) (ob L M (i - L) (jj (i - L))) ∧
            dEdge w (2 * i + 1) (ob L M (i - L) (jj (i - L))) := by
          constructor <;> right <;> refine ⟨i - L, by omega, jj (i - L), hj, hl, rfl, ?_⟩ <;> omega
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact Or.inl hc.1
        · exact Or.inr hc.2

theorem sat_iff_dp (w : List SatSym) : SATLang w ↔ DPLang (dpI w) := by
  rw [clauses_sat_iff]
  exact ⟨fun ⟨a, ha⟩ => dpr_fwd w a ha, dpr_bwd w⟩

end Pnp.Karp.DisjPaths
