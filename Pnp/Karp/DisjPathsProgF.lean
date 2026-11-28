import Pnp.Karp.DisjPathsProgE

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 6: the edges of `dpI` in closed form

Characterization of `dEdge w u v ∨ dEdge w v u` for the vertex kinds: variable terminals
`2j`, `2j + 1`, clause terminals `2L + 2k (+ 1)`, occurrence vertices `ob k j + δ`.
-/

namespace Pnp.Karp.DisjPaths

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

theorem dpp_route_len (M j : ℕ) (r : ℕ → ℕ) : (route M j r).length = M + 2 := by
  simp [route]

theorem dpp_route_getD (M j : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    (route M j r).getD m 0 =
      if m = 0 then 2 * j else if m ≤ M then r (m - 1) else if m = M + 1 then 2 * j + 1 else 0 := by
  rcases m with _ | m
  · simp [route]
  · simp only [route, List.getD_cons_succ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD]
    by_cases h : m < M
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [h, show m + 1 ≤ M by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      by_cases h2 : m = M
      · subst h2; simp
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp [h, h2, show ¬ m + 1 ≤ M by omega]

theorem dpp_consec_route (M j : ℕ) (r : ℕ → ℕ) (u v : ℕ) :
    consec (route M j r) u v ↔ (M = 0 ∧ u = 2 * j ∧ v = 2 * j + 1) ∨
      (0 < M ∧ u = 2 * j ∧ v = r 0) ∨ (∃ i, i + 1 < M ∧ u = r i ∧ v = r (i + 1)) ∨
      (0 < M ∧ u = r (M - 1) ∧ v = 2 * j + 1) := by
  unfold consec
  simp only [dpp_route_len, dpp_route_getD]
  constructor
  · rintro ⟨m, hm, hm1, rfl, rfl⟩
    rcases m with _ | m
    · rcases Nat.eq_zero_or_pos M with h | h
      · left; simp [h]
      · right; left; simp [h, show 1 ≤ M by omega]
    · by_cases h : m + 1 < M
      · right; right; left
        exact ⟨m, h, by simp [show m + 1 ≤ M by omega], by simp [show m + 2 ≤ M by omega]⟩
      · right; right; right
        refine ⟨by omega, ?_, ?_⟩
        · simp [show m + 1 ≤ M by omega]; congr 1; omega
        · simp [show ¬ m + 2 ≤ M by omega, show m + 1 + 1 = M + 1 by omega]
  · rintro (⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩)
    · exact ⟨0, by omega, by omega, by simp, by simp [h1]⟩
    · exact ⟨0, by omega, by omega, by simp, by simp [show 1 ≤ M by omega]⟩
    · exact ⟨i + 1, by omega, by omega, by simp [show i + 1 ≤ M by omega],
        by simp [show i + 2 ≤ M by omega]⟩
    · exact ⟨M, by omega, by omega, by simp [show M ≠ 0 by omega], by simp⟩

/-! ## The occurrence vertices -/

/-- Offsets of the routes. -/
def dpp_dP (s : SatSym) : ℕ := if s = pos then 0 else 1
def dpp_dN (s : SatSym) : ℕ := if s = neg then 0 else 2

theorem dpp_rP_eq (w : List SatSym) (L M j k : ℕ) :
    rP w L M j k = ob L M k j + dpp_dP (sy w k j) := by
  unfold rP dpp_dP; split_ifs <;> rfl

theorem dpp_rN_eq (w : List SatSym) (L M j k : ℕ) :
    rN w L M j k = ob L M k j + dpp_dN (sy w k j) := by
  unfold rN dpp_dN; split_ifs <;> rfl

theorem dpp_dP_lt (s : SatSym) : dpp_dP s < 3 := by unfold dpp_dP; split_ifs <;> omega
theorem dpp_dN_lt (s : SatSym) : dpp_dN s < 3 := by unfold dpp_dN; split_ifs <;> omega

theorem dpp_ob_ge (L M k j : ℕ) : 2 * L + 2 * M ≤ ob L M k j := by unfold ob; omega

theorem dpp_ob_lt (L M k j δ : ℕ) (hk : k < M) (hj : j < L) (hδ : δ < 3) :
    ob L M k j + δ < 2 * L + 2 * M + 3 * (M * L) := by
  unfold ob
  have : k * L + j < M * L := by
    calc k * L + j < k * L + L := by omega
      _ = (k + 1) * L := by ring
      _ ≤ M * L := Nat.mul_le_mul_right _ hk
  omega

theorem dpp_ob_inj {L M k j δ k' j' δ' : ℕ} (hj : j < L) (hj' : j' < L) (hδ : δ < 3)
    (hδ' : δ' < 3) : ob L M k j + δ = ob L M k' j' + δ' ↔ k = k' ∧ j = j' ∧ δ = δ' := by
  constructor
  · intro h
    unfold ob at h
    have h1 : k * L + j = k' * L + j' := by omega
    have h2 : δ = δ' := by omega
    have hk : k = k' := by
      have e1 : (k * L + j) / L = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      have e2 : (k' * L + j') / L = k' := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj', Nat.zero_add]
      rw [← e1, ← e2, h1]
    subst hk
    exact ⟨rfl, by omega, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem dpp_onP_iff (s : SatSym) (δ : ℕ) : dpp_onP s δ = true ↔ δ = dpp_dP s := by
  unfold dpp_onP dpp_dP; split_ifs with h <;> simp [h] <;> omega

theorem dpp_onN_iff (s : SatSym) (δ : ℕ) : dpp_onN s δ = true ↔ δ = dpp_dN s := by
  unfold dpp_onN dpp_dN; split_ifs with h <;> simp [h] <;> omega

theorem dpp_R1_iff (s : SatSym) (δ : ℕ) :
    dpp_R1 s δ = true ↔ δ = dpp_dP s ∨ δ = dpp_dN s := by
  rw [dpp_R1, Bool.or_eq_true, dpp_onP_iff, dpp_onN_iff]

theorem dpp_rP_ge (w : List SatSym) (j k : ℕ) :
    2 * NV w + 2 * mC w ≤ rP w (NV w) (mC w) j k := by
  rw [dpp_rP_eq]; have := dpp_ob_ge (NV w) (mC w) k j; omega

theorem dpp_rN_ge (w : List SatSym) (j k : ℕ) :
    2 * NV w + 2 * mC w ≤ rN w (NV w) (mC w) j k := by
  rw [dpp_rN_eq]; have := dpp_ob_ge (NV w) (mC w) k j; omega

/-- The kinds of the two ends of a directed edge. -/
theorem dpp_dE_cls (w : List SatSym) (u v : ℕ) (h : dEdge w u v) :
    (u % 2 = 0 ∧ u < 2 * NV w ∧ ((v % 2 = 1 ∧ v < 2 * NV w) ∨ 2 * NV w + 2 * mC w ≤ v)) ∨
    (2 * NV w + 2 * mC w ≤ u ∧ (2 * NV w + 2 * mC w ≤ v ∨ (v % 2 = 1 ∧ v < 2 * NV w))) ∨
    (2 * NV w ≤ u ∧ u < 2 * NV w + 2 * mC w ∧ 2 * NV w + 2 * mC w ≤ v) := by
  rcases h with ⟨j, hj, h | h⟩ | ⟨k, hk, j, hj, -, rfl, hu⟩
  · rw [dpp_consec_route] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · omega
    · have := dpp_rP_ge w j 0; omega
    · have := dpp_rP_ge w j i; have := dpp_rP_ge w j (i + 1); omega
    · have := dpp_rP_ge w j (mC w - 1); omega
  · rw [dpp_consec_route] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · omega
    · have := dpp_rN_ge w j 0; omega
    · have := dpp_rN_ge w j i; have := dpp_rN_ge w j (i + 1); omega
    · have := dpp_rN_ge w j (mC w - 1); omega
  · have := dpp_ob_ge (NV w) (mC w) k j; omega

section Exact
variable (w : List SatSym)

theorem dpp_E_ST {j j' : ℕ} (hj : j < NV w) (hj' : j' < NV w) :
    dEdge w (2 * j) (2 * j' + 1) ↔ mC w = 0 ∧ j = j' := by
  constructor
  · rintro (⟨j'', hj'', h | h⟩ | ⟨k, hk, j'', hj'', -, hv, -⟩)
    · rw [dpp_consec_route] at h
      rcases h with ⟨h0, h1, h2⟩ | ⟨-, -, h2⟩ | ⟨i, -, h1, -⟩ | ⟨-, h1, -⟩
      · exact ⟨h0, by omega⟩
      · have := dpp_rP_ge w j'' 0; omega
      · have := dpp_rP_ge w j'' i; omega
      · have := dpp_rP_ge w j'' (mC w - 1); omega
    · rw [dpp_consec_route] at h
      rcases h with ⟨h0, h1, h2⟩ | ⟨-, -, h2⟩ | ⟨i, -, h1, -⟩ | ⟨-, h1, -⟩
      · exact ⟨h0, by omega⟩
      · have := dpp_rN_ge w j'' 0; omega
      · have := dpp_rN_ge w j'' i; omega
      · have := dpp_rN_ge w j'' (mC w - 1); omega
    · have := dpp_ob_ge (NV w) (mC w) k j''; omega
  · rintro ⟨h0, rfl⟩
    exact Or.inl ⟨j, hj, Or.inl ((dpp_consec_route _ _ _ _ _).2 (Or.inl ⟨h0, rfl, rfl⟩))⟩

theorem dpp_E_SO {j k' j' δ' : ℕ} (hj : j < NV w) (hk' : k' < mC w) (hj' : j' < NV w)
    (hδ' : δ' < 3) :
    dEdge w (2 * j) (ob (NV w) (mC w) k' j' + δ') ↔
      k' = 0 ∧ j' = j ∧ dpp_R1 (sy w k' j') δ' = true := by
  rw [dpp_R1_iff]
  constructor
  · rintro (⟨j'', hj'', h | h⟩ | ⟨k, hk, j'', hj'', -, -, hu⟩)
    · rw [dpp_consec_route] at h
      rcases h with ⟨h0, -, -⟩ | ⟨-, h1, h2⟩ | ⟨i, -, h1, -⟩ | ⟨-, h1, -⟩
      · omega
      · rw [dpp_rP_eq, dpp_ob_inj hj' hj'' hδ' (dpp_dP_lt _)] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact ⟨rfl, by omega, Or.inl rfl⟩
      · have := dpp_rP_ge w j'' i; omega
      · have := dpp_rP_ge w j'' (mC w - 1); omega
    · rw [dpp_consec_route] at h
      rcases h with ⟨h0, -, -⟩ | ⟨-, h1, h2⟩ | ⟨i, -, h1, -⟩ | ⟨-, h1, -⟩
      · omega
      · rw [dpp_rN_eq, dpp_ob_inj hj' hj'' hδ' (dpp_dN_lt _)] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact ⟨rfl, by omega, Or.inr rfl⟩
      · have := dpp_rN_ge w j'' i; omega
      · have := dpp_rN_ge w j'' (mC w - 1); omega
    · omega
  · rintro ⟨rfl, hjj, hd | hd⟩
    · refine Or.inl ⟨j, hj, Or.inl ((dpp_consec_route _ _ _ _ _).2 (Or.inr (Or.inl
        ⟨by omega, rfl, ?_⟩)))⟩
      rw [dpp_rP_eq, hd, hjj]
    · refine Or.inl ⟨j, hj, Or.inr ((dpp_consec_route _ _ _ _ _).2 (Or.inr (Or.inl
        ⟨by omega, rfl, ?_⟩)))⟩
      rw [dpp_rN_eq, hd, hjj]

theorem dpp_E_OT {k j δ j' : ℕ} (hk : k < mC w) (hj : j < NV w) (hδ : δ < 3) (hj' : j' < NV w) :
    dEdge w (ob (NV w) (mC w) k j + δ) (2 * j' + 1) ↔
      j = j' ∧ k + 1 = mC w ∧ dpp_R1 (sy w k j) δ = true := by
  rw [dpp_R1_iff]
  constructor
  · rintro (⟨j'', hj'', h | h⟩ | ⟨k'', hk'', j'', hj'', -, hv, -⟩)
    · rw [dpp_consec_route] at h
      rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨i, -, -, h2⟩ | ⟨h0, h1, h2⟩
      · have := dpp_ob_ge (NV w) (mC w) k j; omega
      · have := dpp_ob_ge (NV w) (mC w) k j; omega
      · have := dpp_rP_ge w j'' (i + 1); omega
      · rw [dpp_rP_eq, dpp_ob_inj hj hj'' hδ (dpp_dP_lt _)] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        exact ⟨by omega, by omega, Or.inl rfl⟩
    · rw [dpp_consec_route] at h
      rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨i, -, -, h2⟩ | ⟨h0, h1, h2⟩
      · have := dpp_ob_ge (NV w) (mC w) k j; omega
      · have := dpp_ob_ge (NV w) (mC w) k j; omega
      · have := dpp_rN_ge w j'' (i + 1); omega
      · rw [dpp_rN_eq, dpp_ob_inj hj hj'' hδ (dpp_dN_lt _)] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        exact ⟨by omega, by omega, Or.inr rfl⟩
    · have := dpp_ob_ge (NV w) (mC w) k'' j''; omega
  · rintro ⟨rfl, hkM, hd | hd⟩
    · refine Or.inl ⟨j, hj, Or.inl ((dpp_consec_route _ _ _ _ _).2 (Or.inr (Or.inr (Or.inr
        ⟨by omega, ?_, rfl⟩))))⟩
      rw [show mC w - 1 = k by omega, dpp_rP_eq, ← hd]
    · refine Or.inl ⟨j, hj, Or.inr ((dpp_consec_route _ _ _ _ _).2 (Or.inr (Or.inr (Or.inr
        ⟨by omega, ?_, rfl⟩))))⟩
      rw [show mC w - 1 = k by omega, dpp_rN_eq, ← hd]

theorem dpp_E_OO {k j δ k' j' δ' : ℕ} (hk : k < mC w) (hj : j < NV w) (hδ : δ < 3)
    (hk' : k' < mC w) (hj' : j' < NV w) (hδ' : δ' < 3) :
    dEdge w (ob (NV w) (mC w) k j + δ) (ob (NV w) (mC w) k' j' + δ') ↔
      j = j' ∧ k' = k + 1 ∧ ((dpp_onP (sy w k j) δ = true ∧ dpp_onP (sy w k' j') δ' = true) ∨
        (dpp_onN (sy w k j) δ = true ∧ dpp_onN (sy w k' j') δ' = true)) := by
  simp only [dpp_onP_iff, dpp_onN_iff]
  have g1 := dpp_ob_ge (NV w) (mC w) k j
  have g2 := dpp_ob_ge (NV w) (mC w) k' j'
  constructor
  · rintro (⟨j'', hj'', h | h⟩ | ⟨k'', hk'', j'', hj'', -, -, hu⟩)
    · rw [dpp_consec_route] at h
      rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨i, hi, h1, h2⟩ | ⟨-, -, h2⟩
      · omega
      · omega
      · rw [dpp_rP_eq, dpp_ob_inj hj hj'' hδ (dpp_dP_lt _)] at h1
        rw [dpp_rP_eq, dpp_ob_inj hj' hj'' hδ' (dpp_dP_lt _)] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · omega
    · rw [dpp_consec_route] at h
      rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨i, hi, h1, h2⟩ | ⟨-, -, h2⟩
      · omega
      · omega
      · rw [dpp_rN_eq, dpp_ob_inj hj hj'' hδ (dpp_dN_lt _)] at h1
        rw [dpp_rN_eq, dpp_ob_inj hj' hj'' hδ' (dpp_dN_lt _)] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · omega
    · omega
  · rintro ⟨rfl, rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine Or.inl ⟨j, hj, Or.inl ((dpp_consec_route _ _ _ _ _).2 (Or.inr (Or.inr (Or.inl
        ⟨k, hk', ?_, ?_⟩))))⟩
      · rw [dpp_rP_eq, h1]
      · rw [dpp_rP_eq, h2]
    · refine Or.inl ⟨j, hj, Or.inr ((dpp_consec_route _ _ _ _ _).2 (Or.inr (Or.inr (Or.inl
        ⟨k, hk', ?_, ?_⟩))))⟩
      · rw [dpp_rN_eq, h1]
      · rw [dpp_rN_eq, h2]

theorem dpp_E_CO {k b k' j' δ' : ℕ} (hk : k < mC w) (hb : b < 2) (hk' : k' < mC w)
    (hj' : j' < NV w) (hδ' : δ' < 3) :
    dEdge w (2 * NV w + 2 * k + b) (ob (NV w) (mC w) k' j' + δ') ↔
      k' = k ∧ δ' = 0 ∧ dpp_lit (sy w k' j') = true := by
  constructor
  · rintro (⟨j'', hj'', h | h⟩ | ⟨k'', hk'', j'', hj'', hl, hv, hu⟩)
    · rw [dpp_consec_route] at h
      rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨i, -, h1, -⟩ | ⟨-, h1, -⟩
      · omega
      · omega
      · have := dpp_rP_ge w j'' i; omega
      · have := dpp_rP_ge w j'' (mC w - 1); omega
    · rw [dpp_consec_route] at h
      rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨i, -, h1, -⟩ | ⟨-, h1, -⟩
      · omega
      · omega
      · have := dpp_rN_ge w j'' i; omega
      · have := dpp_rN_ge w j'' (mC w - 1); omega
    · rw [show ob (NV w) (mC w) k'' j'' = ob (NV w) (mC w) k'' j'' + 0 from rfl,
        dpp_ob_inj hj' hj'' hδ' (by omega)] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      refine ⟨by omega, rfl, ?_⟩
      simp [dpp_lit, hl]
  · rintro ⟨rfl, rfl, hl⟩
    refine Or.inr ⟨k', hk', j', hj', by simpa [dpp_lit] using hl, rfl, ?_⟩
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · left; rfl
    · right; rfl

end Exact

/-! ## The undirected adjacency -/

section Adj
variable (w : List SatSym)

theorem dpp_A_VV {j b j' b' : ℕ} (hj : j < NV w) (hb : b < 2) (hj' : j' < NV w) (hb' : b' < 2) :
    (dEdge w (2 * j + b) (2 * j' + b') ∨ dEdge w (2 * j' + b') (2 * j + b)) ↔
      mC w = 0 ∧ j = j' ∧ b ≠ b' := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    rcases (show b' = 0 ∨ b' = 1 by omega) with rfl | rfl
  · simp only [Nat.add_zero, ne_eq, not_true_eq_false, and_false, iff_false]
    rintro (h | h) <;> have := dpp_dE_cls w _ _ h <;> omega
  · simp only [Nat.add_zero, ne_eq, zero_ne_one, not_false_eq_true, and_true]
    constructor
    · rintro (h | h)
      · exact (dpp_E_ST w hj hj').1 h
      · have := dpp_dE_cls w _ _ h; omega
    · intro h; exact Or.inl ((dpp_E_ST w hj hj').2 h)
  · simp only [Nat.add_zero, ne_eq, one_ne_zero, not_false_eq_true, and_true]
    constructor
    · rintro (h | h)
      · have := dpp_dE_cls w _ _ h; omega
      · have := (dpp_E_ST w hj' hj).1 h; omega
    · intro h; exact Or.inr ((dpp_E_ST w hj' hj).2 ⟨h.1, h.2.symm⟩)
  · simp only [ne_eq, not_true_eq_false, and_false, iff_false]
    rintro (h | h) <;> have := dpp_dE_cls w _ _ h <;> omega

theorem dpp_A_VC {j b k' b' : ℕ} (hj : j < NV w) (hb : b < 2) (hk' : k' < mC w) (hb' : b' < 2) :
    ¬ (dEdge w (2 * j + b) (2 * NV w + 2 * k' + b') ∨
      dEdge w (2 * NV w + 2 * k' + b') (2 * j + b)) := by
  rintro (h | h) <;> have := dpp_dE_cls w _ _ h <;> omega

theorem dpp_A_CC {k b k' b' : ℕ} (hk : k < mC w) (hb : b < 2) (hk' : k' < mC w) (hb' : b' < 2) :
    ¬ (dEdge w (2 * NV w + 2 * k + b) (2 * NV w + 2 * k' + b') ∨
      dEdge w (2 * NV w + 2 * k' + b') (2 * NV w + 2 * k + b)) := by
  rintro (h | h) <;> have := dpp_dE_cls w _ _ h <;> omega

theorem dpp_A_SO {j k' j' δ' : ℕ} (hj : j < NV w) (hk' : k' < mC w) (hj' : j' < NV w)
    (hδ' : δ' < 3) :
    (dEdge w (2 * j) (ob (NV w) (mC w) k' j' + δ') ∨
      dEdge w (ob (NV w) (mC w) k' j' + δ') (2 * j)) ↔
      k' = 0 ∧ j' = j ∧ dpp_R1 (sy w k' j') δ' = true := by
  have g := dpp_ob_ge (NV w) (mC w) k' j'
  rw [← dpp_E_SO w hj hk' hj' hδ']
  constructor
  · rintro (h | h)
    · exact h
    · have := dpp_dE_cls w _ _ h; omega
  · exact Or.inl

theorem dpp_A_TO {j k' j' δ' : ℕ} (hj : j < NV w) (hk' : k' < mC w) (hj' : j' < NV w)
    (hδ' : δ' < 3) :
    (dEdge w (2 * j + 1) (ob (NV w) (mC w) k' j' + δ') ∨
      dEdge w (ob (NV w) (mC w) k' j' + δ') (2 * j + 1)) ↔
      k' + 1 = mC w ∧ j' = j ∧ dpp_R1 (sy w k' j') δ' = true := by
  have g := dpp_ob_ge (NV w) (mC w) k' j'
  have e := dpp_E_OT w hk' hj' hδ' hj
  constructor
  · rintro (h | h)
    · have := dpp_dE_cls w _ _ h; omega
    · obtain ⟨h1, h2, h3⟩ := e.1 h; exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact Or.inr (e.2 ⟨h2, h1, h3⟩)

theorem dpp_A_CO {k b k' j' δ' : ℕ} (hk : k < mC w) (hb : b < 2) (hk' : k' < mC w)
    (hj' : j' < NV w) (hδ' : δ' < 3) :
    (dEdge w (2 * NV w + 2 * k + b) (ob (NV w) (mC w) k' j' + δ') ∨
      dEdge w (ob (NV w) (mC w) k' j' + δ') (2 * NV w + 2 * k + b)) ↔
      k' = k ∧ δ' = 0 ∧ dpp_lit (sy w k' j') = true := by
  have g := dpp_ob_ge (NV w) (mC w) k' j'
  rw [← dpp_E_CO w hk hb hk' hj' hδ']
  constructor
  · rintro (h | h)
    · exact h
    · have := dpp_dE_cls w _ _ h; omega
  · exact Or.inl

theorem dpp_A_OO {k j δ k' j' δ' : ℕ} (hk : k < mC w) (hj : j < NV w) (hδ : δ < 3)
    (hk' : k' < mC w) (hj' : j' < NV w) (hδ' : δ' < 3) :
    (dEdge w (ob (NV w) (mC w) k j + δ) (ob (NV w) (mC w) k' j' + δ') ∨
      dEdge w (ob (NV w) (mC w) k' j' + δ') (ob (NV w) (mC w) k j + δ)) ↔
      j = j' ∧ (k' = k + 1 ∨ k = k' + 1) ∧
        ((dpp_onP (sy w k j) δ = true ∧ dpp_onP (sy w k' j') δ' = true) ∨
          (dpp_onN (sy w k j) δ = true ∧ dpp_onN (sy w k' j') δ' = true)) := by
  rw [dpp_E_OO w hk hj hδ hk' hj' hδ', dpp_E_OO w hk' hj' hδ' hk hj hδ]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, Or.inl h2, h3⟩
    · refine ⟨h1.symm, Or.inr h2, ?_⟩
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr ⟨b, a⟩
  · rintro ⟨h1, h2 | h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · refine Or.inr ⟨h1.symm, h2, ?_⟩
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr ⟨b, a⟩

end Adj

end Pnp.Karp.DisjPaths
