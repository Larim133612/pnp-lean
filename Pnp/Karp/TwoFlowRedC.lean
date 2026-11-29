import Pnp.Karp.TwoFlowRedB

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW: the arcs of the two flows of the forward direction

For an assignment `a`, commodity 1 uses the lane `tcr_P a j` of every variable `j` (`tcr_fA`);
commodity 2 sends, for every clause `k`, one unit through the occurrence arc of a true literal
`J k` on lane `tcr_Q a J k = 1 - tcr_P a (J k)` (`tcr_gA`).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham Pnp.Karp.MinEqDi

/-- The lane used by commodity 1 for the variable `j`. -/
def tcr_P (a : ℕ → Bool) (j : ℕ) : ℕ := if a j then 0 else 1

theorem tcr_P_lt (a : ℕ → Bool) (j : ℕ) : tcr_P a j < 2 := by unfold tcr_P; split_ifs <;> omega

/-- The arcs of commodity 1. -/
def tcr_fA (w : List SatSym) (a : ℕ → Bool) (u v : ℕ) : Prop :=
  (∃ j < NV w, u = j ∧ v = zV (NV w) (mC w) j (tcr_P a j) 0) ∨
  (∃ j < NV w, ∃ q < 2 * mC w, u = zV (NV w) (mC w) j (tcr_P a j) q ∧
    v = zV (NV w) (mC w) j (tcr_P a j) (q + 1)) ∨
  (∃ j < NV w, u = zV (NV w) (mC w) j (tcr_P a j) (2 * mC w) ∧ v = j + 1)

/-- The lane used by commodity 2 for the clause `k`. -/
def tcr_Q (a : ℕ → Bool) (J : ℕ → ℕ) (k : ℕ) : ℕ := 1 - tcr_P a (J k)

theorem tcr_Q_lt (a : ℕ → Bool) (J : ℕ → ℕ) (k : ℕ) : tcr_Q a J k < 2 := by
  unfold tcr_Q; omega

theorem tcr_Q_ne (a : ℕ → Bool) (J : ℕ → ℕ) (k : ℕ) : tcr_Q a J k ≠ tcr_P a (J k) := by
  unfold tcr_Q; have := tcr_P_lt a (J k); omega

/-- The arcs of commodity 2. -/
def tcr_gA (w : List SatSym) (a : ℕ → Bool) (J : ℕ → ℕ) (u v : ℕ) : Prop :=
  ∃ k < mC w, (u = NV w + 1 ∧ v = zV (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k)) ∨
    (u = zV (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k) ∧
      v = zV (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k + 1)) ∨
    (u = zV (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k + 1) ∧ v = NV w + 3 + k) ∨
    (u = NV w + 3 + k ∧ v = NV w + 2)

/-! ## Commodity 1 -/

section F

variable {w : List SatSym} {a : ℕ → Bool}

theorem tcr_fA_arc {u v : ℕ} (h : tcr_fA w a u v) : tcArc w u v := by
  simp only [tcArc]
  rcases h with ⟨j, hj, h1, rfl⟩ | ⟨j, hj, q, hq, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · exact Or.inl ⟨j, hj, _, tcr_P_lt a j, h1, rfl⟩
  · exact Or.inr (Or.inl ⟨j, hj, _, tcr_P_lt a j, q, hq, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, _, tcr_P_lt a j, rfl, rfl⟩))

theorem tcr_fA_range {u v : ℕ} (h : tcr_fA w a u v) :
    (u < NV w + 1 ∨ NV w + 3 + mC w ≤ u) ∧ (v < NV w + 1 ∨ NV w + 3 + mC w ≤ v) := by
  rcases h with ⟨j, hj, h1, h2⟩ | ⟨j, hj, q, hq, h1, h2⟩ | ⟨j, hj, h1, h2⟩ <;> rw [h1, h2]
  · have := tcr_zV_ge (NV w) (mC w) j (tcr_P a j) 0; omega
  · have := tcr_zV_ge (NV w) (mC w) j (tcr_P a j) q
    have := tcr_zV_ge (NV w) (mC w) j (tcr_P a j) (q + 1); omega
  · have := tcr_zV_ge (NV w) (mC w) j (tcr_P a j) (2 * mC w); omega

theorem tcr_fA_src_z {j p q v : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcr_fA w a (zV (NV w) (mC w) j p q) v) : p = tcr_P a j := by
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  rcases h with ⟨j', hj', e, -⟩ | ⟨j', hj', q', hq', e, -⟩ | ⟨j', hj', e, -⟩
  · omega
  · obtain ⟨h1, h2, -⟩ := tcr_zV_inj hp (tcr_P_lt a j') hq (by omega) e
    rw [h1]; exact h2
  · obtain ⟨h1, h2, -⟩ := tcr_zV_inj hp (tcr_P_lt a j') hq le_rfl e
    rw [h1]; exact h2

theorem tcr_fA_dst_z {j p q u : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcr_fA w a u (zV (NV w) (mC w) j p q)) : p = tcr_P a j := by
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  rcases h with ⟨j', hj', -, e⟩ | ⟨j', hj', q', hq', -, e⟩ | ⟨j', hj', -, e⟩
  · obtain ⟨h1, h2, -⟩ := tcr_zV_inj hp (tcr_P_lt a j') hq (by omega) e
    rw [h1]; exact h2
  · obtain ⟨h1, h2, -⟩ := tcr_zV_inj hp (tcr_P_lt a j') hq (by omega) e
    rw [h1]; exact h2
  · omega

theorem tcr_fA_from_L (v : ℕ) : ¬ tcr_fA w a (NV w) v := by
  intro h
  rcases h with ⟨j', hj', e, -⟩ | ⟨j', hj', q', hq', e, -⟩ | ⟨j', hj', e, -⟩
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' (tcr_P a j') q'; omega
  · have := tcr_zV_ge (NV w) (mC w) j' (tcr_P a j') (2 * mC w); omega

theorem tcr_fA_lane_in {j q : ℕ} (hj : j < NV w) (hq : q ≤ 2 * mC w) :
    tcr_fA w a (if q = 0 then j else zV (NV w) (mC w) j (tcr_P a j) (q - 1))
      (zV (NV w) (mC w) j (tcr_P a j) q) := by
  cases q with
  | zero => rw [if_pos rfl]; exact Or.inl ⟨j, hj, rfl, rfl⟩
  | succ q =>
    rw [if_neg (by omega), Nat.add_sub_cancel]
    exact Or.inr (Or.inl ⟨j, hj, q, by omega, rfl, rfl⟩)

theorem tcr_fA_lane_out {j q : ℕ} (hj : j < NV w) (hq : q ≤ 2 * mC w) :
    tcr_fA w a (zV (NV w) (mC w) j (tcr_P a j) q)
      (if q < 2 * mC w then zV (NV w) (mC w) j (tcr_P a j) (q + 1) else j + 1) := by
  split_ifs with h
  · exact Or.inr (Or.inl ⟨j, hj, q, h, rfl, rfl⟩)
  · obtain rfl : q = 2 * mC w := by omega
    exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)

theorem tcr_fA_chain_in {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ NV w) :
    tcr_fA w a (zV (NV w) (mC w) (j - 1) (tcr_P a (j - 1)) (2 * mC w)) j :=
  Or.inr (Or.inr ⟨j - 1, by omega, rfl, by omega⟩)

theorem tcr_fA_chain_out {j : ℕ} (hj : j < NV w) :
    tcr_fA w a j (zV (NV w) (mC w) j (tcr_P a j) 0) :=
  Or.inl ⟨j, hj, rfl, rfl⟩

theorem tcr_fA_in_z {j p q u : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcr_fA w a u (zV (NV w) (mC w) j p q)) :
    u = if q = 0 then j else zV (NV w) (mC w) j p (q - 1) := by
  rcases tcr_in_z w hp hq (tcr_fA_arc h) with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨rfl, -⟩
  · rw [if_pos h0]
  · rw [if_neg (by omega)]
  · have := (tcr_fA_range h).1; omega

theorem tcr_fA_out_z {j p q v : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcr_fA w a (zV (NV w) (mC w) j p q) v) :
    v = if q < 2 * mC w then zV (NV w) (mC w) j p (q + 1) else j + 1 := by
  rcases tcr_out_z w hp hq (tcr_fA_arc h) with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨k, hk, -, rfl, -⟩
  · rw [if_pos h0]
  · rw [if_neg (by omega)]
  · have := (tcr_fA_range h).2; omega

theorem tcr_fA_in_chain {j u : ℕ} (hj : j ≤ NV w) (h : tcr_fA w a u j) :
    u = zV (NV w) (mC w) (j - 1) (tcr_P a (j - 1)) (2 * mC w) := by
  obtain ⟨-, p, hp, rfl⟩ := tcr_in_chain w hj (tcr_fA_arc h)
  rw [← tcr_fA_src_z hp le_rfl h]

theorem tcr_fA_out_chain {j v : ℕ} (hj : j ≤ NV w) (h : tcr_fA w a j v) :
    v = zV (NV w) (mC w) j (tcr_P a j) 0 := by
  obtain ⟨-, p, hp, rfl⟩ := tcr_out_chain w hj (tcr_fA_arc h)
  rw [← tcr_fA_dst_z hp (by omega) h]

end F

/-! ## Commodity 2 -/

section G

variable {w : List SatSym} {a : ℕ → Bool} {J : ℕ → ℕ}

theorem tcr_gA_arc (hJ : ∀ k < mC w, J k < NV w ∧ occ w k (J k) (tcr_Q a J k)) {u v : ℕ}
    (h : tcr_gA w a J u v) : tcArc w u v := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨hJk, ho⟩ := hJ k hk
  simp only [tcArc]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, J k, hJk, _, tcr_Q_lt a J k, ho, rfl, rfl⟩)))
  · exact Or.inr (Or.inl ⟨J k, hJk, _, tcr_Q_lt a J k, 2 * k, by omega, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, hk, J k, hJk, _, tcr_Q_lt a J k, ho, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl, rfl⟩))))

theorem tcr_gA_range {u v : ℕ} (h : tcr_gA w a J u v) :
    NV w + 1 ≤ u ∧ u ≠ NV w + 2 ∧ NV w + 2 ≤ v := by
  obtain ⟨k, hk, h⟩ := h
  have h0 := tcr_zV_ge (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k)
  have h1 := tcr_zV_ge (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k + 1)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem tcr_gA_in_c {k u : ℕ} (hk : k < mC w) (h : tcr_gA w a J u (NV w + 3 + k)) :
    u = zV (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k + 1) := by
  obtain ⟨k', hk', h⟩ := h
  have h0 := tcr_zV_ge (NV w) (mC w) (J k') (tcr_Q a J k') (2 * k')
  have h1 := tcr_zV_ge (NV w) (mC w) (J k') (tcr_Q a J k') (2 * k' + 1)
  rcases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩
  · omega
  · omega
  · obtain rfl : k' = k := by omega
    rfl
  · omega

theorem tcr_gA_c_in {k : ℕ} (hk : k < mC w) :
    tcr_gA w a J (zV (NV w) (mC w) (J k) (tcr_Q a J k) (2 * k + 1)) (NV w + 3 + k) :=
  ⟨k, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem tcr_gA_c_out {k : ℕ} (hk : k < mC w) : tcr_gA w a J (NV w + 3 + k) (NV w + 2) :=
  ⟨k, hk, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- Lane vertex `(j, p, q)` lies on the path of clause `q / 2`. -/
def tcr_cond (w : List SatSym) (a : ℕ → Bool) (J : ℕ → ℕ) (j p q : ℕ) : Prop :=
  q / 2 < mC w ∧ J (q / 2) = j ∧ tcr_Q a J (q / 2) = p

theorem tcr_gA_in_z {j p q u : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcr_gA w a J u (zV (NV w) (mC w) j p q)) :
    u = (if q % 2 = 0 then NV w + 1 else zV (NV w) (mC w) j p (q - 1)) ∧
      tcr_cond w a J j p q := by
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  obtain ⟨k, hk, h⟩ := h
  rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp (tcr_Q_lt a J k) hq (by omega) e
    subst h1 h2 h3
    rw [if_pos (by omega)]
    have : 2 * k / 2 = k := by omega
    exact ⟨rfl, by rw [this]; exact hk, by rw [this], by rw [this]⟩
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp (tcr_Q_lt a J k) hq (by omega) e
    subst h1 h2 h3
    rw [if_neg (by omega), Nat.add_sub_cancel]
    have : (2 * k + 1) / 2 = k := by omega
    exact ⟨rfl, by rw [this]; exact hk, by rw [this], by rw [this]⟩
  · omega
  · omega

theorem tcr_gA_out_z {j p q v : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcr_gA w a J (zV (NV w) (mC w) j p q) v) :
    v = (if q % 2 = 0 then zV (NV w) (mC w) j p (q + 1) else NV w + 3 + q / 2) ∧
      tcr_cond w a J j p q := by
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  obtain ⟨k, hk, h⟩ := h
  rcases h with ⟨e, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, -⟩
  · omega
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp (tcr_Q_lt a J k) hq (by omega) e
    subst h1 h2 h3
    rw [if_pos (by omega)]
    have : 2 * k / 2 = k := by omega
    exact ⟨rfl, by rw [this]; exact hk, by rw [this], by rw [this]⟩
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp (tcr_Q_lt a J k) hq (by omega) e
    subst h1 h2 h3
    have : (2 * k + 1) / 2 = k := by omega
    rw [if_neg (by omega), this]
    exact ⟨rfl, by rw [this]; exact hk, by rw [this], by rw [this]⟩
  · omega

theorem tcr_gA_z_in {j p q : ℕ} (hc : tcr_cond w a J j p q) :
    tcr_gA w a J (if q % 2 = 0 then NV w + 1 else zV (NV w) (mC w) j p (q - 1))
      (zV (NV w) (mC w) j p q) := by
  obtain ⟨hk, rfl, rfl⟩ := hc
  split_ifs with h2
  · refine ⟨q / 2, hk, Or.inl ⟨rfl, ?_⟩⟩
    rw [show 2 * (q / 2) = q by omega]
  · refine ⟨q / 2, hk, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · rw [show 2 * (q / 2) = q - 1 by omega]
    · rw [show 2 * (q / 2) + 1 = q by omega]

theorem tcr_gA_z_out {j p q : ℕ} (hc : tcr_cond w a J j p q) :
    tcr_gA w a J (zV (NV w) (mC w) j p q)
      (if q % 2 = 0 then zV (NV w) (mC w) j p (q + 1) else NV w + 3 + q / 2) := by
  obtain ⟨hk, rfl, rfl⟩ := hc
  split_ifs with h2
  · refine ⟨q / 2, hk, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · rw [show 2 * (q / 2) = q by omega]
    · rw [show 2 * (q / 2) + 1 = q + 1 by omega]
  · refine ⟨q / 2, hk, Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩))⟩
    rw [show 2 * (q / 2) + 1 = q by omega]

theorem tcr_fg_disj {u v : ℕ}
    (hf : tcr_fA w a u v) (hg : tcr_gA w a J u v) : False := by
  obtain ⟨k, hk, hg⟩ := hg
  have hr := tcr_fA_range hf
  rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩
  · omega
  · exact tcr_Q_ne a J k (tcr_fA_src_z (tcr_Q_lt a J k) (by omega) hf)
  · omega
  · omega

end G

end Pnp.Karp.TwoFlow
