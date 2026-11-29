import Pnp.Karp.TwoFlowRedC

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW: forward direction of the reduction from SAT

`tcr_fwd`: a satisfying assignment gives two flows (indicators of `tcr_fA` and `tcr_gA`).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham Pnp.Karp.MinEqDi

/-! ## Sums of indicators -/

theorem tcr_inF_ind {n v c : ℕ} (R : ℕ → ℕ → Prop) [∀ u v, Decidable (R u v)] (hc : c < n)
    (hR : ∀ u, R u v → u = c) :
    inF n (fun u v => if R u v then 1 else 0) v = if R c v then 1 else 0 :=
  tcr_sum_single hc fun u _ hne => if_neg fun h => hne (hR u h)

theorem tcr_outF_ind {n v c : ℕ} (R : ℕ → ℕ → Prop) [∀ u v, Decidable (R u v)] (hc : c < n)
    (hR : ∀ u, R v u → u = c) :
    outF n (fun u v => if R u v then 1 else 0) v = if R v c then 1 else 0 :=
  tcr_sum_single hc fun u _ hne => if_neg fun h => hne (hR u h)

theorem tcr_inF_ind0 {n v : ℕ} (R : ℕ → ℕ → Prop) [∀ u v, Decidable (R u v)]
    (hR : ∀ u, ¬ R u v) : inF n (fun u v => if R u v then 1 else 0) v = 0 :=
  tcr_sum_zero fun u _ => if_neg (hR u)

theorem tcr_outF_ind0 {n v : ℕ} (R : ℕ → ℕ → Prop) [∀ u v, Decidable (R u v)]
    (hR : ∀ u, ¬ R v u) : outF n (fun u v => if R u v then 1 else 0) v = 0 :=
  tcr_sum_zero fun u _ => if_neg (hR u)

/-! ## Vertices -/

theorem tcr_classify (w : List SatSym) {v : ℕ} (hv : v < nT w) :
    v ≤ NV w ∨ v = NV w + 1 ∨ v = NV w + 2 ∨ (∃ k < mC w, v = NV w + 3 + k) ∨
      ∃ j < NV w, ∃ p < 2, ∃ q ≤ 2 * mC w, v = zV (NV w) (mC w) j p q := by
  rw [tcr_nT] at hv
  by_cases h : v < NV w + 3 + mC w
  · by_cases h1 : v ≤ NV w
    · exact Or.inl h1
    by_cases h2 : v = NV w + 1
    · exact Or.inr (Or.inl h2)
    by_cases h3 : v = NV w + 2
    · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v - (NV w + 3), by omega, by omega⟩)))
  · obtain ⟨x, rfl⟩ : ∃ x, v = NV w + 3 + mC w + x := ⟨v - (NV w + 3 + mC w), by omega⟩
    have hx : x < 2 * NV w * (2 * mC w + 1) := by omega
    have hi : x / (2 * mC w + 1) < 2 * NV w := (Nat.div_lt_iff_lt_mul (by omega)).2 hx
    have hm := Nat.mod_lt x (show 2 * mC w + 1 > 0 by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨x / (2 * mC w + 1) / 2, by omega,
      x / (2 * mC w + 1) % 2, by omega, x % (2 * mC w + 1), by omega, ?_⟩)))
    unfold zV
    have h1 := Nat.div_add_mod (x / (2 * mC w + 1)) 2
    have h2 := Nat.div_add_mod' x (2 * mC w + 1)
    rw [h1]
    omega

/-! ## The two flows -/

section Fwd

variable {w : List SatSym} {a : ℕ → Bool} {J : ℕ → ℕ}

open Classical in
theorem tcr_flow_f :
    FlowOK (nT w) (fun u v => if tcr_fA w a u v then 1 else 0) 0 (NV w) 1 := by
  have hL := tcr_NV_pos w
  refine ⟨fun v hv h0 hvL => ?_, ?_⟩
  · rcases tcr_classify w hv with h | rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, p, hp, q, hq, rfl⟩
    · rw [tcr_inF_ind _ (tcr_z_lt w (j := v - 1) (by omega) (tcr_P_lt a _) le_rfl)
          (fun u hu => tcr_fA_in_chain h hu),
        tcr_outF_ind _ (tcr_z_lt w (j := v) (by omega) (tcr_P_lt a _) (Nat.zero_le _))
          (fun u hu => tcr_fA_out_chain h hu),
        if_pos (tcr_fA_chain_in (by omega) h), if_pos (tcr_fA_chain_out (by omega))]
    · rw [tcr_inF_ind0 _ (fun u hu => by have := (tcr_fA_range hu).2; omega),
        tcr_outF_ind0 _ (fun u hu => by have := (tcr_fA_range hu).1; omega)]
    · rw [tcr_inF_ind0 _ (fun u hu => by have := (tcr_fA_range hu).2; omega),
        tcr_outF_ind0 _ (fun u hu => by have := (tcr_fA_range hu).1; omega)]
    · rw [tcr_inF_ind0 _ (fun u hu => by have := (tcr_fA_range hu).2; omega),
        tcr_outF_ind0 _ (fun u hu => by have := (tcr_fA_range hu).1; omega)]
    · by_cases hpj : p = tcr_P a j
      · subst hpj
        have c1 : (if q = 0 then j else zV (NV w) (mC w) j (tcr_P a j) (q - 1)) < nT w := by
          split_ifs
          · rw [tcr_nT]; omega
          · exact tcr_z_lt w hj (tcr_P_lt a j) (by omega)
        have c2 : (if q < 2 * mC w then zV (NV w) (mC w) j (tcr_P a j) (q + 1) else j + 1) <
            nT w := by
          split_ifs
          · exact tcr_z_lt w hj (tcr_P_lt a j) (by omega)
          · rw [tcr_nT]; omega
        rw [tcr_inF_ind _ c1 (fun u hu => tcr_fA_in_z hp hq hu),
          tcr_outF_ind _ c2 (fun u hu => tcr_fA_out_z hp hq hu),
          if_pos (tcr_fA_lane_in hj hq), if_pos (tcr_fA_lane_out hj hq)]
      · rw [tcr_inF_ind0 _ (fun u hu => hpj (tcr_fA_dst_z hp hq hu)),
          tcr_outF_ind0 _ (fun u hu => hpj (tcr_fA_src_z hp hq hu))]
  · rw [tcr_outF_ind0 _ (fun u hu => tcr_fA_from_L u hu),
      tcr_inF_ind _ (tcr_z_lt w (j := NV w - 1) (by omega) (tcr_P_lt a _) le_rfl)
        (fun u hu => tcr_fA_in_chain le_rfl hu), if_pos (tcr_fA_chain_in hL le_rfl)]

open Classical in
theorem tcr_flow_g (hJ : ∀ k < mC w, J k < NV w ∧ occ w k (J k) (tcr_Q a J k)) :
    FlowOK (nT w) (fun u v => if tcr_gA w a J u v then 1 else 0) (NV w + 1) (NV w + 2)
      (mC w) := by
  refine ⟨fun v hv h1 h2 => ?_, ?_⟩
  · rcases tcr_classify w hv with h | rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, p, hp, q, hq, rfl⟩
    · rw [tcr_inF_ind0 _ (fun u hu => by have := (tcr_gA_range hu).2.2; omega),
        tcr_outF_ind0 _ (fun u hu => by have := (tcr_gA_range hu).1; omega)]
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rw [tcr_inF_ind _ (tcr_z_lt w (hJ k hk).1 (tcr_Q_lt a J k) (q := 2 * k + 1) (by omega))
          (fun u hu => tcr_gA_in_c hk hu),
        tcr_outF_ind _ (show NV w + 2 < nT w by rw [tcr_nT]; omega)
          (fun u hu => tcr_out_c w hk (tcr_gA_arc hJ hu)),
        if_pos (tcr_gA_c_in hk), if_pos (tcr_gA_c_out hk)]
    · by_cases hcd : tcr_cond w a J j p q
      · have hk := hcd.1
        have c1 : (if q % 2 = 0 then NV w + 1 else zV (NV w) (mC w) j p (q - 1)) < nT w := by
          split_ifs
          · rw [tcr_nT]; omega
          · exact tcr_z_lt w hj hp (by omega)
        have c2 : (if q % 2 = 0 then zV (NV w) (mC w) j p (q + 1) else NV w + 3 + q / 2) <
            nT w := by
          split_ifs
          · exact tcr_z_lt w hj hp (by omega)
          · rw [tcr_nT]; omega
        rw [tcr_inF_ind _ c1 (fun u hu => (tcr_gA_in_z hp hq hu).1),
          tcr_outF_ind _ c2 (fun u hu => (tcr_gA_out_z hp hq hu).1),
          if_pos (tcr_gA_z_in hcd), if_pos (tcr_gA_z_out hcd)]
      · rw [tcr_inF_ind0 _ (fun u hu => hcd (tcr_gA_in_z hp hq hu).2),
          tcr_outF_ind0 _ (fun u hu => hcd (tcr_gA_out_z hp hq hu).2)]
  · rw [tcr_outF_ind0 _ (fun u hu => (tcr_gA_range hu).2.1 rfl), zero_add]
    unfold inF
    calc mC w = ∑ u ∈ Finset.Ico (NV w + 3) (NV w + 3 + mC w), 1 := by simp
      _ = ∑ u ∈ Finset.Ico (NV w + 3) (NV w + 3 + mC w),
          (if tcr_gA w a J u (NV w + 2) then 1 else 0) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Finset.mem_Ico] at hu
        obtain ⟨k, rfl⟩ : ∃ k, u = NV w + 3 + k := ⟨u - (NV w + 3), by omega⟩
        rw [if_pos (tcr_gA_c_out (by omega))]
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun x hx => by
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; rw [tcr_nT]; omega)

open Classical in
theorem tcr_flow_cap (hJ : ∀ k < mC w, J k < NV w ∧ occ w k (J k) (tcr_Q a J k)) :
    tcr_cap w (fun u v => if tcr_fA w a u v then 1 else 0)
      (fun u v => if tcr_gA w a J u v then 1 else 0) := by
  intro u v
  beta_reduce
  by_cases hf : tcr_fA w a u v
  · rw [if_pos hf, if_neg (fun hg => tcr_fg_disj hf hg), if_pos (tcr_fA_arc hf)]
  · rw [if_neg hf, zero_add]
    by_cases hg : tcr_gA w a J u v
    · rw [if_pos hg, if_pos (tcr_gA_arc hJ hg)]
    · rw [if_neg hg]; exact Nat.zero_le _

end Fwd

theorem tcr_occ_of (a : ℕ → Bool) (w : List SatSym) (k j : ℕ) (hl : litTrue a j (sy w k j)) :
    occ w k j (1 - tcr_P a j) := by
  unfold occ tcr_P
  cases hs : sy w k j <;> rw [hs] at hl <;> simp only [litTrue] at hl <;> simp [hl]

theorem tcr_fwd (w : List SatSym) (a : ℕ → Bool) (ha : ∀ c ∈ clauses w, ClauseSat a c) :
    TCLang (tcI w) := by
  have hex : ∀ k, ∃ j, k < mC w → j < NV w ∧ occ w k j (1 - tcr_P a j) := by
    intro k
    by_cases hk : k < mC w
    · have hc : (clauses w).getD k [] ∈ clauses w := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
      obtain ⟨j, hj, hl⟩ := ha _ hc
      have := Pnp.Karp.DisjPaths.dpr_clause_lt w hc
      exact ⟨j, fun _ => ⟨by omega, tcr_occ_of a w k j hl⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose J hJ using hex
  have hJ' : ∀ k < mC w, J k < NV w ∧ occ w k (J k) (tcr_Q a J k) := fun k hk => hJ k hk
  classical
  exact (tcr_lang w).2 ⟨_, _, tcr_flow_cap hJ', tcr_flow_f, tcr_flow_g hJ'⟩

end Pnp.Karp.TwoFlow
