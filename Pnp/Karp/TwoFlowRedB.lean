import Pnp.Karp.TwoFlowRedA

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW: backward direction of the reduction from SAT

`tcr_bwd`: two flows satisfying the capacities and requirements give a satisfying assignment.
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham Pnp.Karp.MinEqDi

/-! ## Sums -/

theorem tcr_z_lt (w : List SatSym) {j p q : ℕ} (hj : j < NV w) (hp : p < 2)
    (hq : q ≤ 2 * mC w) : zV (NV w) (mC w) j p q < nT w := by
  rw [tcr_nT]; exact tcr_zV_lt hj hp hq

theorem tcr_sum_single {n a : ℕ} {F : ℕ → ℕ} (ha : a < n) (h : ∀ u < n, u ≠ a → F u = 0) :
    ∑ u ∈ Finset.range n, F u = F a :=
  Finset.sum_eq_single_of_mem a (Finset.mem_range.2 ha) fun u hu hne =>
    h u (Finset.mem_range.1 hu) hne

theorem tcr_sum_pair {n a b : ℕ} {F : ℕ → ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (h : ∀ u < n, u ≠ a → u ≠ b → F u = 0) : ∑ u ∈ Finset.range n, F u = F a + F b := by
  rw [← Finset.sum_subset (s₁ := {a, b}) (s₂ := Finset.range n) ?_ ?_, Finset.sum_pair hab]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  · intro x hx hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact h x (Finset.mem_range.1 hx) hn.1 hn.2

theorem tcr_sum_zero {n : ℕ} {F : ℕ → ℕ} (h : ∀ u < n, F u = 0) :
    ∑ u ∈ Finset.range n, F u = 0 :=
  Finset.sum_eq_zero fun u hu => h u (Finset.mem_range.1 hu)

theorem tcr_zero_of_sum {n : ℕ} {F : ℕ → ℕ} (hF : ∀ u, n ≤ u → F u = 0)
    (hs : ∑ u ∈ Finset.range n, F u = 0) (u : ℕ) : F u = 0 := by
  by_cases hu : u < n
  · exact Finset.sum_eq_zero_iff.1 hs u (Finset.mem_range.2 hu)
  · exact hF u (by omega)

theorem tcr_pos_of_sum {n : ℕ} {F : ℕ → ℕ} (hs : 1 ≤ ∑ u ∈ Finset.range n, F u) :
    ∃ u < n, F u ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [tcr_sum_zero hc] at hs
  omega

/-! ## Capacities -/

variable {w : List SatSym} {f g : ℕ → ℕ → ℕ}

theorem tcr_cap_f0 (hc : tcr_cap w f g) {u v : ℕ} (h : ¬ tcArc w u v) : f u v = 0 := by
  have := hc u v; rw [if_neg h] at this; omega

theorem tcr_cap_g0 (hc : tcr_cap w f g) {u v : ℕ} (h : ¬ tcArc w u v) : g u v = 0 := by
  have := hc u v; rw [if_neg h] at this; omega

theorem tcr_cap_fg (hc : tcr_cap w f g) (u v : ℕ) : f u v + g u v ≤ 1 := by
  have := hc u v; split_ifs at this <;> omega

theorem tcr_cap_g1 (hc : tcr_cap w f g) (u v : ℕ) : g u v ≤ 1 := by
  have := tcr_cap_fg hc u v; omega

theorem tcr_cap_far (hc : tcr_cap w f g) (u : ℕ) : ∀ v, nT w ≤ v → f u v = 0 :=
  fun v hv => tcr_cap_f0 hc fun h => by have := (tcr_arc_lt w h).2; omega

theorem tcr_cap_far' (hc : tcr_cap w f g) (v : ℕ) : ∀ u, nT w ≤ u → f u v = 0 :=
  fun u hu => tcr_cap_f0 hc fun h => by have := (tcr_arc_lt w h).1; omega

/-! ## Commodity 1 -/

theorem tcr_f_s2 (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) (v : ℕ) :
    f (NV w + 1) v = 0 := by
  have hin : inF (nT w) f (NV w + 1) = 0 :=
    tcr_sum_zero fun u _ => tcr_cap_f0 hc (tcr_in_s2 w u)
  have hcons := hf.1 (NV w + 1) (by rw [tcr_nT]; omega) (by omega) (by omega)
  rw [hin] at hcons
  exact tcr_zero_of_sum (F := fun v => f (NV w + 1) v) (tcr_cap_far hc _) hcons.symm v

theorem tcr_f_t2 (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) (u : ℕ) :
    f u (NV w + 2) = 0 := by
  have hout : outF (nT w) f (NV w + 2) = 0 :=
    tcr_sum_zero fun v _ => tcr_cap_f0 hc (tcr_out_t2 w v)
  have hcons := hf.1 (NV w + 2) (by rw [tcr_nT]; omega) (by omega) (by omega)
  rw [hout] at hcons
  exact tcr_zero_of_sum (F := fun u => f u (NV w + 2)) (tcr_cap_far' hc _) hcons u

theorem tcr_f_c (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) {k : ℕ}
    (hk : k < mC w) (u : ℕ) : f u (NV w + 3 + k) = 0 := by
  have hout : outF (nT w) f (NV w + 3 + k) = 0 := by
    refine tcr_sum_zero fun v _ => ?_
    by_cases h : tcArc w (NV w + 3 + k) v
    · rw [tcr_out_c w hk h]; exact tcr_f_t2 hc hf _
    · exact tcr_cap_f0 hc h
  have hcons := hf.1 (NV w + 3 + k) (by rw [tcr_nT]; omega) (by omega) (by omega)
  rw [hout] at hcons
  exact tcr_zero_of_sum (F := fun u => f u (NV w + 3 + k)) (tcr_cap_far' hc _) hcons u

theorem tcr_lane_cons (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) {j p q : ℕ}
    (hj : j < NV w) (hp : p < 2) (hq : q ≤ 2 * mC w) :
    f (if q = 0 then j else zV (NV w) (mC w) j p (q - 1)) (zV (NV w) (mC w) j p q) =
      f (zV (NV w) (mC w) j p q)
        (if q < 2 * mC w then zV (NV w) (mC w) j p (q + 1) else j + 1) := by
  have hz := tcr_z_lt w hj hp hq
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  have hcons := hf.1 _ hz (by omega) (by omega)
  have h1 : inF (nT w) f (zV (NV w) (mC w) j p q) =
      f (if q = 0 then j else zV (NV w) (mC w) j p (q - 1)) (zV (NV w) (mC w) j p q) := by
    refine tcr_sum_single ?_ fun u _ hne => ?_
    · split_ifs with h
      · rw [tcr_nT]; omega
      · exact tcr_z_lt w hj hp (by omega)
    · by_cases ha : tcArc w u (zV (NV w) (mC w) j p q)
      · rcases tcr_in_z w hp hq ha with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨rfl, -⟩
        · exact absurd (if_pos h0).symm hne
        · exact absurd (if_neg (by omega)).symm hne
        · exact tcr_f_s2 hc hf _
      · exact tcr_cap_f0 hc ha
  have h2 : outF (nT w) f (zV (NV w) (mC w) j p q) =
      f (zV (NV w) (mC w) j p q)
        (if q < 2 * mC w then zV (NV w) (mC w) j p (q + 1) else j + 1) := by
    refine tcr_sum_single ?_ fun v _ hne => ?_
    · split_ifs with h
      · exact tcr_z_lt w hj hp (by omega)
      · rw [tcr_nT]; omega
    · by_cases ha : tcArc w (zV (NV w) (mC w) j p q) v
      · rcases tcr_out_z w hp hq ha with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨k, hk, -, rfl, -⟩
        · exact absurd (if_pos h0).symm hne
        · exact absurd (if_neg (by omega)).symm hne
        · exact tcr_f_c hc hf hk _
      · exact tcr_cap_f0 hc ha
  rw [h1, h2] at hcons
  exact hcons

theorem tcr_lane (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) {j p : ℕ}
    (hj : j < NV w) (hp : p < 2) :
    (∀ q < 2 * mC w, f (zV (NV w) (mC w) j p q) (zV (NV w) (mC w) j p (q + 1)) =
      f j (zV (NV w) (mC w) j p 0)) ∧
    f (zV (NV w) (mC w) j p (2 * mC w)) (j + 1) = f j (zV (NV w) (mC w) j p 0) := by
  have hP : ∀ q ≤ 2 * mC w,
      f (if q = 0 then j else zV (NV w) (mC w) j p (q - 1)) (zV (NV w) (mC w) j p q) =
        f j (zV (NV w) (mC w) j p 0) := by
    intro q
    induction q with
    | zero => intro _; rw [if_pos rfl]
    | succ q ih =>
      intro hq
      have := tcr_lane_cons hc hf hj hp (q := q) (by omega)
      rw [if_pos (by omega : q < 2 * mC w)] at this
      rw [if_neg (by omega), Nat.add_sub_cancel, ← this, ih (by omega)]
  refine ⟨fun q hq => ?_, ?_⟩
  · have := hP (q + 1) (by omega)
    rwa [if_neg (by omega), Nat.add_sub_cancel] at this
  · have := tcr_lane_cons hc hf hj hp (q := 2 * mC w) le_rfl
    rw [if_neg (lt_irrefl _)] at this
    rw [← this, hP _ le_rfl]

/-- The flow of commodity 1 through the two lanes of variable `j`. -/
def tcr_S (w : List SatSym) (f : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  f j (zV (NV w) (mC w) j 0 0) + f j (zV (NV w) (mC w) j 1 0)

theorem tcr_ne01 (w : List SatSym) (j q : ℕ) (hq : q ≤ 2 * mC w) :
    zV (NV w) (mC w) j 0 q ≠ zV (NV w) (mC w) j 1 q := fun e => by
  have := (tcr_zV_inj (by omega) (by omega) hq hq e).2.1; omega

theorem tcr_inF_chain (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ NV w) : inF (nT w) f j = tcr_S w f (j - 1) := by
  unfold inF
  rw [tcr_sum_pair (tcr_z_lt w (j := j - 1) (p := 0) (by omega) (by omega) le_rfl)
    (tcr_z_lt w (j := j - 1) (p := 1) (by omega) (by omega) le_rfl) (tcr_ne01 w _ _ le_rfl)]
  · have e0 := (tcr_lane hc hf (j := j - 1) (by omega) (p := 0) (by omega)).2
    have e1 := (tcr_lane hc hf (j := j - 1) (by omega) (p := 1) (by omega)).2
    rw [Nat.sub_add_cancel h1] at e0 e1
    rw [e0, e1]; rfl
  · intro u _ h0 h1'
    by_cases ha : tcArc w u j
    · obtain ⟨-, p, hp, rfl⟩ := tcr_in_chain w hj ha
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1'
    · exact tcr_cap_f0 hc ha

theorem tcr_outF_chain (hc : tcr_cap w f g) {j : ℕ} (hj : j < NV w) :
    outF (nT w) f j = tcr_S w f j := by
  unfold outF
  rw [tcr_sum_pair (tcr_z_lt w hj (p := 0) (q := 0) (by omega) (by omega))
    (tcr_z_lt w hj (p := 1) (q := 0) (by omega) (by omega)) (tcr_ne01 w _ _ (by omega))]
  · rfl
  · intro v _ h0 h1'
    by_cases ha : tcArc w j v
    · obtain ⟨-, p, hp, rfl⟩ := tcr_out_chain w hj.le ha
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1'
    · exact tcr_cap_f0 hc ha

theorem tcr_S_pos (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1) {j : ℕ}
    (hj : j < NV w) : 1 ≤ tcr_S w f j := by
  have hL := tcr_NV_pos w
  have hout : outF (nT w) f (NV w) = 0 := by
    refine tcr_sum_zero fun v _ => ?_
    by_cases ha : tcArc w (NV w) v
    · exact absurd (tcr_out_chain w le_rfl ha).1 (lt_irrefl _)
    · exact tcr_cap_f0 hc ha
  have htop : 1 ≤ tcr_S w f (NV w - 1) := by
    have := hf.2
    rw [hout, tcr_inF_chain hc hf hL le_rfl] at this
    omega
  have key : ∀ d, d < NV w → 1 ≤ tcr_S w f (NV w - 1 - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using htop
    | succ d ih =>
      intro hd
      have h1 : 1 ≤ NV w - 1 - d := by omega
      have hcons := hf.1 (NV w - 1 - d) (by rw [tcr_nT]; omega) (by omega) (by omega)
      rw [tcr_inF_chain hc hf h1 (by omega), tcr_outF_chain hc (by omega)] at hcons
      rw [show NV w - 1 - (d + 1) = NV w - 1 - d - 1 by omega, hcons]
      exact ih (by omega)
  have := key (NV w - 1 - j) (by omega)
  rwa [show NV w - 1 - (NV w - 1 - j) = j by omega] at this

/-! ## Commodity 2 -/

theorem tcr_g_t2 (hc : tcr_cap w f g) (hg : FlowOK (nT w) g (NV w + 1) (NV w + 2) (mC w))
    {k : ℕ} (hk : k < mC w) : g (NV w + 3 + k) (NV w + 2) = 1 := by
  by_contra hne
  have hle := hg.2
  have hsub : inF (nT w) g (NV w + 2) =
      ∑ u ∈ Finset.Ico (NV w + 3) (NV w + 3 + mC w), g u (NV w + 2) := by
    unfold inF
    symm
    refine Finset.sum_subset (fun x hx => ?_) (fun x _ hn => ?_)
    · simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; rw [tcr_nT]; omega
    · by_cases ha : tcArc w x (NV w + 2)
      · obtain ⟨k', hk', rfl⟩ := tcr_in_t2 w ha
        exact absurd (by simp only [Finset.mem_Ico]; omega) hn
      · exact tcr_cap_g0 hc ha
  have hlt : ∑ u ∈ Finset.Ico (NV w + 3) (NV w + 3 + mC w), g u (NV w + 2) <
      ∑ u ∈ Finset.Ico (NV w + 3) (NV w + 3 + mC w), 1 :=
    Finset.sum_lt_sum (fun u _ => tcr_cap_g1 hc _ _)
      ⟨NV w + 3 + k, by simp only [Finset.mem_Ico]; omega, by
        have := tcr_cap_g1 hc (NV w + 3 + k) (NV w + 2); omega⟩
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hlt
  omega

theorem tcr_g_block (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1)
    (hg : FlowOK (nT w) g (NV w + 1) (NV w + 2) (mC w)) {k : ℕ} (hk : k < mC w) :
    ∃ j < NV w, ∃ p < 2, occ w k j p ∧ f j (zV (NV w) (mC w) j p 0) = 0 := by
  have hck : NV w + 3 + k < nT w := by rw [tcr_nT]; omega
  have c1 := hg.1 _ hck (by omega) (by omega)
  have o1 : 1 ≤ outF (nT w) g (NV w + 3 + k) := by
    rw [← tcr_g_t2 hc hg hk]
    exact Finset.single_le_sum (f := fun v => g (NV w + 3 + k) v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by rw [tcr_nT]; omega))
  rw [← c1] at o1
  obtain ⟨u, _, hne⟩ := tcr_pos_of_sum o1
  have ha : tcArc w u (NV w + 3 + k) := by
    by_contra ha; exact hne (tcr_cap_g0 hc ha)
  obtain ⟨j, hj, p, hp, ho, rfl⟩ := tcr_in_c w hk ha
  have hz := tcr_z_lt w hj hp (q := 2 * k + 1) (by omega)
  have hge := tcr_zV_ge (NV w) (mC w) j p (2 * k + 1)
  have c2 := hg.1 _ hz (by omega) (by omega)
  have o2 : 1 ≤ outF (nT w) g (zV (NV w) (mC w) j p (2 * k + 1)) :=
    le_trans (by omega)
      (Finset.single_le_sum (f := fun v => g (zV (NV w) (mC w) j p (2 * k + 1)) v)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hck))
  rw [← c2] at o2
  obtain ⟨u', _, hne'⟩ := tcr_pos_of_sum o2
  have ha' : tcArc w u' (zV (NV w) (mC w) j p (2 * k + 1)) := by
    by_contra ha'; exact hne' (tcr_cap_g0 hc ha')
  rcases tcr_in_z w hp (by omega) ha' with ⟨h0, -⟩ | ⟨-, rfl⟩ | ⟨-, k', -, h0, -⟩
  · omega
  · refine ⟨j, hj, p, hp, ho, ?_⟩
    have hfg := tcr_cap_fg hc (zV (NV w) (mC w) j p (2 * k + 1 - 1))
      (zV (NV w) (mC w) j p (2 * k + 1))
    have hf0 : f (zV (NV w) (mC w) j p (2 * k + 1 - 1)) (zV (NV w) (mC w) j p (2 * k + 1)) = 0 :=
      by omega
    rw [show 2 * k + 1 - 1 = 2 * k by omega] at hf0
    rw [← (tcr_lane hc hf hj hp).1 (2 * k) (by omega)]
    exact hf0
  · omega

/-! ## The assignment -/

theorem tcr_bwd (hc : tcr_cap w f g) (hf : FlowOK (nT w) f 0 (NV w) 1)
    (hg : FlowOK (nT w) g (NV w + 1) (NV w + 2) (mC w)) :
    ∃ a : ℕ → Bool, ∀ c ∈ clauses w, ClauseSat a c := by
  refine ⟨fun j => decide (f j (zV (NV w) (mC w) j 1 0) = 0), fun c hcl => ?_⟩
  obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.1 hcl
  have hk' : k < mC w := hk
  obtain ⟨j, hj, p, hp, ho, h0⟩ := tcr_g_block hc hf hg hk'
  have hcm : c = (clauses w).getD k [] := by
    rw [← hkc]; exact (List.getD_eq_getElem _ _ hk).symm
  subst hcm
  have hsy : ((clauses w).getD k []).getD j zero = sy w k j := rfl
  have hS := tcr_S_pos hc hf hj
  unfold tcr_S at hS
  refine ⟨j, ?_, ?_⟩
  · by_contra hge
    have : sy w k j = zero := by
      rw [← hsy]; exact List.getD_eq_default _ _ (by omega)
    rcases ho with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at this <;> exact absurd this (by decide)
  · rw [hsy]
    rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]; simp only [litTrue, decide_eq_false_iff_not]; omega
    · rw [h]; simp only [litTrue, decide_eq_true_eq]; exact h0

end Pnp.Karp.TwoFlow
