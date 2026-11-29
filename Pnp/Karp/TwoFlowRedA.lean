import Pnp.Karp.TwoFlow
import Pnp.Karp.DisjPathsRed

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW: arithmetic of the vertices, neighbourhoods, encoding

Helper lemmas for `sat_iff_tc` (`Pnp/Karp/TwoFlowRed.lean`).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham Pnp.Karp.MinEqDi

/-! ## Arithmetic of the lane vertices -/

theorem tcr_zV_ge (L M j p q : ℕ) : L + 3 + M ≤ zV L M j p q := by unfold zV; omega

theorem tcr_zV_inj {L M j p q j' p' q' : ℕ} (hp : p < 2) (hp' : p' < 2) (hq : q ≤ 2 * M)
    (hq' : q' ≤ 2 * M) (h : zV L M j p q = zV L M j' p' q') : j = j' ∧ p = p' ∧ q = q' := by
  unfold zV at h
  have h1 : (2 * j + p) * (2 * M + 1) + q = (2 * j' + p') * (2 * M + 1) + q' := by omega
  have key : 2 * j + p = 2 * j' + p' := by
    rcases lt_trichotomy (2 * j + p) (2 * j' + p') with hk | hk | hk
    · have := Nat.mul_le_mul_right (2 * M + 1) (show 2 * j + p + 1 ≤ 2 * j' + p' by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    · exact hk
    · have := Nat.mul_le_mul_right (2 * M + 1) (show 2 * j' + p' + 1 ≤ 2 * j + p by omega)
      rw [Nat.add_mul, one_mul] at this; omega
  rw [key] at h1
  refine ⟨by omega, by omega, by omega⟩

theorem tcr_zV_lt {L M j p q : ℕ} (hj : j < L) (hp : p < 2) (hq : q ≤ 2 * M) :
    zV L M j p q < L + 3 + M + 2 * L * (2 * M + 1) := by
  unfold zV
  have := Nat.mul_le_mul_right (2 * M + 1) (show 2 * j + p + 1 ≤ 2 * L by omega)
  rw [Nat.add_mul, one_mul] at this; omega

theorem tcr_nT (w : List SatSym) : nT w = NV w + 3 + mC w + 2 * NV w * (2 * mC w + 1) := rfl

theorem tcr_NV_pos (w : List SatSym) : 1 ≤ NV w := by unfold NV; omega

theorem tcr_arc_lt (w : List SatSym) {u v : ℕ} (h : tcArc w u v) : u < nT w ∧ v < nT w := by
  rw [tcr_nT]
  simp only [tcArc] at h
  rcases h with ⟨j, hj, p, hp, rfl, rfl⟩ | ⟨j, hj, p, hp, q, hq, rfl, rfl⟩ |
    ⟨j, hj, p, hp, rfl, rfl⟩ | ⟨k, hk, j, hj, p, hp, -, rfl, rfl⟩ |
    ⟨k, hk, j, hj, p, hp, -, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
  · exact ⟨by omega, tcr_zV_lt hj hp (by omega)⟩
  · exact ⟨tcr_zV_lt hj hp (by omega), tcr_zV_lt hj hp (by omega)⟩
  · exact ⟨tcr_zV_lt hj hp (by omega), by omega⟩
  · exact ⟨by omega, tcr_zV_lt hj hp (by omega)⟩
  · exact ⟨tcr_zV_lt hj hp (by omega), by omega⟩
  · exact ⟨by omega, by omega⟩

/-! ## Neighbourhoods -/

theorem tcr_in_z (w : List SatSym) {u j p q : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcArc w u (zV (NV w) (mC w) j p q)) :
    (q = 0 ∧ u = j) ∨ (0 < q ∧ u = zV (NV w) (mC w) j p (q - 1)) ∨
      (u = NV w + 1 ∧ ∃ k < mC w, q = 2 * k ∧ occ w k j p) := by
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', rfl, e⟩ | ⟨j', hj', p', hp', q', hq', rfl, e⟩ |
    ⟨j', hj', p', hp', -, e⟩ | ⟨k, hk, j', hj', p', hp', ho, rfl, e⟩ |
    ⟨k, hk, j', hj', p', hp', -, -, e⟩ | ⟨k, hk, -, e⟩
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp hp' hq (by omega) e
    exact Or.inl ⟨h3, h1.symm⟩
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp hp' hq (by omega) e
    subst h1 h2 h3
    exact Or.inr (Or.inl ⟨by omega, by simp⟩)
  · omega
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp hp' hq (by omega) e
    subst h1 h2
    exact Or.inr (Or.inr ⟨rfl, k, hk, h3, ho⟩)
  · omega
  · omega

theorem tcr_out_z (w : List SatSym) {v j p q : ℕ} (hp : p < 2) (hq : q ≤ 2 * mC w)
    (h : tcArc w (zV (NV w) (mC w) j p q) v) :
    (q < 2 * mC w ∧ v = zV (NV w) (mC w) j p (q + 1)) ∨ (q = 2 * mC w ∧ v = j + 1) ∨
      (∃ k < mC w, q = 2 * k + 1 ∧ v = NV w + 3 + k ∧ occ w k j p) := by
  have hge := tcr_zV_ge (NV w) (mC w) j p q
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', e, -⟩ | ⟨j', hj', p', hp', q', hq', e, rfl⟩ |
    ⟨j', hj', p', hp', e, rfl⟩ | ⟨k, hk, j', hj', p', hp', -, e, -⟩ |
    ⟨k, hk, j', hj', p', hp', ho, e, rfl⟩ | ⟨k, hk, e, -⟩
  · omega
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp hp' hq (by omega) e
    subst h1 h2 h3
    exact Or.inl ⟨hq', rfl⟩
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp hp' hq (by omega) e
    subst h1 h2
    exact Or.inr (Or.inl ⟨h3, rfl⟩)
  · omega
  · obtain ⟨h1, h2, h3⟩ := tcr_zV_inj hp hp' hq (by omega) e
    subst h1 h2
    exact Or.inr (Or.inr ⟨k, hk, h3, rfl, ho⟩)
  · omega

theorem tcr_in_chain (w : List SatSym) {u j : ℕ} (hj : j ≤ NV w) (h : tcArc w u j) :
    0 < j ∧ ∃ p < 2, u = zV (NV w) (mC w) (j - 1) p (2 * mC w) := by
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', -, e⟩ | ⟨j', hj', p', hp', q', hq', -, e⟩ |
    ⟨j', hj', p', hp', rfl, e⟩ | ⟨k, hk, j', hj', p', hp', -, -, e⟩ |
    ⟨k, hk, j', hj', p', hp', -, -, e⟩ | ⟨k, hk, -, e⟩
  · have := tcr_zV_ge (NV w) (mC w) j' p' 0; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (q' + 1); omega
  · subst e; exact ⟨by omega, p', hp', by simp⟩
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k); omega
  · omega
  · omega

theorem tcr_out_chain (w : List SatSym) {v j : ℕ} (hj : j ≤ NV w) (h : tcArc w j v) :
    j < NV w ∧ ∃ p < 2, v = zV (NV w) (mC w) j p 0 := by
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', rfl, rfl⟩ | ⟨j', hj', p', hp', q', hq', e, -⟩ |
    ⟨j', hj', p', hp', e, -⟩ | ⟨k, hk, j', hj', p', hp', -, e, -⟩ |
    ⟨k, hk, j', hj', p', hp', -, e, -⟩ | ⟨k, hk, e, -⟩
  · exact ⟨hj', p', hp', rfl⟩
  · have := tcr_zV_ge (NV w) (mC w) j' p' q'; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * mC w); omega
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k + 1); omega
  · omega

theorem tcr_in_s2 (w : List SatSym) (u : ℕ) : ¬ tcArc w u (NV w + 1) := by
  intro h
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', -, e⟩ | ⟨j', hj', p', hp', q', hq', -, e⟩ |
    ⟨j', hj', p', hp', -, e⟩ | ⟨k, hk, j', hj', p', hp', -, -, e⟩ |
    ⟨k, hk, j', hj', p', hp', -, -, e⟩ | ⟨k, hk, -, e⟩
  · have := tcr_zV_ge (NV w) (mC w) j' p' 0; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (q' + 1); omega
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k); omega
  · omega
  · omega

theorem tcr_out_t2 (w : List SatSym) (v : ℕ) : ¬ tcArc w (NV w + 2) v := by
  intro h
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', e, -⟩ | ⟨j', hj', p', hp', q', hq', e, -⟩ |
    ⟨j', hj', p', hp', e, -⟩ | ⟨k, hk, j', hj', p', hp', -, e, -⟩ |
    ⟨k, hk, j', hj', p', hp', -, e, -⟩ | ⟨k, hk, e, -⟩
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' q'; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * mC w); omega
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k + 1); omega
  · omega

theorem tcr_out_c (w : List SatSym) {k v : ℕ} (hk : k < mC w) (h : tcArc w (NV w + 3 + k) v) :
    v = NV w + 2 := by
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', e, -⟩ | ⟨j', hj', p', hp', q', hq', e, -⟩ |
    ⟨j', hj', p', hp', e, -⟩ | ⟨k', hk', j', hj', p', hp', -, e, -⟩ |
    ⟨k', hk', j', hj', p', hp', -, e, -⟩ | ⟨k', hk', -, e⟩
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' q'; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * mC w); omega
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k' + 1); omega
  · exact e

theorem tcr_in_c (w : List SatSym) {k u : ℕ} (hk : k < mC w) (h : tcArc w u (NV w + 3 + k)) :
    ∃ j < NV w, ∃ p < 2, occ w k j p ∧ u = zV (NV w) (mC w) j p (2 * k + 1) := by
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', -, e⟩ | ⟨j', hj', p', hp', q', hq', -, e⟩ |
    ⟨j', hj', p', hp', -, e⟩ | ⟨k', hk', j', hj', p', hp', -, -, e⟩ |
    ⟨k', hk', j', hj', p', hp', ho, rfl, e⟩ | ⟨k', hk', -, e⟩
  · have := tcr_zV_ge (NV w) (mC w) j' p' 0; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (q' + 1); omega
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k'); omega
  · obtain rfl : k' = k := by omega
    exact ⟨j', hj', p', hp', ho, rfl⟩
  · omega

theorem tcr_in_t2 (w : List SatSym) {u : ℕ} (h : tcArc w u (NV w + 2)) :
    ∃ k < mC w, u = NV w + 3 + k := by
  simp only [tcArc] at h
  rcases h with ⟨j', hj', p', hp', -, e⟩ | ⟨j', hj', p', hp', q', hq', -, e⟩ |
    ⟨j', hj', p', hp', -, e⟩ | ⟨k', hk', j', hj', p', hp', -, -, e⟩ |
    ⟨k', hk', j', hj', p', hp', -, -, e⟩ | ⟨k', hk', e, -⟩
  · have := tcr_zV_ge (NV w) (mC w) j' p' 0; omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (q' + 1); omega
  · omega
  · have := tcr_zV_ge (NV w) (mC w) j' p' (2 * k'); omega
  · omega
  · exact ⟨k', hk', e⟩

/-! ## The encoding -/

/-- The adjacency rows of the instance. -/
def tcr_rows (w : List SatSym) : List (List SatSym) := (List.range (nT w)).map (tRow w)

theorem tcr_clauses (w : List SatSym) :
    clauses (tcI w) = [] :: List.replicate (NV w) zero :: List.replicate (NV w + 1) zero ::
      List.replicate (NV w + 2) zero :: [zero] :: List.replicate (mC w) zero :: tcr_rows w := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | ⟨u, _, rfl⟩
  · simp
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · simp
  · simp [List.mem_replicate]
  · simp only [tRow, List.mem_map]; rintro ⟨v, _, h⟩; split_ifs at h

theorem tcr_rows_len (w : List SatSym) : (tcr_rows w).length = nT w := by simp [tcr_rows]

theorem tcr_arcV (w : List SatSym) (u v : ℕ) : arcV (tcr_rows w) u v ↔ tcArc w u v := by
  unfold arcV entR
  rw [tcr_rows_len]
  constructor
  · rintro ⟨hu, hv, he⟩
    unfold tcr_rows at he
    rw [Pnp.Karp.DisjPaths.dpr_getD_map _ _ _ hu] at he
    unfold tRow at he
    rw [Pnp.Karp.DisjPaths.dpr_getD_map _ _ _ hv] at he
    by_contra hn
    rw [if_neg hn] at he
    exact absurd he (by decide)
  · intro h
    obtain ⟨hu, hv⟩ := tcr_arc_lt w h
    refine ⟨hu, hv, ?_⟩
    unfold tcr_rows
    rw [Pnp.Karp.DisjPaths.dpr_getD_map _ _ _ hu]
    unfold tRow
    rw [Pnp.Karp.DisjPaths.dpr_getD_map _ _ _ hv, if_pos h]

/-- Capacities on the reduction digraph. -/
def tcr_cap (w : List SatSym) (f g : ℕ → ℕ → ℕ) : Prop :=
  ∀ u v, f u v + g u v ≤ if tcArc w u v then 1 else 0

theorem tcr_capOK (w : List SatSym) (f g : ℕ → ℕ → ℕ) :
    capOK (tcr_rows w) f g ↔ tcr_cap w f g := by
  unfold capOK tcr_cap
  refine forall_congr' fun u => forall_congr' fun v => ?_
  by_cases h : tcArc w u v
  · rw [if_pos ((tcr_arcV w u v).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((tcr_arcV w u v).1 h')), if_neg h]

theorem tcr_lang (w : List SatSym) :
    TCLang (tcI w) ↔ ∃ f g : ℕ → ℕ → ℕ, tcr_cap w f g ∧ FlowOK (nT w) f 0 (NV w) 1 ∧
      FlowOK (nT w) g (NV w + 1) (NV w + 2) (mC w) := by
  unfold TCLang
  rw [tcr_clauses]
  simp only [List.length_nil, List.length_replicate, List.length_singleton, tcr_rows_len,
    tcr_capOK]

end Pnp.Karp.TwoFlow
