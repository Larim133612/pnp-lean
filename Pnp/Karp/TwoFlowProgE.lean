import Pnp.Karp.TwoFlowProgD

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 5: the arcs by vertex kind

Closed forms of `tcArc w u v` for every kind of vertex `u` (chain vertex, `t₁`, `s₂`, `t₂`,
clause vertex, lane vertex), from the decoding of the lane vertices (`tcp_zV_inj`), and the
block decomposition of `List.range (nT w)` (`tcp_dec`).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham

/-! ## Ranges -/

theorem tcp_fm_blk {α : Type} (f : ℕ → List α) (A c : ℕ) : ∀ m : ℕ,
    (List.range (A + m * c)).flatMap f = (List.range A).flatMap f ++
      (List.range m).flatMap (fun i => (List.range c).flatMap (fun q => f (A + i * c + q)))
  | 0 => by simp
  | m + 1 => by
    rw [show A + (m + 1) * c = (A + m * c) + c by ring, List.range_add, List.flatMap_append,
      tcp_fm_blk f A c m, List.range_succ, List.flatMap_append, List.flatMap_map]
    simp [List.append_assoc, Nat.add_assoc]

theorem tcp_fm_two {α : Type} (g : ℕ → List α) : (List.range 2).flatMap g = g 0 ++ g 1 := by
  simp [List.range_succ]

theorem tcp_fm_congr {α : Type} {f g : ℕ → List α} {n : ℕ} (h : ∀ i < n, f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  unfold List.flatMap
  rw [List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]

/-- The number of vertices, in the program's form. -/
def tcp_N (L M : ℕ) : ℕ := L + 3 + M + L * (2 * (2 * M + 1))

theorem tcp_nT (w : List SatSym) : nT w = tcp_N (NV w) (mC w) := by unfold nT tcp_N; ring

/-- Block decomposition of the vertices. -/
theorem tcp_dec {α : Type} (R : ℕ → List α) (L M : ℕ) :
    (List.range (tcp_N L M)).flatMap R =
      (List.range L).flatMap R ++ R L ++ R (L + 1) ++ R (L + 2) ++
      (List.range M).flatMap (fun k => R (L + 3 + k)) ++
      (List.range L).flatMap (fun j => (List.range 2).flatMap (fun p =>
        (List.range M).flatMap (fun k => R (zV L M j p (2 * k)) ++ R (zV L M j p (2 * k + 1))) ++
          R (zV L M j p (2 * M)))) := by
  rw [show tcp_N L M = (L + 3 + M) + (0 + L * 2) * (2 * M + 1) by unfold tcp_N; ring,
    tcp_fm_blk, tcp_fm_blk _ 0 2 L]
  rw [show L + 3 + M = (L + 3) + M from rfl, List.range_add, List.flatMap_append, List.flatMap_map]
  simp only [List.range_succ, List.flatMap_append, List.range_zero, List.flatMap_nil,
    List.nil_append, List.flatMap_cons, List.append_nil, List.append_assoc]
  congr 5
  congr 1
  funext j
  rw [show 2 * M = 0 + M * 2 by ring, tcp_fm_blk, tcp_fm_blk]
  simp only [List.range_zero, List.flatMap_nil, List.nil_append, tcp_fm_two, zV]
  ring_nf

/-! ## Lane vertices -/

theorem tcp_zV_ge (L M j p q : ℕ) : L + 3 + M ≤ zV L M j p q := by unfold zV; omega

theorem tcp_zV_inj {L M j p q j' p' q' : ℕ} (hp : p < 2) (hp' : p' < 2) (hq : q ≤ 2 * M)
    (hq' : q' ≤ 2 * M) (h : zV L M j p q = zV L M j' p' q') : j = j' ∧ p = p' ∧ q = q' := by
  unfold zV at h
  have hB : 0 < 2 * M + 1 := by omega
  have e : (2 * j + p) * (2 * M + 1) + q = (2 * j' + p') * (2 * M + 1) + q' := by omega
  have d1 : ((2 * j + p) * (2 * M + 1) + q) / (2 * M + 1) = 2 * j + p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have d2 : ((2 * j' + p') * (2 * M + 1) + q') / (2 * M + 1) = 2 * j' + p' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [e, d2] at d1
  have ha : 2 * j + p = 2 * j' + p' := d1.symm
  rw [ha] at e
  refine ⟨by omega, by omega, by omega⟩

/-! ## The arcs by vertex kind -/

section Arcs
variable (w : List SatSym)

theorem tcp_arc_j {j0 : ℕ} (hj : j0 < NV w) (v : ℕ) :
    tcArc w j0 v ↔ v = zV (NV w) (mC w) j0 0 0 ∨ v = zV (NV w) (mC w) j0 1 0 := by
  simp only [tcArc]
  constructor
  · rintro (⟨j, hj', p, hp', hu, hv⟩ | ⟨j, hj', p, hp', q, hq', hu, hv⟩ | ⟨j, hj', p, hp', hu, hv⟩ |
      ⟨k, hk, j, hj', p, hp', ho, hu, hv⟩ | ⟨k, hk, j, hj', p, hp', ho, hu, hv⟩ | ⟨k, hk, hu, hv⟩)
    · subst hu; rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv
    · have := tcp_zV_ge (NV w) (mC w) j p q; omega
    · have := tcp_zV_ge (NV w) (mC w) j p (2 * mC w); omega
    · omega
    · have := tcp_zV_ge (NV w) (mC w) j p (2 * k + 1); omega
    · omega
  · rintro (hv | hv)
    · exact Or.inl ⟨j0, hj, 0, by norm_num, rfl, hv⟩
    · exact Or.inl ⟨j0, hj, 1, by norm_num, rfl, hv⟩

theorem tcp_arc_none {u : ℕ} (hu : u = NV w ∨ u = NV w + 2) (v : ℕ) : ¬ tcArc w u v := by
  simp only [tcArc]
  rintro (⟨j, hj', p, hp', hu', hv⟩ | ⟨j, hj', p, hp', q, hq', hu', hv⟩ | ⟨j, hj', p, hp', hu', hv⟩ |
      ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, hu', hv⟩)
  · omega
  · have := tcp_zV_ge (NV w) (mC w) j p q; omega
  · have := tcp_zV_ge (NV w) (mC w) j p (2 * mC w); omega
  · omega
  · have := tcp_zV_ge (NV w) (mC w) j p (2 * k + 1); omega
  · omega

theorem tcp_arc_c {k0 : ℕ} (hk0 : k0 < mC w) (v : ℕ) :
    tcArc w (NV w + 3 + k0) v ↔ v = NV w + 2 := by
  simp only [tcArc]
  constructor
  · rintro (⟨j, hj', p, hp', hu', hv⟩ | ⟨j, hj', p, hp', q, hq', hu', hv⟩ | ⟨j, hj', p, hp', hu', hv⟩ |
      ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, hu', hv⟩)
    · omega
    · have := tcp_zV_ge (NV w) (mC w) j p q; omega
    · have := tcp_zV_ge (NV w) (mC w) j p (2 * mC w); omega
    · omega
    · have := tcp_zV_ge (NV w) (mC w) j p (2 * k + 1); omega
    · exact hv
  · intro hv; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k0, hk0, rfl, hv⟩))))

theorem tcp_arc_s2 (v : ℕ) : tcArc w (NV w + 1) v ↔
    ∃ k < mC w, ∃ j < NV w, ∃ p < 2, occ w k j p ∧ v = zV (NV w) (mC w) j p (2 * k) := by
  simp only [tcArc]
  constructor
  · rintro (⟨j, hj', p, hp', hu', hv⟩ | ⟨j, hj', p, hp', q, hq', hu', hv⟩ | ⟨j, hj', p, hp', hu', hv⟩ |
      ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, hu', hv⟩)
    · omega
    · have := tcp_zV_ge (NV w) (mC w) j p q; omega
    · have := tcp_zV_ge (NV w) (mC w) j p (2 * mC w); omega
    · exact ⟨k, hk, j, hj', p, hp', ho, hv⟩
    · have := tcp_zV_ge (NV w) (mC w) j p (2 * k + 1); omega
    · omega
  · rintro ⟨k, hk, j, hj', p, hp', ho, hv⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, j, hj', p, hp', ho, trivial, hv⟩)))

theorem tcp_arc_z {j0 p0 q0 : ℕ} (hj : j0 < NV w) (hp : p0 < 2) (hq : q0 ≤ 2 * mC w) (v : ℕ) :
    tcArc w (zV (NV w) (mC w) j0 p0 q0) v ↔
      (q0 < 2 * mC w ∧ v = zV (NV w) (mC w) j0 p0 q0 + 1) ∨ (q0 = 2 * mC w ∧ v = j0 + 1) ∨
      (∃ k < mC w, q0 = 2 * k + 1 ∧ occ w k j0 p0 ∧ v = NV w + 3 + k) := by
  have hge := tcp_zV_ge (NV w) (mC w) j0 p0 q0
  simp only [tcArc]
  constructor
  · rintro (⟨j, hj', p, hp', hu', hv⟩ | ⟨j, hj', p, hp', q, hq', hu', hv⟩ | ⟨j, hj', p, hp', hu', hv⟩ |
      ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, j, hj', p, hp', ho, hu', hv⟩ | ⟨k, hk, hu', hv⟩)
    · omega
    · obtain ⟨rfl, rfl, rfl⟩ := tcp_zV_inj hp hp' hq (by omega) hu'
      exact Or.inl ⟨hq', by rw [hv]; unfold zV; omega⟩
    · obtain ⟨rfl, rfl, rfl⟩ := tcp_zV_inj hp hp' hq le_rfl hu'
      exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · omega
    · obtain ⟨rfl, rfl, rfl⟩ := tcp_zV_inj hp hp' hq (by omega) hu'
      exact Or.inr (Or.inr ⟨k, hk, rfl, ho, hv⟩)
    · omega
  · rintro (⟨hq', hv⟩ | ⟨rfl, hv⟩ | ⟨k, hk, rfl, ho, hv⟩)
    · exact Or.inr (Or.inl ⟨j0, hj, p0, hp, q0, hq', rfl, by rw [hv]; unfold zV; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j0, hj, p0, hp, rfl, hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, j0, hj, p0, hp, ho, rfl, hv⟩))))

end Arcs

end Pnp.Karp.TwoFlow
