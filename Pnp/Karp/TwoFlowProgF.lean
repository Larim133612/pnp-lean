import Pnp.Karp.TwoFlowProgE

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 6: the printed word is `tcI w`

`tcp_tcI_eq`: `tcI w = tcp_out (NV w) (clauses w)`, the concatenation of the outputs of the
program phases (`tcp_ex_LA`, `tcp_ex_rowC`, `tcp_ex_LE`, `tcp_ex_LF`, `tcp_ex_prow`).
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham

/-- The header rows. -/
def tcp_hdr (L M : ℕ) : List SatSym :=
  [sep] ++ List.replicate L zero ++ [sep] ++ List.replicate L zero ++ [zero, sep] ++
    List.replicate L zero ++ [zero, zero, sep] ++ [zero, sep] ++ List.replicate M zero ++ [sep]

/-- The printed word. -/
def tcp_out (L : ℕ) (cs : List (List SatSym)) : List SatSym :=
  tcp_hdr L cs.length ++
  (List.range L).flatMap (fun j =>
    tcp_row (tcp_N L cs.length) (L + cs.length + 4 + j * (2 * (2 * cs.length + 1)))
      (L + cs.length + 4 + j * (2 * (2 * cs.length + 1)) + (2 * cs.length + 1)) ++ [sep]) ++
  (tcp_row (tcp_N L cs.length) 0 0 ++ [sep]) ++ tcp_oC L cs ++
  (tcp_row (tcp_N L cs.length) 0 0 ++ [sep]) ++
  (List.range cs.length).flatMap (fun _ => tcp_row (tcp_N L cs.length) (L + 3) 0 ++ [sep]) ++
  (List.range L).flatMap (fun j =>
    tcp_laneo (tcp_N L cs.length) L cs 0 j (L + cs.length + 5 + j * (2 * (2 * cs.length + 1))) ++
    tcp_laneo (tcp_N L cs.length) L cs 1 j
      (L + cs.length + 5 + j * (2 * (2 * cs.length + 1)) + (2 * cs.length + 1)))

section Rows
variable (w : List SatSym)

theorem tcp_tRow_eq (u a b : ℕ) (h : ∀ v, tcArc w u v ↔ v + 1 = a ∨ v + 1 = b) :
    tRow w u = tcp_row (nT w) a b := by
  unfold tRow tcp_row
  refine List.map_congr_left fun v _ => ?_
  by_cases hv : tcArc w u v
  · rw [if_pos hv, if_pos ((h v).1 hv)]
  · rw [if_neg hv, if_neg (fun h' => hv ((h v).2 h'))]

theorem tcp_gc_occ (p j k : ℕ) : tcp_gc p j ((clauses w).getD k []) = 0 ↔ ¬ occ w k j p := by
  unfold tcp_gc tcp_occb occ sy
  by_cases h : (p = 0 ∧ ((clauses w).getD k []).getD j zero = neg) ∨
      (p = 1 ∧ ((clauses w).getD k []).getD j zero = pos)
  · rw [if_pos (by simpa using h)]; simp only [one_ne_zero, false_iff, not_not]; exact h
  · rw [if_neg (by simpa using h)]; simp only [true_iff]; exact h

theorem tcp_row_j {j : ℕ} (hj : j < NV w) :
    tRow w j = tcp_row (nT w) (NV w + mC w + 4 + j * (2 * (2 * mC w + 1)))
      (NV w + mC w + 4 + j * (2 * (2 * mC w + 1)) + (2 * mC w + 1)) := by
  refine tcp_tRow_eq w _ _ _ fun v => ?_
  have e0 : zV (NV w) (mC w) j 0 0 + 1 = NV w + mC w + 4 + j * (2 * (2 * mC w + 1)) := by
    unfold zV; ring
  have e1 : zV (NV w) (mC w) j 1 0 + 1 = NV w + mC w + 4 + j * (2 * (2 * mC w + 1)) +
      (2 * mC w + 1) := by unfold zV; ring
  rw [tcp_arc_j w hj v]; omega

theorem tcp_row_none {u : ℕ} (hu : u = NV w ∨ u = NV w + 2) : tRow w u = tcp_row (nT w) 0 0 :=
  tcp_tRow_eq w _ _ _ fun v => by
    constructor
    · intro h; exact absurd h (tcp_arc_none w hu v)
    · omega

theorem tcp_row_c {k : ℕ} (hk : k < mC w) :
    tRow w (NV w + 3 + k) = tcp_row (nT w) (NV w + 3) 0 :=
  tcp_tRow_eq w _ _ _ fun v => by rw [tcp_arc_c w hk v]; omega

theorem tcp_row_z0 {j p k : ℕ} (hj : j < NV w) (hp : p < 2) (hk : k < mC w) :
    tRow w (zV (NV w) (mC w) j p (2 * k)) =
      tcp_row (nT w) (zV (NV w) (mC w) j p 0 + 2 + 2 * k) 0 :=
  tcp_tRow_eq w _ _ _ fun v => by
    have e : zV (NV w) (mC w) j p (2 * k) = zV (NV w) (mC w) j p 0 + 2 * k := by unfold zV; omega
    rw [tcp_arc_z w hj hp (by omega) v]
    constructor
    · rintro (⟨_, hv⟩ | ⟨h, _⟩ | ⟨k', _, h, _⟩) <;> omega
    · intro h; left; omega

theorem tcp_row_z1 {j p k : ℕ} (hj : j < NV w) (hp : p < 2) (hk : k < mC w) :
    tRow w (zV (NV w) (mC w) j p (2 * k + 1)) =
      tcp_row (nT w) (zV (NV w) (mC w) j p 0 + 2 + 2 * k + 1)
        (if tcp_gc p j ((clauses w).getD k []) = 0 then 0 else NV w + 4 + k) :=
  tcp_tRow_eq w _ _ _ fun v => by
    have e : zV (NV w) (mC w) j p (2 * k + 1) = zV (NV w) (mC w) j p 0 + 2 * k + 1 := by
      unfold zV; omega
    have hg := tcp_gc_occ w p j k
    rw [tcp_arc_z w hj hp (by omega) v]
    constructor
    · rintro (⟨_, hv⟩ | ⟨h, _⟩ | ⟨k', _, h, ho, hv⟩)
      · left; omega
      · omega
      · have : k' = k := by omega
        subst this
        right; rw [if_neg (fun h => (hg.1 h) ho)]; omega
    · rintro (h | h)
      · left; exact ⟨by omega, by omega⟩
      · split_ifs at h with hc <;>
          first | omega | (right; right; exact ⟨k, hk, rfl, by by_contra hn; exact hc (hg.2 hn), by omega⟩)

theorem tcp_row_zM {j p : ℕ} (hj : j < NV w) (hp : p < 2) :
    tRow w (zV (NV w) (mC w) j p (2 * mC w)) = tcp_row (nT w) (j + 2) 0 :=
  tcp_tRow_eq w _ _ _ fun v => by
    rw [tcp_arc_z w hj hp le_rfl v]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, hv⟩ | ⟨k', hk', h, _⟩) <;> omega
    · intro h; right; left; omega

theorem tcp_s2_z {j p q : ℕ} (hj : j < NV w) (hp : p < 2) (hq : q ≤ 2 * mC w) :
    tcArc w (NV w + 1) (zV (NV w) (mC w) j p q) ↔ ∃ k < mC w, q = 2 * k ∧ occ w k j p := by
  rw [tcp_arc_s2]
  constructor
  · rintro ⟨k, hk, j', hj', p', hp', ho, he⟩
    obtain ⟨rfl, rfl, rfl⟩ := tcp_zV_inj hp hp' hq (by omega) he
    exact ⟨k, hk, rfl, ho⟩
  · rintro ⟨k, hk, rfl, ho⟩
    exact ⟨k, hk, j, hj, p, hp, ho, rfl⟩

theorem tcp_row_s2 : tRow w (NV w + 1) ++ [sep] = tcp_oC (NV w) (clauses w) := by
  have hz : ∀ v, v < NV w + 3 + mC w → (if tcArc w (NV w + 1) v then pos else zero) = zero := by
    intro v hv
    rw [if_neg]
    rw [tcp_arc_s2]
    rintro ⟨k, _, j, _, p, _, _, rfl⟩
    have := tcp_zV_ge (NV w) (mC w) j p (2 * k); omega
  have hrep : ∀ n, n ≤ NV w + 3 + mC w → ∀ a, (List.range n).flatMap
      (fun v => [if tcArc w (NV w + 1) (a + v) then pos else zero]) = List.replicate n zero ∨
      a + n > NV w + 3 + mC w := by
    intro n _ a
    by_cases ha : a + n ≤ NV w + 3 + mC w
    · left
      rw [tcp_fm_congr (g := fun _ => [zero]) (fun i hi => by rw [hz _ (by omega)]),
        tcp_fm1 (fun _ => zero), List.map_const', List.length_range]
    · right; omega
  unfold tRow
  rw [← tcp_fm1, tcp_nT, tcp_dec]
  have h1 := hrep (NV w) (by omega) 0
  have h2 := hrep (mC w) (by omega) (NV w + 3)
  simp only [Nat.zero_add] at h1
  rcases h1 with h1 | h1
  swap; · omega
  rcases h2 with h2 | h2
  swap; · omega
  rw [h1, h2, hz (NV w) (by omega), hz (NV w + 1) (by omega), hz (NV w + 2) (by omega)]
  unfold tcp_oC
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [show (clauses w).length = mC w from rfl]
  simp only [List.cons.injEq, true_and, List.append_cancel_left_eq, List.append_cancel_right_eq]
  refine tcp_fm_congr fun j hj => ?_
  rw [tcp_fm_two]
  unfold tcp_lzo
  have hl : ∀ p < 2, (List.range (mC w)).flatMap (fun k =>
      [if tcArc w (NV w + 1) (zV (NV w) (mC w) j p (2 * k)) then pos else zero,
       if tcArc w (NV w + 1) (zV (NV w) (mC w) j p (2 * k + 1)) then pos else zero]) ++
      [if tcArc w (NV w + 1) (zV (NV w) (mC w) j p (2 * mC w)) then pos else zero] =
      (List.range (clauses w).length).flatMap (fun k =>
        [if tcp_gc p j ((clauses w).getD k []) = 0 then zero else pos, zero]) ++ [zero] := by
    intro p hp
    have hM : (clauses w).length = mC w := rfl
    rw [hM]
    congr 1
    · refine tcp_fm_congr fun k hk => ?_
      have hg := tcp_gc_occ w p j k
      have ha : (if tcArc w (NV w + 1) (zV (NV w) (mC w) j p (2 * k)) then pos else zero) =
          (if tcp_gc p j ((clauses w).getD k []) = 0 then zero else pos) := by
        by_cases ho : occ w k j p
        · rw [if_pos ((tcp_s2_z w hj hp (by omega)).2 ⟨k, hk, rfl, ho⟩),
            if_neg (fun h => hg.1 h ho)]
        · rw [if_neg (fun h => by
            obtain ⟨k', _, e, ho'⟩ := (tcp_s2_z w hj hp (by omega)).1 h
            have : k' = k := by omega
            exact ho (this ▸ ho')), if_pos (hg.2 ho)]
      have hb : (if tcArc w (NV w + 1) (zV (NV w) (mC w) j p (2 * k + 1)) then pos else zero) =
          zero := by
        rw [if_neg (fun h => by
          obtain ⟨k', _, e, _⟩ := (tcp_s2_z w hj hp (by omega)).1 h
          omega)]
      rw [ha, hb]
    · rw [if_neg (fun h => by
        obtain ⟨k', hk', e, _⟩ := (tcp_s2_z w hj hp le_rfl).1 h
        omega)]
  rw [hl 0 (by norm_num), hl 1 (by norm_num)]

theorem tcp_lane_eq {j p : ℕ} (hj : j < NV w) (hp : p < 2) (U : ℕ)
    (hU : U = zV (NV w) (mC w) j p 0 + 2) :
    (List.range (mC w)).flatMap (fun k =>
        tRow w (zV (NV w) (mC w) j p (2 * k)) ++ [sep] ++
          (tRow w (zV (NV w) (mC w) j p (2 * k + 1)) ++ [sep])) ++
      (tRow w (zV (NV w) (mC w) j p (2 * mC w)) ++ [sep]) =
    tcp_laneo (nT w) (NV w) (clauses w) p j U := by
  unfold tcp_laneo
  rw [tcp_row_zM w hj hp, show (clauses w).length = mC w from rfl]
  congr 1
  refine tcp_fm_congr fun k hk => ?_
  rw [tcp_row_z0 w hj hp hk, tcp_row_z1 w hj hp hk, hU]

end Rows

theorem tcp_tcI_eq (w : List SatSym) : tcI w = tcp_out (NV w) (clauses w) := by
  have hA : (List.range (NV w)).flatMap (fun u => tRow w u ++ [sep]) =
      (List.range (NV w)).flatMap (fun j =>
      tcp_row (nT w) (NV w + mC w + 4 + j * (2 * (2 * mC w + 1)))
        (NV w + mC w + 4 + j * (2 * (2 * mC w + 1)) + (2 * mC w + 1)) ++ [sep]) :=
    tcp_fm_congr (fun j hj => by rw [tcp_row_j w hj])
  have hE : (List.range (mC w)).flatMap (fun k => tRow w (NV w + 3 + k) ++ [sep]) =
      (List.range (mC w)).flatMap (fun _ => tcp_row (nT w) (NV w + 3) 0 ++ [sep]) :=
    tcp_fm_congr (fun k hk => by rw [tcp_row_c w hk])
  have hF : (List.range (NV w)).flatMap (fun j => (List.range 2).flatMap (fun p =>
        (List.range (mC w)).flatMap (fun k =>
          tRow w (zV (NV w) (mC w) j p (2 * k)) ++ [sep] ++
            (tRow w (zV (NV w) (mC w) j p (2 * k + 1)) ++ [sep])) ++
          (tRow w (zV (NV w) (mC w) j p (2 * mC w)) ++ [sep]))) =
      (List.range (NV w)).flatMap (fun j =>
      tcp_laneo (nT w) (NV w) (clauses w) 0 j (NV w + mC w + 5 + j * (2 * (2 * mC w + 1))) ++
      tcp_laneo (nT w) (NV w) (clauses w) 1 j
        (NV w + mC w + 5 + j * (2 * (2 * mC w + 1)) + (2 * mC w + 1))) :=
    tcp_fm_congr (fun j hj => by
        rw [tcp_fm_two, ← tcp_lane_eq w hj (by norm_num : 0 < 2) _ (by unfold zV; ring),
          ← tcp_lane_eq w hj (by norm_num : 1 < 2) _ (by unfold zV; ring)])
  have hC := tcp_row_s2 w
  unfold tcI
  simp only [List.flatMap_cons, List.flatMap_map]
  rw [tcp_nT, tcp_dec, hA, hE, hF, tcp_row_none w (Or.inl rfl), tcp_row_none w (Or.inr rfl)]
  unfold tcp_out tcp_hdr
  rw [← hC, show (clauses w).length = mC w from rfl, ← tcp_nT]
  simp [List.append_assoc, List.replicate_succ']

end Pnp.Karp.TwoFlow
