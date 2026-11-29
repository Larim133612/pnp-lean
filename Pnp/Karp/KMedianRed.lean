import Pnp.Karp.KMedian
import Pnp.Karp.KCenterRed

/-!
# MINIMUM K-MEDIAN (unit lengths): correctness of the reduction from SAT

`sat_iff_km`: `KMI w` (= `DSI w` with `B = n - K`, `K = N`, `n = 3N + m`) is a yes-instance iff
`DSI w` is.

* (→) a dominating set `D` with `|D| ≤ K ≤ n` extends to `P ⊇ D` with `|P| = K`; take
  `d v = 0` on `P` and `1` off `P`, with sum `n - K`;
* (←) a non-center has `d v ≥ 1`, so `Σ d ≥ n - |P| ≥ n - K`; if some non-center had
  `d v ≥ 2` the sum would exceed `n - K` (`kmr_le_one`).  So every non-center is at distance
  `≤ 1`, i.e. adjacent to a center (`KCenter.kcr_walk_one`).
-/

namespace Pnp.Karp.KMedian

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.DomSet Pnp.Karp.KCenter

theorem kmr_sum_eq (n : ℕ) (d : ℕ → ℕ) :
    ((List.range n).map d).sum = ∑ v ∈ Finset.range n, d v := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- The indicator of the non-centers sums to `n - |P|`. -/
theorem kmr_sum_ind {n : ℕ} {P : Finset ℕ} (hP : ∀ u ∈ P, u < n) :
    ∑ v ∈ Finset.range n, (if v ∈ P then 0 else 1) = n - P.card := by
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, mul_one, zero_add]
  have hsub : P ⊆ Finset.range n := fun u hu => Finset.mem_range.2 (hP u hu)
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
    Finset.card_sdiff_of_subset hsub, Finset.card_range]

/-- A non-center that is the endpoint of a walk of length `≤ d v` from a center has
`d v ≥ 1`; with `Σ d ≤ n - K` and `|P| ≤ K`, every non-center has `d v ≤ 1`. -/
theorem kmr_le_one {n K : ℕ} {P : Finset ℕ} (hcard : P.card ≤ K) (hP : ∀ u ∈ P, u < n)
    {d : ℕ → ℕ} (hsum : ∑ v ∈ Finset.range n, d v ≤ n - K)
    (hpos : ∀ v < n, v ∉ P → 1 ≤ d v) : ∀ v < n, v ∉ P → d v ≤ 1 := by
  intro v hv hvP
  by_contra hlt
  have hle : ∀ x ∈ Finset.range n, (if x ∈ P then 0 else 1) ≤ d x := by
    intro x hx
    split
    · exact Nat.zero_le _
    · exact hpos x (Finset.mem_range.1 hx) ‹_›
  have := Finset.sum_lt_sum hle ⟨v, Finset.mem_range.2 hv, by simp [hvP]; omega⟩
  rw [kmr_sum_ind hP] at this
  omega

theorem kmr_clauses (w : List SatSym) :
    clauses (KMI w) = List.replicate (NV w) zero ::
      List.replicate ((dsRows w).length - NV w) zero :: dsRows w := by
  refine clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, dsRows, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | rfl | ⟨i, _, rfl⟩ | ⟨c, _, rfl⟩
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · exact dsr_sep_triRow _ _
  · exact dsr_sep_trp _

/-- **SAT ≤ MINIMUM K-MEDIAN**: correctness of the instance `KMI w`. -/
theorem sat_iff_km (w : List SatSym) : SATLang w ↔ KMLang (KMI w) := by
  rw [sat_iff_ds]
  unfold DSLang KMLang
  rw [dsr_clauses, kmr_clauses]
  constructor
  · rintro ⟨kr, rows, he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [List.length_replicate] at hcard
    have hKn : NV w ≤ (dsRows w).length := by rw [dsr_len]; omega
    obtain ⟨P, hDP, hPr, hPc⟩ := Finset.exists_subsuperset_card_eq
      (fun u hu => Finset.mem_range.2 (hlt u hu) : D ⊆ Finset.range (dsRows w).length) hcard
      (by rwa [Finset.card_range])
    have hPlt : ∀ u ∈ P, u < (dsRows w).length := fun u hu => Finset.mem_range.1 (hPr hu)
    refine ⟨_, _, _, rfl, P, by simp [hPc], hPlt, fun v => if v ∈ P then 0 else 1, ?_,
      fun v hv => ?_⟩
    · rw [kmr_sum_eq, kmr_sum_ind hPlt, hPc, List.length_replicate]
    · by_cases hvP : v ∈ P
      · exact ⟨v, hvP, kcr_walk_zero hv _⟩
      · rcases hdom v hv with hin | ⟨u, hu, hadj⟩
        · exact absurd (hDP hin) hvP
        · refine ⟨u, hDP hu, kcr_walk_adj (hlt u hu) hv hadj ?_⟩
          simp [hvP]
  · rintro ⟨kr, br, rows, he, P, hcard, hlt, d, hsum, hcov⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hc' := hcard
    rw [List.length_replicate] at hc' hsum
    rw [kmr_sum_eq] at hsum
    have hpos : ∀ v < (dsRows w).length, v ∉ P → 1 ≤ d v := by
      intro v hv hvP
      by_contra h0
      obtain ⟨u, hu, hw⟩ := hcov v hv
      have h0 : d v = 0 := by omega
      rw [h0] at hw
      obtain ⟨p, hh, hl, hlen, -, -⟩ := hw
      match p, hh, hl, hlen with
      | [x], hh, hl, _ =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
        exact hvP (hl ▸ hh ▸ hu)
      | _ :: _ :: _, _, _, hlen => simp at hlen
    have h1 := kmr_le_one hc' hlt hsum hpos
    refine ⟨_, _, rfl, P, hcard, hlt, fun v hv => ?_⟩
    by_cases hvP : v ∈ P
    · exact Or.inl hvP
    obtain ⟨u, hu, hw⟩ := hcov v hv
    rcases kcr_walk_one (h1 v hv hvP) hw with rfl | hadj
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, hadj⟩

end Pnp.Karp.KMedian
