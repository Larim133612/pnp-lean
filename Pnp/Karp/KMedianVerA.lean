import Pnp.Karp.KCenterVerD

/-!
# MINIMUM K-MEDIAN ∈ NP: what the verifier checks

The K-median verifier is `kcv_ver true` (`Pnp/Karp/KCenterVerC.lean`): it computes the BFS
layers `V_0 = P, …, V_B` of the centers `P` and charges one unit of the budget `B` for every
vertex outside a layer.  The total charge is `Σ_{i ≤ B} #{v | v ∉ V_i} = Σ_v min(dist v, B + 1)`.

* `kmv_comb`: for layers `Q i` growing with `i`, the charge is `≤ B` iff there are numbers
  `d v` with `Σ d v ≤ B` and `v ∈ Q (d v)`;
* `kmv_tc_eq`: the charge computed by the rounds;
* `kmv_kmLang_iff`: `KMLang w ↔ ∃ y, |y| ≤ |w| ∧ kcv_vres true w y`.
-/

namespace Pnp.Karp.KMedian

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.KCenter

/-! ## Counting -/

theorem kmv_list_sum (d : ℕ → ℕ) : ∀ n : ℕ,
    ((List.range n).map d).sum = ∑ v ∈ Finset.range n, d v
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, kmv_list_sum d n,
      Finset.sum_range_succ]
    simp

theorem kmv_comb (n B : ℕ) (Q : ℕ → ℕ → Prop) [∀ i v, Decidable (Q i v)]
    (hmono : ∀ i v, Q i v → Q (i + 1) v) :
    (∑ i ∈ Finset.range (B + 1), ((Finset.range n).filter fun v => ¬ Q i v).card ≤ B) ↔
      ∃ d : ℕ → ℕ, ((List.range n).map d).sum ≤ B ∧ ∀ v < n, Q (d v) v := by
  have hmono' : ∀ v i j, i ≤ j → Q i v → Q j v := by
    intro v i j hij hq
    induction hij with
    | refl => exact hq
    | step _ ih => exact hmono _ _ ih
  set cnt : ℕ → ℕ := fun v => ((Finset.range (B + 1)).filter fun i => ¬ Q i v).card
  have hswap : ∑ i ∈ Finset.range (B + 1), ((Finset.range n).filter fun v => ¬ Q i v).card =
      ∑ v ∈ Finset.range n, cnt v := by
    simp only [cnt, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  constructor
  · intro h
    refine ⟨cnt, by rw [kmv_list_sum]; exact h, fun v hv => ?_⟩
    by_contra hq
    have hle : cnt v ≤ B := le_trans
      (Finset.single_le_sum (f := cnt) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hv)) h
    have hsub : Finset.range (cnt v + 1) ⊆
        (Finset.range (B + 1)).filter fun i => ¬ Q i v := by
      intro i hi
      rw [Finset.mem_range] at hi
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun hqi => hq ?_⟩
      exact hmono' v i (cnt v) (by omega) hqi
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    simp only [cnt] at this hle
    omega
  · rintro ⟨d, hd, hq⟩
    rw [kmv_list_sum] at hd
    refine le_trans (Finset.sum_le_sum fun v hv => ?_) hd
    have hsub : ((Finset.range (B + 1)).filter fun i => ¬ Q i v) ⊆ Finset.range (d v) := by
      intro i hi
      obtain ⟨-, hi⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range]
      by_contra hle
      exact hi (hmono' v (d v) i (by omega) (hq v (Finset.mem_range.1 hv)))
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this

theorem kmv_count_tf : ∀ X : Str, X.count true + X.count false = X.length
  | [] => rfl
  | b :: X => by cases b <;> simp <;> have := kmv_count_tf X <;> omega

theorem kmv_count_false (X : Str) (n : ℕ) (hX : X.length = n) :
    X.count false = ((Finset.range n).filter fun v => ¬ X.getD v false = true).card := by
  have h1 := hsv_count_pad X n
  have hp : hsv_pad X n = X := by
    have := kcv_pad_app X []; rw [List.append_nil, hX] at this; exact this
  rw [hp] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun v => X.getD v false = true)
  have h3 := kmv_count_tf X
  rw [Finset.card_range] at h2
  omega

theorem kmv_tc_eq (rows : List (List SatSym)) : ∀ (t : ℕ) (V : Str), V.length = rows.length →
    kcv_tc true rows t V = ∑ i ∈ Finset.range t,
      ((Finset.range rows.length).filter fun v => ¬ (kcv_it rows i V).getD v false = true).card
  | 0, _, _ => rfl
  | t + 1, V, hV => by
    rw [kcv_tc, kmv_tc_eq rows t _ (kcv_step_length rows V), Finset.sum_range_succ']
    have hc : kcv_cost true rows.length V = V.count false := by
      simp [kcv_cost, List.take_of_length_le (le_of_eq hV)]
    rw [hc, kmv_count_false V _ hV]
    simp only [kcv_it]
    omega

/-! ## Correctness -/

theorem kmv_kmLang_iff (w : List SatSym) :
    KMLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ kcv_vres true w y = true := by
  unfold KMLang kcv_vres
  rcases hc : clauses w with _ | ⟨kr, _ | ⟨br, rows⟩⟩
  · simp [kcv_lres]
  · simp [kcv_lres]
  · have hle := kcv_rows_le w kr br rows hc
    simp only [kcv_lres, kcv_fres, if_true, Bool.and_eq_true, decide_eq_true_eq,
      List.cons.injEq]
    have key : ∀ y : Str, kcv_tc true rows (br.length + 1) (hsv_pad y rows.length) ≤ br.length ↔
        ∃ d : ℕ → ℕ, ((List.range rows.length).map d).sum ≤ br.length ∧
          ∀ v < rows.length, ∃ u ∈ kcv_set rows.length y, WalkLe rows (d v) u v := by
      intro y
      have hPl := hsv_pad_length y rows.length
      rw [kmv_tc_eq rows _ _ hPl, kmv_comb _ _ _ (fun i v h => by
        rw [kcv_it_getD _ _ hPl] at h ⊢
        obtain ⟨hv, u, hu, hw⟩ := h
        exact ⟨hv, u, hu, kcv_walk_mono hw⟩)]
      refine exists_congr fun d => and_congr Iff.rfl (forall₂_congr fun v hv => ?_)
      rw [kcv_it_getD _ _ hPl]
      simp only [kcv_set_mem]
      exact ⟨fun ⟨_, u, hu, hw⟩ => ⟨u, hu, hw⟩, fun ⟨u, hu, hw⟩ => ⟨hv, u, hu, hw⟩⟩
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, D, hcard, hD, d, hd, hcov⟩
      refine ⟨kcv_cert rows.length D, by simp [kcv_cert]; omega, ?_, ?_⟩
      · rw [kcv_cert_count _ _ hD]; exact hcard
      · rw [key]
        refine ⟨d, hd, fun v hv => ?_⟩
        obtain ⟨u, hu, hw⟩ := hcov v hv
        refine ⟨u, (kcv_set_mem _ _ _).2 ?_, hw⟩
        rw [kcv_cert_pad _ _ hD]; simpa using hu
    · rintro ⟨y, -, hcnt, hall⟩
      rw [key] at hall
      obtain ⟨d, hd, hcov⟩ := hall
      refine ⟨kr, br, rows, ⟨rfl, rfl, rfl⟩, kcv_set rows.length y, ?_, ?_, d, hd, hcov⟩
      · rw [kcv_set, ← hsv_count_pad]; exact hcnt
      · intro u hu; exact Finset.mem_range.1 (Finset.mem_filter.1 hu).1

end Pnp.Karp.KMedian
