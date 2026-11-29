import Pnp.Karp.POKnapRedA

/-!
# CLIQUE ↔ PARTIALLY ORDERED KNAPSACK on `POKI x`

`clique_iff_pok`: a `J`-subset `S` of a clique together with the pair items of its pairs `u < v`
has size `J` and value `J + J(J-1)/2 = J(J+1)/2`; conversely, for a closed set `U` with `m`
vertex items (`m ≤ J` by the size bound), the selected edge items inject into the pairs of
vertices of `U`, so `J(J+1)/2 ≤ m + m(m-1)/2`, which forces `m = J` and every pair to be an edge.
-/

namespace Pnp.Karp.POKnap

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.CommonSub

theorem pkr_choose (J : ℕ) : J * (J + 1) / 2 = J + J.choose 2 := by
  have h := Nat.choose_succ_succ J 1
  rw [Nat.choose_one_right] at h
  rw [← h, Nat.choose_two_right, Nat.succ_sub_one, Nat.succ_eq_add_one, mul_comm]

theorem pkr_div (n a b : ℕ) (hb : b < n) : (a * n + b) / n = a := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]

theorem pkr_mod (n a b : ℕ) (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem pkr_code_lt (n a b : ℕ) (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  nlinarith

theorem pkr_forward (rows : List (List SatSym)) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < rows.length)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (rows.getD i []).getD j zero = pos) :
    ∃ U : Finset ℕ, (∀ u ∈ U, u < (pkItems rows).length / 3) ∧
      (∀ u ∈ U, ∀ u' < (pkItems rows).length / 3,
        (itm (pkItems rows) u 2).getD u' zero = pos → u' ∈ U) ∧
      U.sum (fun u => (itm (pkItems rows) u 0).length) ≤ S.card ∧
      S.card * (S.card + 1) / 2 ≤ U.sum (fun u => (itm (pkItems rows) u 1).length) := by
  rw [pkr_items_length]
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  have hL : (pkItems rows).length / 3 = n + n * n := hn ▸ pkr_items_length rows
  have hsv : ∀ u < n, (itm (pkItems rows) u 0).length = 1 := hn ▸ pkr_size_vert rows
  have hvv : ∀ u < n, (itm (pkItems rows) u 1).length = 1 := hn ▸ pkr_value_vert rows
  have hpv : ∀ u u', u < n → (itm (pkItems rows) u 2).getD u' zero = zero :=
    fun u u' h => pkr_pred_vert rows u u' (hn ▸ h)
  have hsp : ∀ p < n * n, (itm (pkItems rows) (n + p) 0).length = 0 := hn ▸ pkr_size_pair rows
  have hvp : ∀ p < n * n, (itm (pkItems rows) (n + p) 1).length = if isE rows p then 1 else 0 :=
    hn ▸ pkr_value_pair rows
  have hpp : ∀ p u', p < n * n → ((itm (pkItems rows) (n + p) 2).getD u' zero = pos ↔
      u' < n ∧ (u' = p / n ∨ u' = p % n)) := fun p u' h => hn ▸ pkr_pred_pair rows p u' (hn ▸ h)
  have hE : ∀ p, isE rows p ↔ p / n < p % n ∧ ent rows (p / n) (p % n) = pos ∧
      ent rows (p % n) (p / n) = pos := fun p => hn ▸ Iff.rfl
  rw [hn] at hS ⊢
  let c : ℕ × ℕ → ℕ := fun q => n + (q.1 * n + q.2)
  have hP : ∀ q ∈ prs S, q.1 < n ∧ q.2 < n ∧ q.1 < q.2 ∧ q.1 ∈ S ∧ q.2 ∈ S := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_prs.mp hq
    exact ⟨hS _ h1, hS _ h2, h3, h1, h2⟩
  have hdisj : Disjoint S ((prs S).image c) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu'
    have := hS _ hu
    simp only [c] at this
    omega
  have hinj : Set.InjOn c (prs S) := by
    intro q hq q' hq' he
    obtain ⟨_, h2, _⟩ := hP q hq
    obtain ⟨_, h2', _⟩ := hP q' hq'
    have he' : q.1 * n + q.2 = q'.1 * n + q'.2 := by simp only [c] at he; omega
    have e1 := pkr_div n q.1 q.2 h2
    have e2 := pkr_mod n q.1 q.2 h2
    rw [he', pkr_div n _ _ h2'] at e1
    rw [he', pkr_mod n _ _ h2'] at e2
    exact Prod.ext e1.symm e2.symm
  refine ⟨S ∪ (prs S).image c, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · have := hS _ hu; omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1, h2, _⟩ := hP q hq
      have := pkr_code_lt n _ _ h1 h2
      simp only [c]; omega
  · intro u hu u' _ hpos
    rcases Finset.mem_union.mp hu with hu | hu
    · rw [hpv u u' (hS _ hu)] at hpos; cases hpos
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1, h2, _, h4, h5⟩ := hP q hq
      rw [hpp _ u' (pkr_code_lt n _ _ h1 h2), pkr_div n _ _ h2,
        pkr_mod n _ _ h2] at hpos
      rcases hpos.2 with rfl | rfl
      · exact Finset.mem_union_left _ h4
      · exact Finset.mem_union_left _ h5
  · rw [Finset.sum_union hdisj]
    have h1 : S.sum (fun u => (itm (pkItems rows) u 0).length) = S.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun u hu => hsv u (hS _ hu)
    have h2 : ((prs S).image c).sum (fun u => (itm (pkItems rows) u 0).length) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1, h2, _⟩ := hP q hq
      exact hsp _ (pkr_code_lt n _ _ h1 h2)
    omega
  · rw [Finset.sum_union hdisj]
    have h1 : S.sum (fun u => (itm (pkItems rows) u 1).length) = S.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun u hu => hvv u (hS _ hu)
    have h2 : ((prs S).image c).sum (fun u => (itm (pkItems rows) u 1).length) =
        (S.card).choose 2 := by
      rw [← card_prs, ← Finset.card_image_of_injOn hinj, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP q hq
      rw [hvp _ (pkr_code_lt n _ _ h1 h2), if_pos]
      rw [hE, pkr_div n _ _ h2, pkr_mod n _ _ h2]
      exact ⟨h3, hc _ h4 _ h5 (by omega), hc _ h5 _ h4 (by omega)⟩
    rw [h1, h2, pkr_choose]

theorem pkr_backward (rows : List (List SatSym)) (J : ℕ) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u < (pkItems rows).length / 3)
    (hcl : ∀ u ∈ U, ∀ u' < (pkItems rows).length / 3,
      (itm (pkItems rows) u 2).getD u' zero = pos → u' ∈ U)
    (hs : U.sum (fun u => (itm (pkItems rows) u 0).length) ≤ J)
    (hv : J * (J + 1) / 2 ≤ U.sum (fun u => (itm (pkItems rows) u 1).length)) :
    ∃ S : Finset ℕ, J ≤ S.card ∧ (∀ i ∈ S, i < rows.length) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (rows.getD i []).getD j zero = pos := by
  rw [pkr_items_length] at hU hcl
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  have hL : (pkItems rows).length / 3 = n + n * n := hn ▸ pkr_items_length rows
  have hsv : ∀ u < n, (itm (pkItems rows) u 0).length = 1 := hn ▸ pkr_size_vert rows
  have hvv : ∀ u < n, (itm (pkItems rows) u 1).length = 1 := hn ▸ pkr_value_vert rows
  have hpv : ∀ u u', u < n → (itm (pkItems rows) u 2).getD u' zero = zero :=
    fun u u' h => pkr_pred_vert rows u u' (hn ▸ h)
  have hsp : ∀ p < n * n, (itm (pkItems rows) (n + p) 0).length = 0 := hn ▸ pkr_size_pair rows
  have hvp : ∀ p < n * n, (itm (pkItems rows) (n + p) 1).length = if isE rows p then 1 else 0 :=
    hn ▸ pkr_value_pair rows
  have hpp : ∀ p u', p < n * n → ((itm (pkItems rows) (n + p) 2).getD u' zero = pos ↔
      u' < n ∧ (u' = p / n ∨ u' = p % n)) := fun p u' h => hn ▸ pkr_pred_pair rows p u' (hn ▸ h)
  have hE : ∀ p, isE rows p ↔ p / n < p % n ∧ ent rows (p / n) (p % n) = pos ∧
      ent rows (p % n) (p / n) = pos := fun p => hn ▸ Iff.rfl
  rw [hn] at hU hcl ⊢
  set V := U.filter (· < n) with hV
  set W := (U.filter (fun u => ¬ u < n)).filter (fun u => isE rows (u - n)) with hW
  let g : ℕ → ℕ × ℕ := fun u => ((u - n) / n, (u - n) % n)
  have hVlt : ∀ i ∈ V, i < n := fun i hi => (Finset.mem_filter.mp hi).2
  -- sizes
  have hm : V.card ≤ J := by
    refine le_trans ?_ hs
    calc V.card = V.sum (fun u => (itm (pkItems rows) u 0).length) := by
          rw [Finset.card_eq_sum_ones]
          exact (Finset.sum_congr rfl fun u hu => hsv u (hVlt u hu)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- values
  have hval : U.sum (fun u => (itm (pkItems rows) u 1).length) = V.card + W.card := by
    rw [← Finset.sum_filter_add_sum_filter_not U (· < n)]
    congr 1
    · rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun u hu => hvv u (hVlt u hu)
    · rw [hW, Finset.card_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      have hlt := hU u hu1
      have := hvp (u - n) (by omega)
      rwa [show n + (u - n) = u by omega] at this
  -- the edge items map to pairs of `V`
  have hmap : ∀ u ∈ W, (u - n) / n < (u - n) % n ∧ (u - n) / n ∈ V ∧ (u - n) % n ∈ V := by
    intro u hu
    obtain ⟨hu', hEu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu'
    have hlt := hU u hu1
    have hp : u - n < n * n := by omega
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hp; omega
      · exact h
    have ha : (u - n) / n < n := (Nat.div_lt_iff_lt_mul hn0).mpr hp
    have hb : (u - n) % n < n := Nat.mod_lt _ hn0
    have hpred := fun u' => hpp (u - n) u'
    rw [show n + (u - n) = u by omega] at hpred
    refine ⟨((hE _).mp hEu).1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hcl u hu1 _ (by omega) ((hpred _ hp).mpr ⟨ha, Or.inl rfl⟩), ha⟩
    · exact Finset.mem_filter.mpr ⟨hcl u hu1 _ (by omega) ((hpred _ hp).mpr ⟨hb, Or.inr rfl⟩), hb⟩
  have hinj : Set.InjOn g W := by
    intro u hu u' hu' he
    have h1 : n ≤ u := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2; omega
    have h2 : n ≤ u' := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).2; omega
    simp only [g, Prod.mk.injEq] at he
    have e1 := Nat.div_add_mod (u - n) n
    have e2 := Nat.div_add_mod (u' - n) n
    rw [he.1, he.2] at e1
    omega
  have hcard : ∀ T : Finset (ℕ × ℕ), (∀ u ∈ W, g u ∈ T) → W.card ≤ T.card := by
    intro T hT
    exact Finset.card_le_card_of_injOn g (by intro u hu; exact hT u hu) hinj
  have hWV : W.card ≤ V.card.choose 2 := by
    rw [← card_prs]
    refine hcard _ fun u hu => ?_
    obtain ⟨h1, h2, h3⟩ := hmap u hu
    exact mem_prs.mpr ⟨h2, h3, h1⟩
  have hJ := pkr_choose J
  have hmJ : V.card = J := by
    by_contra hne
    have h1 := Nat.choose_le_choose 2 (show V.card + 1 ≤ J by omega)
    have h2 := Nat.choose_succ_succ' V.card 1
    norm_num at h2
    omega
  refine ⟨V, hmJ.ge, hVlt, ?_⟩
  -- every pair of `V` is an edge
  have hedge : ∀ a ∈ V, ∀ b ∈ V, a < b → ent rows a b = pos ∧ ent rows b a = pos := by
    intro a ha b hb hab
    have hbn := hVlt b hb
    by_contra hne
    have hab' : (a, b) ∈ prs V := mem_prs.mpr ⟨ha, hb, hab⟩
    have hle : W.card ≤ ((prs V).erase (a, b)).card := by
      refine hcard _ fun u hu => ?_
      obtain ⟨h1, h2, h3⟩ := hmap u hu
      refine Finset.mem_erase.mpr ⟨fun he => hne ?_, mem_prs.mpr ⟨h2, h3, h1⟩⟩
      simp only [g, Prod.mk.injEq] at he
      have hE' := (Finset.mem_filter.mp hu).2
      have e := Nat.div_add_mod (u - n) n
      rw [he.1, he.2] at e
      rw [hE, ← e, Nat.mul_comm n a, pkr_div n _ _ hbn, pkr_mod n _ _ hbn] at hE'
      exact hE'.2
    rw [Finset.card_erase_of_mem hab', card_prs] at hle
    have hpos : 0 < V.card.choose 2 := by
      rw [← card_prs]; exact Finset.card_pos.mpr ⟨_, hab'⟩
    rw [hmJ] at hle hpos
    omega
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (hedge i hi j hj h).1
  · exact (hedge j hj i hi h).2

/-- **CLIQUE ↔ PARTIALLY ORDERED KNAPSACK** on the instance `POKI x`. -/
theorem clique_iff_pok (x : List SatSym) : CliqueLang x ↔ POKLang (POKI x) := by
  unfold CliqueLang POKLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have h0 : POKI x = [] := by unfold POKI; rw [hx]
    rw [h0]
    exact ⟨False.elim, fun h => h⟩
  · rw [pkr_clauses x kr rows hx]
    dsimp only
    simp only [List.length_replicate]
    constructor
    · rintro ⟨S, hk, hS, hc⟩
      obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq hk
      obtain ⟨U, h1, h2, h3, h4⟩ := pkr_forward rows S' (fun i hi => hS i (hS'S hi))
        (fun i hi j hj => hc i (hS'S hi) j (hS'S hj))
      exact ⟨U, h1, h2, hS' ▸ h3, hS' ▸ h4⟩
    · rintro ⟨U, h1, h2, h3, h4⟩
      exact pkr_backward rows _ U h1 h2 h3 h4

end Pnp.Karp.POKnap
