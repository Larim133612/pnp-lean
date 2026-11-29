import Pnp.Karp.PCSRedB

/-!
# CLIQUE ↔ PRECEDENCE CONSTRAINED SCHEDULING on `PCSI x`

`clique_iff_pcs`.  Forward: for a `J`-subset `T` of a clique, slot `0` holds `T` and `X₁`,
slot `1` the other vertices, the `J(J-1)/2` edge tasks inside `T` and `X₂`, slot `2` the
remaining pair tasks and `X₃`.  Backward (`pr_backward`): the dummy layers are forced into the
slots `0, 1, 2`, so at most `J` vertices are in slot `0`, at least `J(J-1)/2` pair tasks are
outside slot `2`, and these are edges between vertices of slot `0`.
-/

namespace Pnp.Karp.PCS

open Pnp.CookLevin SatSym Pnp.Karp.POKnap Pnp.Karp.Clique
open Pnp.Karp.CommonSub (prs mem_prs card_prs)

theorem pr_forward (rows : List (List SatSym)) (J : ℕ) (T : Finset ℕ) (hTJ : T.card = J)
    (hT : ∀ i ∈ T, i < rows.length)
    (hcl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (rows.getD i []).getD j zero = pos) :
    ∃ σ : ℕ → ℕ, (∀ j < (pcsTasks rows J).length, σ j < 3) ∧
      (∀ s, ((List.range (pcsTasks rows J).length).filter fun j => σ j = s).length ≤
        pM rows.length) ∧
      ∀ j < (pcsTasks rows J).length, ∀ i < (pcsTasks rows J).length,
        ent (pcsTasks rows J) j i = pos → σ i < σ j := by
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  have hJ : J ≤ n := by
    rw [← hTJ, ← hn]
    calc T.card ≤ (Finset.range rows.length).card :=
          Finset.card_le_card fun i hi => Finset.mem_range.mpr (hT i hi)
      _ = _ := Finset.card_range _
  obtain ⟨d1, h1⟩ : ∃ d, pM n - c1 n J = d := ⟨_, rfl⟩
  obtain ⟨d2, h2⟩ : ∃ d, pM n - c2 n J = d := ⟨_, rfl⟩
  obtain ⟨d3, h3⟩ : ∃ d, pM n - c3 n J = d := ⟨_, rfl⟩
  have hR := pr_ent rows J n d1 d2 d3 hn h1 h2 h3
  have hN : (pcsTasks rows J).length = n + n * n + d1 + d2 + d3 := by
    rw [pr_len, hn, h1, h2, h3]
  rw [hN, hn]
  rw [hn] at hT
  have hE : ∀ a b, b < n → (isE rows (a * n + b) ↔ a < b ∧ ent rows a b = pos ∧
    ent rows b a = pos) := fun a b hb => pr_isE rows n a b hn hb
  have hLn := pr_L_le n J hJ
  have hLc : J * (J - 1) / 2 = J.choose 2 := pr_choose J
  obtain ⟨L, hL⟩ : ∃ L, J * (J - 1) / 2 = L := ⟨_, rfl⟩
  rw [hL] at hLn hLc
  have hM : pM n = n + n * n + 1 := rfl
  simp only [c1, c2, c3, hL, hM] at h1 h2 h3
  rw [hM]
  set b1 := n + n * n with hb1
  -- the edge pairs inside `T`
  set E := (prs T).image (fun q => q.1 * n + q.2) with hEdef
  have hEmem : ∀ p, p ∈ E ↔ p < n * n ∧ isE rows p ∧ p / n ∈ T ∧ p % n ∈ T := by
    intro p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e1, e2, e3⟩ := mem_prs.mp hq
      have hb := hT _ e2
      rw [pkr_div n _ _ hb, pkr_mod n _ _ hb, hE _ _ hb]
      exact ⟨pkr_code_lt n _ _ (hT _ e1) hb, ⟨e3, hcl _ e1 _ e2 (by omega),
        hcl _ e2 _ e1 (by omega)⟩, e1, e2⟩
    · rintro ⟨_, h2, h3, h4⟩
      have : p / n < p % n := by unfold isE at h2; rw [hn] at h2; exact h2.1
      refine Finset.mem_image.mpr ⟨(p / n, p % n), mem_prs.mpr ⟨h3, h4, this⟩, ?_⟩
      dsimp only
      rw [Nat.mul_comm]; exact Nat.div_add_mod p n
  have hEcard : E.card = L := by
    rw [Finset.card_image_of_injOn, card_prs, hTJ, hLc]
    intro q hq q' hq' he
    have h2 := hT _ (mem_prs.mp hq).2.1
    have h2' := hT _ (mem_prs.mp hq').2.1
    have he : q.1 * n + q.2 = q'.1 * n + q'.2 := he
    have e1 := pkr_div n q.1 q.2 h2
    have e2 := pkr_mod n q.1 q.2 h2
    rw [he, pkr_div n _ _ h2'] at e1
    rw [he, pkr_mod n _ _ h2'] at e2
    exact Prod.ext e1.symm e2.symm
  have hEsub : E ⊆ Finset.range (n * n) := fun p hp =>
    Finset.mem_range.mpr ((hEmem p).mp hp).1
  let σ : ℕ → ℕ := fun j => if j < n then (if j ∈ T then 0 else 1) else
    if j < b1 then (if j - n ∈ E then 1 else 2) else if j < b1 + d1 then 0 else
    if j < b1 + d1 + d2 then 1 else 2
  refine ⟨σ, fun j _ => by simp only [σ]; split_ifs <;> omega, ?_, ?_⟩
  · intro s
    rw [pr_filter_card]
    have hsub : (Finset.range (b1 + d1 + d2 + d3)).filter (σ · = s) ⊆
        (if s = 0 then T ∪ Finset.Ico b1 (b1 + d1) else if s = 1 then
          (Finset.range n \ T) ∪ E.image (n + ·) ∪ Finset.Ico (b1 + d1) (b1 + d1 + d2) else
          if s = 2 then (Finset.range (n * n) \ E).image (n + ·) ∪
            Finset.Ico (b1 + d1 + d2) (b1 + d1 + d2 + d3) else ∅) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      have hj1 := Finset.mem_range.mp hj1
      simp only [σ] at hj2
      have hn' : n ≤ j → j < b1 → n + (j - n) = j := fun _ _ => by omega
      split_ifs at hj2 with c1 c2 c3 c4 c5 <;> subst hj2 <;> simp only [if_true, if_false,
        one_ne_zero, zero_ne_one, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, Finset.mem_union,
        Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] <;>
        first
        | omega
        | exact Or.inl c2
        | exact Or.inl (Or.inl ⟨c1, c2⟩)
        | exact Or.inl (Or.inr ⟨j - n, ‹j - n ∈ E›, by omega⟩)
        | exact Or.inl ⟨j - n, ⟨by omega, ‹j - n ∉ E›⟩, by omega⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    have hTs : T ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hT i hi)
    split_ifs
    · refine le_trans (Finset.card_union_le _ _) ?_
      rw [hTJ, Nat.card_Ico]; omega
    · refine le_trans (Finset.card_union_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
      have := Finset.card_image_le (s := E) (f := (n + ·))
      rw [Finset.card_sdiff_of_subset hTs, Finset.card_range, hTJ, Nat.card_Ico]
      omega
    · refine le_trans (Finset.card_union_le _ _) ?_
      have := Finset.card_image_le (s := Finset.range (n * n) \ E) (f := (n + ·))
      rw [Finset.card_sdiff_of_subset hEsub, Finset.card_range, hEcard] at this
      rw [Nat.card_Ico]
      omega
    · simp
  · intro j hj i hi h
    rw [hR] at h
    rcases h with ⟨hj0, hj1, hif⟩ | ⟨hj0, hj1, hi0, hi1⟩ | ⟨hj0, hj1, hi0, hi1⟩
    · split_ifs at hif with hEp
      · have hiT : j - n ∈ E → i ∈ T := fun h => by
          obtain ⟨_, _, a, b⟩ := (hEmem _).mp h
          rcases hif.2 with rfl | rfl <;> assumption
        have := hif.1
        simp only [σ]
        split_ifs <;> first | omega | (exfalso; exact ‹i ∉ T› (hiT ‹_›))
      · have hnE : j - n ∉ E := fun h => hEp ((hEmem _).mp h).2.1
        simp only [σ]
        split_ifs <;> omega
    · simp only [σ]; split_ifs <;> omega
    · simp only [σ]; split_ifs <;> omega

/-- **CLIQUE ↔ PRECEDENCE CONSTRAINED SCHEDULING** on the instance `PCSI x`. -/
theorem clique_iff_pcs (x : List SatSym) : CliqueLang x ↔ PCSLang (PCSI x) := by
  unfold CliqueLang PCSLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have h0 : PCSI x = pcsNo := by unfold PCSI; rw [hx]
    rw [h0, pr_clauses_no]
    exact ⟨False.elim, fun ⟨σ, h, _⟩ => absurd (h 0 (by simp)) (by simp)⟩
  · dsimp only
    by_cases hk : rows.length < kr.length
    · have h0 : PCSI x = pcsNo := by unfold PCSI; rw [hx]; dsimp only; rw [if_pos hk]
      rw [h0, pr_clauses_no]
      refine ⟨fun ⟨S, h1, h2, _⟩ => ?_, fun ⟨σ, h, _⟩ => absurd (h 0 (by simp)) (by simp)⟩
      have : S.card ≤ rows.length := by
        calc S.card ≤ (Finset.range rows.length).card :=
              Finset.card_le_card fun i hi => Finset.mem_range.mpr (h2 i hi)
          _ = _ := Finset.card_range _
      omega
    · rw [pr_clauses x kr rows hx (by omega)]
      dsimp only
      simp only [List.length_replicate, List.length_cons, List.length_nil]
      constructor
      · rintro ⟨S, hk', hS, hc⟩
        obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hk'
        exact pr_forward rows _ T hT (fun i hi => hS i (hTS hi))
          (fun i hi j hj => hc i (hTS hi) j (hTS hj))
      · rintro ⟨σ, h1, h2, h3⟩
        exact pr_backward rows _ (by omega) σ h1 h2 h3

end Pnp.Karp.PCS
