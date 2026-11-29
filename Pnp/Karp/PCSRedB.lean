import Pnp.Karp.PCSRedA
import Pnp.Karp.POKnapRed

/-!
# PRECEDENCE CONSTRAINED SCHEDULING: the precedence relation of `pcsTasks rows J`
and the backward direction (a schedule gives a `J`-clique)
-/

namespace Pnp.Karp.PCS

open Pnp.CookLevin SatSym Pnp.Karp.POKnap
open Pnp.Karp.CommonSub (prs mem_prs card_prs)

/-- The precedence relation of `pcsTasks rows J`, with `b₁ = n + n²` and dummy sizes `d₁, d₂`. -/
theorem pr_ent (rows : List (List SatSym)) (J n d1 d2 d3 : ℕ) (hn : rows.length = n)
    (h1 : pM n - c1 n J = d1) (h2 : pM n - c2 n J = d2) (h3 : pM n - c3 n J = d3) (j i : ℕ) :
    ent (pcsTasks rows J) j i = pos ↔
      (n ≤ j ∧ j < n + n * n ∧ (if isE rows (j - n) then i < n ∧ (i = (j - n) / n ∨
          i = (j - n) % n) else i = n + n * n + d1)) ∨
      (n + n * n + d1 ≤ j ∧ j < n + n * n + d1 + d2 ∧ n + n * n ≤ i ∧ i < n + n * n + d1) ∨
      (n + n * n + d1 + d2 ≤ j ∧ j < n + n * n + d1 + d2 + d3 ∧ n + n * n + d1 ≤ i ∧
        i < n + n * n + d1 + d2) := by
  unfold ent
  subst hn
  by_cases hj0 : j < rows.length
  · rw [pr_row_vert rows J j hj0, pr_getD_nil]
    constructor
    · intro h; cases h
    · intro h; omega
  by_cases hj1 : j < rows.length + rows.length * rows.length
  · obtain ⟨p, rfl⟩ : ∃ p, j = rows.length + p := ⟨j - rows.length, by omega⟩
    rw [pr_row_pair rows J p (by omega), Nat.add_sub_cancel_left]
    unfold pairRow
    split_ifs with hE
    · rw [pr_getD_tRow]
      constructor
      · intro h; exact Or.inl ⟨by omega, hj1, h⟩
      · rintro (⟨_, _, h⟩ | h | h)
        · exact h
        · omega
        · omega
    · rw [show [pos] = List.replicate 1 pos from rfl, pr_getD_rep2, ← h1]
      simp only [c1]
      constructor
      · intro h; exact Or.inl ⟨by omega, hj1, by omega⟩
      · rintro (⟨_, _, h⟩ | h | h)
        · omega
        · omega
        · omega
  by_cases hj2 : j < rows.length + rows.length * rows.length + d1
  · obtain ⟨k, rfl⟩ : ∃ k, j = rows.length + rows.length * rows.length + k :=
      ⟨j - (rows.length + rows.length * rows.length), by omega⟩
    rw [pr_row_x1 rows J k (by omega), pr_getD_nil]
    constructor
    · intro h; cases h
    · intro h; omega
  by_cases hj3 : j < rows.length + rows.length * rows.length + d1 + d2
  · obtain ⟨k, rfl⟩ : ∃ k, j = rows.length + rows.length * rows.length + d1 + k :=
      ⟨j - (rows.length + rows.length * rows.length + d1), by omega⟩
    rw [← h1, pr_row_x2 rows J k (by omega), pr_getD_rep2, h1]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨by omega, by omega, h.1, h.2⟩)
    · rintro (h | h | h) <;> omega
  by_cases hj4 : j < rows.length + rows.length * rows.length + d1 + d2 + d3
  · obtain ⟨k, rfl⟩ : ∃ k, j = rows.length + rows.length * rows.length + d1 + d2 + k :=
      ⟨j - (rows.length + rows.length * rows.length + d1 + d2), by omega⟩
    rw [← h1, ← h2, pr_row_x3 rows J k (by omega), pr_getD_rep2, h1, h2]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨by omega, by omega, h.1, h.2⟩)
    · rintro (h | h | h) <;> omega
  · rw [List.getD_eq_default (pcsTasks rows J) [] (by rw [pr_len, h1, h2, h3]; omega), pr_getD_nil]
    constructor
    · intro h; cases h
    · intro h; omega


theorem pr_choose (J : ℕ) : J * (J - 1) / 2 = J.choose 2 := by
  rw [Nat.choose_two_right]

theorem pr_L_le (n J : ℕ) (hJ : J ≤ n) : J * (J - 1) / 2 ≤ n * n :=
  le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul hJ (by omega))

theorem pr_filter_card (N s : ℕ) (σ : ℕ → ℕ) :
    ((List.range N).filter fun j => σ j = s).length = ((Finset.range N).filter (σ · = s)).card :=
  rfl

theorem pr_isE (rows : List (List SatSym)) (n a b : ℕ) (hn : rows.length = n) (hb : b < n) :
    isE rows (a * n + b) ↔ a < b ∧ ent rows a b = pos ∧ ent rows b a = pos := by
  unfold isE; rw [hn, pkr_div n a b hb, pkr_mod n a b hb]

theorem pr_backward (rows : List (List SatSym)) (J : ℕ) (hJ : J ≤ rows.length) (σ : ℕ → ℕ)
    (hd : ∀ j < (pcsTasks rows J).length, σ j < 3)
    (hc : ∀ s, ((List.range (pcsTasks rows J).length).filter fun j => σ j = s).length ≤
      pM rows.length)
    (hp : ∀ j < (pcsTasks rows J).length, ∀ i < (pcsTasks rows J).length,
      ent (pcsTasks rows J) j i = pos → σ i < σ j) :
    ∃ S : Finset ℕ, J ≤ S.card ∧ (∀ i ∈ S, i < rows.length) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (rows.getD i []).getD j zero = pos := by
  -- small `J`: any `J` vertices
  by_cases hJ1 : J ≤ 1
  · refine ⟨Finset.range J, by simp, fun i hi => by simp at hi; omega, ?_⟩
    intro i hi j hj hij
    simp at hi hj; omega
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  obtain ⟨d1, h1⟩ : ∃ d, pM n - c1 n J = d := ⟨_, rfl⟩
  obtain ⟨d2, h2⟩ : ∃ d, pM n - c2 n J = d := ⟨_, rfl⟩
  obtain ⟨d3, h3⟩ : ∃ d, pM n - c3 n J = d := ⟨_, rfl⟩
  have hR := pr_ent rows J n d1 d2 d3 hn h1 h2 h3
  have hN : (pcsTasks rows J).length = n + n * n + d1 + d2 + d3 := by
    rw [pr_len, hn, h1, h2, h3]
  rw [hN] at hd hc hp
  rw [hn] at hJ hc ⊢
  have hE : ∀ a b, b < n → (isE rows (a * n + b) ↔ a < b ∧ ent rows a b = pos ∧
    ent rows b a = pos) := fun a b hb => pr_isE rows n a b hn hb
  have hE' : ∀ p, isE rows p → p / n < p % n := by
    intro p h; unfold isE at h; rw [hn] at h; exact h.1
  have hLn := pr_L_le n J hJ
  obtain ⟨L, hL⟩ : ∃ L, J * (J - 1) / 2 = L := ⟨_, rfl⟩
  rw [hL] at hLn
  have hM : pM n = n + n * n + 1 := rfl
  simp only [c1, c2, c3, hL, hM] at h1 h2 h3
  have hn0 : 0 < n := by omega
  have hc' : ∀ s, ((Finset.range (n + n * n + d1 + d2 + d3)).filter (σ · = s)).card ≤
      n + n * n + 1 := fun s => by rw [← pr_filter_card, ← hM]; exact hc s
  set b1 := n + n * n with hb1
  set N := b1 + d1 + d2 + d3 with hNdef
  -- the dummy layers
  have hx2 : σ (b1 + d1) = 1 := by
    have e1 := hp (b1 + d1) (by omega) b1 (by omega) ((hR _ _).mpr (Or.inr (Or.inl
      ⟨by omega, by omega, by omega, by omega⟩)))
    have e2 := hp (b1 + d1 + d2) (by omega) (b1 + d1) (by omega) ((hR _ _).mpr (Or.inr (Or.inr
      ⟨by omega, by omega, by omega, by omega⟩)))
    have e3 := hd (b1 + d1 + d2) (by omega)
    omega
  have hx1 : ∀ j, b1 ≤ j → j < b1 + d1 → σ j = 0 := by
    intro j hj hj'
    have := hp (b1 + d1) (by omega) j (by omega) ((hR _ _).mpr (Or.inr (Or.inl
      ⟨by omega, by omega, hj, hj'⟩)))
    omega
  have hx3 : ∀ j, b1 + d1 + d2 ≤ j → j < N → σ j = 2 := by
    intro j hj hj'
    have := hp j (by omega) (b1 + d1) (by omega) ((hR _ _).mpr (Or.inr (Or.inr
      ⟨hj, hj', by omega, by omega⟩)))
    have := hd j (by omega)
    omega
  -- pair tasks
  have hpair : ∀ p < n * n, σ (n + p) ≠ 2 → isE rows p ∧ σ (p / n) = 0 ∧ σ (p % n) = 0 := by
    intro p hp' hne
    have hlt := hd (n + p) (by omega)
    have hq : p / n < n := (Nat.div_lt_iff_lt_mul hn0).mpr hp'
    have hr : p % n < n := Nat.mod_lt _ hn0
    by_cases hEp : isE rows p
    · have hR' : ∀ i, i < n → (i = p / n ∨ i = p % n) → ent (pcsTasks rows J) (n + p) i = pos :=
        fun i hi hi' => (hR _ _).mpr (Or.inl ⟨by omega, by omega, by
          rw [Nat.add_sub_cancel_left, if_pos hEp]; exact ⟨hi, hi'⟩⟩)
      have e1 := hp (n + p) (by omega) (p / n) (by omega) (hR' _ hq (Or.inl rfl))
      have e2 := hp (n + p) (by omega) (p % n) (by omega) (hR' _ hr (Or.inr rfl))
      exact ⟨hEp, by omega, by omega⟩
    · have := hp (n + p) (by omega) (b1 + d1) (by omega) ((hR _ _).mpr (Or.inl ⟨by omega,
        by omega, by rw [Nat.add_sub_cancel_left, if_neg hEp]⟩))
      omega
  -- slot 0
  set V := (Finset.range n).filter (σ · = 0) with hV
  have hVlt : ∀ i ∈ V, i < n := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hm : V.card ≤ J := by
    have hsub : V ∪ Finset.Ico b1 (b1 + d1) ⊆ (Finset.range N).filter (σ · = 0) := by
      intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨by simp at h1 ⊢; omega, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_filter.mpr ⟨by simp; omega, hx1 j h1 h2⟩
    have hdis : Disjoint V (Finset.Ico b1 (b1 + d1)) := by
      rw [Finset.disjoint_left]; intro j hj hj'
      have := hVlt j hj; have := (Finset.mem_Ico.mp hj').1; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Ico] at this
    have := hc' 0
    omega
  -- slot 2
  set A := (Finset.range b1).filter (σ · = 2) with hA
  have hA2 : A.card ≤ n * n - L := by
    have hsub : A ∪ Finset.Ico (b1 + d1 + d2) N ⊆ (Finset.range N).filter (σ · = 2) := by
      intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨by simp at h1 ⊢; omega, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_filter.mpr ⟨by simp; omega, hx3 j h1 h2⟩
    have hdis : Disjoint A (Finset.Ico (b1 + d1 + d2) N) := by
      rw [Finset.disjoint_left]; intro j hj hj'
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have := (Finset.mem_Ico.mp hj').1; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Ico] at this
    have := hc' 2
    omega
  -- the pair tasks outside slot 2
  set W := (Finset.range (n * n)).filter (fun p => σ (n + p) ≠ 2) with hW
  have hWL : L ≤ W.card := by
    have h0 := Finset.card_filter_add_card_filter_not (s := Finset.range b1) (σ · = 2)
    have hsub : (Finset.range b1).filter (fun j => ¬ σ j = 2) ⊆
        Finset.range n ∪ W.image (n + ·) := by
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
      have h1 := Finset.mem_range.mp h1
      by_cases hjn : j < n
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hjn)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - n, ?_, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [show n + (j - n) = j by omega]; exact h2⟩
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [Finset.card_range] at this h0
    have := Finset.card_image_le (s := W) (f := (n + ·))
    rw [← hA] at h0
    omega
  have hWmem : ∀ p ∈ W, p < n * n ∧ isE rows p ∧ p / n ∈ V ∧ p % n ∈ V := by
    intro p hp'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp'
    have h1 := Finset.mem_range.mp h1
    obtain ⟨e1, e2, e3⟩ := hpair p h1 h2
    exact ⟨h1, e1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hn0).mpr h1), e2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn0), e3⟩⟩
  let g : ℕ → ℕ × ℕ := fun p => (p / n, p % n)
  have hinj : Set.InjOn g W := by
    intro u _ u' _ he
    simp only [g, Prod.mk.injEq] at he
    have e1 := Nat.div_add_mod u n
    have e2 := Nat.div_add_mod u' n
    rw [he.1, he.2] at e1
    omega
  have hcard : ∀ T : Finset (ℕ × ℕ), (∀ u ∈ W, g u ∈ T) → W.card ≤ T.card :=
    fun T hT => Finset.card_le_card_of_injOn g (by intro u hu; exact hT u hu) hinj
  have hWV : W.card ≤ V.card.choose 2 := by
    rw [← card_prs]
    refine hcard _ fun u hu => ?_
    obtain ⟨_, h2, h3, h4⟩ := hWmem u hu
    exact mem_prs.mpr ⟨h3, h4, hE' u h2⟩
  have hmJ : V.card = J := by
    by_contra hne
    have e1 := Nat.choose_le_choose 2 (show V.card + 1 ≤ J by omega)
    have e2 : (V.card + 1).choose 2 = V.card + V.card.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [← hL, pr_choose] at hWL
    have := Nat.choose_pos (show 2 ≤ J by omega)
    rcases Nat.eq_zero_or_pos V.card with h0 | h0
    · rw [h0, Nat.choose_zero_succ] at hWV; omega
    omega
  refine ⟨V, hmJ.ge, hVlt, ?_⟩
  have hedge : ∀ a ∈ V, ∀ b ∈ V, a < b → ent rows a b = pos ∧ ent rows b a = pos := by
    intro a ha b hb hab
    have hbn := hVlt b hb
    by_contra hne
    have hab' : (a, b) ∈ prs V := mem_prs.mpr ⟨ha, hb, hab⟩
    have hle : W.card ≤ ((prs V).erase (a, b)).card := by
      refine hcard _ fun u hu => ?_
      obtain ⟨_, h2, h3, h4⟩ := hWmem u hu
      refine Finset.mem_erase.mpr ⟨fun he => hne ?_, mem_prs.mpr ⟨h3, h4, hE' u h2⟩⟩
      simp only [g, Prod.mk.injEq] at he
      have e := Nat.div_add_mod u n
      rw [he.1, he.2, Nat.mul_comm] at e
      rw [← e, hE a b hbn] at h2
      exact h2.2
    rw [Finset.card_erase_of_mem hab', card_prs, hmJ] at hle
    rw [← hL, pr_choose] at hWL
    have hpos : 0 < V.card.choose 2 := by
      rw [← card_prs]; exact Finset.card_pos.mpr ⟨_, hab'⟩
    rw [hmJ] at hpos
    omega
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (hedge i hi j hj h).1
  · exact (hedge j hj i hi h).2
end Pnp.Karp.PCS
