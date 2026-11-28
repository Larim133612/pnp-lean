import Pnp.Karp.CommonSub

/-!
# LARGEST COMMON SUBGRAPH: correctness of the reduction from CLIQUE
-/

namespace Pnp.Karp.CommonSub

open Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The pairs `i < j` of elements of `T`. -/
def prs (T : Finset ℕ) : Finset (ℕ × ℕ) := (T ×ˢ T).filter fun p => p.1 < p.2

theorem mem_prs {T : Finset ℕ} {p : ℕ × ℕ} : p ∈ prs T ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 := by
  simp [prs, and_assoc]

theorem card_prs (T : Finset ℕ) : (prs T).card = T.card.choose 2 := by
  induction T using Finset.induction_on_max with
  | empty => simp [prs]
  | insert a s ha ih =>
    have hns : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have heq : prs (insert a s) = prs s ∪ s.image (fun b => (b, a)) := by
      ext ⟨x, y⟩
      simp only [mem_prs, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hx | hx, hy | hy, hxy⟩
        · omega
        · subst hx; exact absurd (ha y hy) (by omega)
        · exact Or.inr ⟨x, hx, rfl, hy.symm⟩
        · exact Or.inl ⟨hx, hy, hxy⟩
      · rintro (⟨hx, hy, hxy⟩ | ⟨b, hb, rfl, rfl⟩)
        · exact ⟨Or.inr hx, Or.inr hy, hxy⟩
        · exact ⟨Or.inr hb, Or.inl rfl, ha b hb⟩
    have hdis : Disjoint (prs s) (s.image (fun b => (b, a))) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at hb
      rw [mem_prs] at h1
      exact hns (hb.2 ▸ h1.2.1)
    rw [heq, Finset.card_union_of_disjoint hdis, ih, Finset.card_image_of_injOn,
      Finset.card_insert_of_notMem hns, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    intro b _ c _ h
    simpa using h

theorem length_g2Rows (k n : ℕ) : (g2Rows k n).length = n := by
  simp only [g2Rows, List.length_append, List.length_replicate]; omega

theorem ent_g2 (k n a b : ℕ) : ent (g2Rows k n) a b = pos ↔ a < min k n ∧ b < k := by
  unfold ent g2Rows
  by_cases ha : a < min k n
  · rw [List.getD_append _ _ _ _ (by simpa using ha)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, ha]
    split_ifs <;> simp_all
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, ha]
    split_ifs <;> simp

theorem adj_g2 (k n a b : ℕ) : adj (g2Rows k n) a b ↔ a < min k n ∧ b < min k n := by
  unfold adj; rw [ent_g2, ent_g2]; omega

theorem csr_clauses (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) :
    clauses (csT x) = List.replicate (kr.length * (kr.length - 1) / 2) zero ::
      List.replicate rows.length zero :: (rows ++ g2Rows kr.length rows.length) := by
  have hrows : ∀ r ∈ rows, sep ∉ r := fun r hr => sep_not_mem_clauses x r (by rw [hx]; simp [hr])
  unfold csT; rw [hx]; dsimp only
  refine clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, List.mem_append, g2Rows, List.mem_replicate] at hc
  rcases hc with rfl | rfl | hc | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · exact hrows c hc
  · simp [List.mem_replicate]
  · simp

theorem csr_generic (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) (hn : rows ≠ []) : CliqueLang x ↔ CSLang (csT x) := by
  unfold CliqueLang CSLang
  rw [csr_clauses x kr rows hx, hx]
  dsimp only
  simp only [List.length_replicate, List.length_append, length_g2Rows, List.take_left',
    List.drop_left', adj_g2]
  have hn0 : 0 < rows.length := List.length_pos_iff.mpr hn
  generalize kr.length = k
  generalize hN : rows.length = n at hn0
  rw [← Nat.choose_two_right]
  constructor
  · rintro ⟨S, hk, hS, hp⟩
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hk
    have hTn : T ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hS i (hTS hi))
    have hkn : k ≤ n := by simpa [hT] using Finset.card_le_card hTn
    have hC : (Finset.range n \ T).card = n - k := by
      rw [Finset.card_sdiff_of_subset hTn, Finset.card_range, hT]
    let eT := T.orderIsoOfFin hT
    let eC := (Finset.range n \ T).orderIsoOfFin hC
    let f : ℕ → ℕ := fun i => if h : i ∈ T then (eT.symm ⟨i, h⟩ : ℕ) else
      if h' : i ∈ Finset.range n \ T then k + (eC.symm ⟨i, h'⟩ : ℕ) else 0
    have hfT : ∀ i (h : i ∈ T), f i = (eT.symm ⟨i, h⟩ : ℕ) := fun i h => by simp [f, h]
    have hfC : ∀ i (h : i ∈ Finset.range n \ T), f i = k + (eC.symm ⟨i, h⟩ : ℕ) := fun i h => by
      have : i ∉ T := (Finset.mem_sdiff.mp h).2
      simp only [f]; rw [dif_neg this, dif_pos h]
    have hfk : ∀ i ∈ T, f i < k := fun i h => by rw [hfT i h]; exact (eT.symm ⟨i, h⟩).isLt
    have hmem : ∀ i < n, i ∉ T → i ∈ Finset.range n \ T := fun i hi h =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, h⟩
    refine ⟨rfl.trans (by omega), f, ?_, ?_, prs T, ?_, ?_⟩
    · intro i hi
      by_cases h : i ∈ T
      · exact lt_of_lt_of_le (hfk i h) hkn
      · rw [hfC i (hmem i hi h)]; have := (eC.symm ⟨i, hmem i hi h⟩).isLt; omega
    · intro i hi j hj hij
      by_cases h1 : i ∈ T <;> by_cases h2 : j ∈ T
      · rw [hfT i h1, hfT j h2] at hij
        have := eT.symm.injective (Fin.ext hij)
        exact congrArg Subtype.val this
      · rw [hfT i h1, hfC j (hmem j hj h2)] at hij
        have := (eT.symm ⟨i, h1⟩).isLt; omega
      · rw [hfC i (hmem i hi h1), hfT j h2] at hij
        have := (eT.symm ⟨j, h2⟩).isLt; omega
      · rw [hfC i (hmem i hi h1), hfC j (hmem j hj h2)] at hij
        have := eC.symm.injective (Fin.ext (Nat.add_left_cancel hij))
        exact congrArg Subtype.val this
    · rw [card_prs, hT]
    · intro p hp'
      rw [mem_prs] at hp'
      obtain ⟨h1, h2, h12⟩ := hp'
      refine ⟨h12, hS _ (hTS h2), ⟨hp _ (hTS h1) _ (hTS h2) (by omega),
        hp _ (hTS h2) _ (hTS h1) (by omega)⟩, ?_, ?_⟩
      · have := hfk _ h1; omega
      · have := hfk _ h2; omega
  · rintro ⟨-, f, hf, hinj, E, hE, hp⟩
    by_cases hk1 : k ≤ 1
    · refine ⟨Finset.range k, by simp, fun i hi => by simp at hi; omega, ?_⟩
      intro i hi j hj hij; simp at hi hj; omega
    let T := (Finset.range n).filter fun i => f i < min k n
    have hET : E ⊆ prs T := fun p hp' => by
      obtain ⟨h12, h2, -, h1', h2'⟩ := hp p hp'
      exact mem_prs.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h2'⟩, h12⟩
    have hTk : T.card ≤ k := by
      have := Finset.card_le_card_of_injOn f (s := T) (t := Finset.range (min k n))
        (fun i hi => by simp only [Finset.coe_filter, T] at hi; simpa using hi.2)
        (fun i hi j hj hij => by
          simp only [Finset.coe_filter, T, Finset.mem_range, Set.mem_setOf_eq] at hi hj
          exact hinj i hi.1 j hj.1 hij)
      simp at this; omega
    have hc : k.choose 2 ≤ T.card.choose 2 := by
      have := Finset.card_le_card hET; rw [card_prs] at this; omega
    have hTk' : T.card = k := by
      by_contra hne
      have h1 : T.card.choose 2 ≤ (k - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have h2 : k.choose 2 = (k - 1).choose 1 + (k - 1).choose 2 := by
        have := Nat.choose_succ_succ' (k - 1) 1
        rw [show k - 1 + 1 = k by omega] at this; exact this
      rw [Nat.choose_one_right] at h2
      omega
    have hEq : E = prs T := Finset.eq_of_subset_of_card_le hET (by rw [card_prs, hTk']; omega)
    refine ⟨T, hTk'.ge, fun i hi => ?_, ?_⟩
    · simpa [T] using (Finset.mem_filter.mp hi).1
    · intro i hi j hj hij
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := (hp (i, j) (hEq ▸ mem_prs.mpr ⟨hi, hj, h⟩)).2.2.1
        exact this.1
      · have := (hp (j, i) (hEq ▸ mem_prs.mpr ⟨hj, hi, h⟩)).2.2.1
        exact this.2

theorem sat_iff_cs (w : List SatSym) : SATLang w ↔ CSLang (CSI w) :=
  (sat_iff_clique w).trans (csr_generic (G w) _ _ (clauses_G w) (by simp [gRows]))

end Pnp.Karp.CommonSub
