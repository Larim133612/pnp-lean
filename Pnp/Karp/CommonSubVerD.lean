import Pnp.Karp.CommonSubVerC

/-!
# LARGEST COMMON SUBGRAPH ∈ NP: combinatorial lemmas for the certificate

* runs ↔ one-hot block codes of injective maps (`cs_map_of_runOK`, `cs_runOK_of_map`);
* the block code `cs_blk n f` of a map, the pattern `cs_pat n E` of an edge set;
* counting: `cs_cnt` is the number of counted entries (`cs_cnt_eq_card`), `cs_cnt_pat`.
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem cs_adj_comm (M : List (List SatSym)) (a b : ℕ) : adj M a b ↔ adj M b a := by
  unfold adj; exact And.comm

theorem cs_ent_take (M : List (List SatSym)) (n u v : ℕ) (hu : u < n) :
    ent (M.take n) u v = ent M u v := by
  unfold ent; congr 1
  simp [List.getD_eq_getElem?_getD, hu]

theorem cs_adj_take (M : List (List SatSym)) (n u v : ℕ) (hu : u < n) (hv : v < n) :
    adj (M.take n) u v ↔ adj M u v := by
  unfold adj; rw [cs_ent_take M n u v hu, cs_ent_take M n v u hv]

theorem cs_map_of_runOK {G : List (List SatSym)} {n : ℕ} {Y : Str} {P : List (List SatSym)}
    (H : cs_runOK G n Y P) :
    ∃ f : ℕ → ℕ, (∀ i < n, f i < n) ∧ (∀ i < n, ∀ j < n, f i = f j → i = j) ∧
      ∀ i < n, ∀ j < n, j ≠ i → ent P i j = pos → adj G (f i) (f j) := by
  have hex : ∀ i, i < n → ∃ u, (∀ v, (hv_B n Y i).getD v false = decide (v = u)) ∧
      (hv_Sacc n Y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi).1
  choose! f hf1 hf2 using hex
  have hlt : ∀ i < n, f i < n := by
    intro i hi
    have := hf1 i hi (f i)
    rw [hv_B_bit] at this
    simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
    exact this.1
  have hbit : ∀ i < n, ∀ v, (hv_B n Y i).getD v false = true ↔ v = f i := by
    intro i hi v; rw [hf1 i hi]; simp
  refine ⟨f, hlt, fun i hi j hj hij => ?_, fun i hi j hj hne hp => ?_⟩
  · by_contra hne
    wlog hji : j < i generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
    have hb : (hv_B n Y j).getD (f i) false = true := by rw [hf1 j hj, hij]; simp
    have := (hv_Sacc_bit n Y i (f i)).2 ⟨j, hji, hb⟩
    rw [hf2 i hi] at this
    exact absurd this (by simp)
  · obtain ⟨g1, g2⟩ := (H i hi).2 j hj hne hp
    obtain ⟨u, v, hu, hv, he⟩ := (hv_goS_iff _ _ _).1 g1
    rw [hbit i hi] at hu
    rw [hbit j hj] at hv
    subst hu hv
    obtain ⟨u', v', hu', hv', he'⟩ := (hv_goS_iff _ _ _).1 g2
    rw [hbit j hj] at hu'
    rw [hbit i hi] at hv'
    subst hu' hv'
    exact ⟨he, he'⟩

theorem cs_runOK_of_map {G : List (List SatSym)} {n : ℕ} {Y : Str} {P : List (List SatSym)}
    (f : ℕ → ℕ) (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hB : ∀ i < n, ∀ v, (hv_B n Y i).getD v false = decide (v = f i))
    (hadj : ∀ i < n, ∀ j < n, j ≠ i → ent P i j = pos → adj G (f i) (f j)) :
    cs_runOK G n Y P := by
  intro i hi
  refine ⟨?_, fun j hj hne hp => ?_⟩
  · rw [hv_permOk_iff]
    refine ⟨f i, hB i hi, ?_⟩
    rcases e : (hv_Sacc n Y i).getD (f i) false
    · rfl
    · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n Y i (f i)).1 e
      rw [hB i' (by omega), decide_eq_true_iff] at h'
      have := hinj i hi i' (by omega) h'
      omega
  · obtain ⟨a1, a2⟩ := hadj i hi j hj hne hp
    refine ⟨(hv_goS_iff _ _ _).2 ⟨f i, f j, by rw [hB i hi]; simp, by rw [hB j hj]; simp, a1⟩,
      (hv_goS_iff _ _ _).2 ⟨f j, f i, by rw [hB j hj]; simp, by rw [hB i hi]; simp, a2⟩⟩

/-- The block code of a map `f : [0, n) → [0, n)`. -/
def cs_blk (n : ℕ) (f : ℕ → ℕ) : Str := (List.range (n * n)).map fun p => decide (f (p / n) = p % n)

theorem cs_length_blk (n : ℕ) (f : ℕ → ℕ) : (cs_blk n f).length = n * n := by simp [cs_blk]

theorem cs_blk_bit (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < n) (Z : Str) :
    ∀ i < n, ∀ v, (hv_B n (cs_blk n f ++ Z) i).getD v false = decide (v = f i) := by
  intro i hi v
  rw [hv_B_bit]
  by_cases hv : v < n
  · have hp' : i * n + v < n * n := by nlinarith
    rw [List.getD_append _ _ _ _ (by rw [cs_length_blk]; exact hp')]
    simp only [cs_blk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
      Option.map_some, Option.getD_some]
    have hn0 : 0 < n := by omega
    rw [show (i * n + v) / n = i by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
        show (i * n + v) % n = v by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
    simp [hv, eq_comm]
  · have : f i < n := hf i hi
    simp only [hv, decide_false, Bool.false_and]
    symm; simp only [decide_eq_false_iff_not]; omega

/-- The pattern of an edge set `E` (both directions). -/
def cs_pat (n : ℕ) (E : Finset (ℕ × ℕ)) : List (List SatSym) :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if (i, j) ∈ E ∨ (j, i) ∈ E then pos else zero

theorem cs_pat_sep (n : ℕ) (E : Finset (ℕ × ℕ)) : ∀ r ∈ cs_pat n E, sep ∉ r := by
  intro r hr
  simp only [cs_pat, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp only [List.mem_map, List.mem_range, not_exists, not_and]
  intro j _; split_ifs <;> simp

theorem cs_length_pat_word (n : ℕ) (E : Finset (ℕ × ℕ)) :
    ((cs_pat n E).flatMap (· ++ [sep])).length = n * (n + 1) := by
  rw [← sum_length_le]
  have e : (cs_pat n E).map List.length = List.replicate n n := by
    simp only [cs_pat, List.map_map]
    rw [List.eq_replicate_iff]
    simp
  rw [e, List.sum_replicate, smul_eq_mul]
  simp [cs_pat]; ring

theorem cs_ent_pat (n : ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) :
    ent (cs_pat n E) i j = if i < n ∧ j < n ∧ ((i, j) ∈ E ∨ (j, i) ∈ E) then pos else zero := by
  unfold ent cs_pat
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp [List.getD_eq_getElem?_getD, hi, hj]
    · simp [List.getD_eq_getElem?_getD, hi, hj]
  · simp [List.getD_eq_getElem?_getD, hi]

/-- The counted entries. -/
def cs_D (n : ℕ) (P : List (List SatSym)) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.2 ≠ p.1 ∧ ent P p.1 p.2 = pos)

theorem cs_cnt_eq_card (n : ℕ) (P : List (List SatSym)) : cs_cnt n P = (cs_D n P).card := by
  rw [cs_D, Finset.card_filter, Finset.sum_product]; rfl

theorem cs_cnt_pat (n : ℕ) (E : Finset (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n) :
    cs_cnt n (cs_pat n E) = 2 * E.card := by
  have hD : cs_D n (cs_pat n E) = E ∪ E.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [cs_D, Finset.mem_filter, Finset.mem_product, Finset.mem_range, cs_ent_pat,
      Finset.mem_union, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj⟩, hne, h⟩
      split_ifs at h with hc
      · rcases hc.2.2 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨j, i, h1, rfl, rfl⟩
    · rintro (h1 | ⟨a, b, h1, rfl, rfl⟩)
      · have := hE _ h1
        simp only at this
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        try rw [if_pos ⟨by omega, by omega, Or.inl h1⟩]
      · have := hE _ h1
        simp only at this
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        rw [if_pos ⟨by omega, by omega, Or.inr h1⟩]
  rw [cs_cnt_eq_card, hD, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
    Prod.swap_injective]
  · ring
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    have h1 := hE _ hp
    have h2 := hE _ hq'
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega

/-- An injective map of `[0, n)` into itself has an inverse. -/
theorem cs_inv (n : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n, g i < n)
    (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j) :
    ∃ h : ℕ → ℕ, (∀ v < n, h v < n ∧ g (h v) = v) ∧ ∀ i < n, h (g i) = i := by
  have hsub : (Finset.range n).image g ⊆ Finset.range n := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_range] at hi ⊢
    exact hg i hi
  have hcard : ((Finset.range n).image g).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hinj i (by simpa using hi) j (by simpa using hj) e
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hex : ∀ v, v < n → ∃ i, i < n ∧ g i = v := by
    intro v hv
    have : v ∈ (Finset.range n).image g := by rw [heq]; simpa using hv
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    exact ⟨i, by simpa using hi, e⟩
  choose! h hh1 hh2 using hex
  refine ⟨h, fun v hv => ⟨hh1 v hv, hh2 v hv⟩, fun i hi => ?_⟩
  exact hinj _ (hh1 _ (hg i hi)) _ hi (hh2 _ (hg i hi))


/-- The unordered images `{g i, g j}` of the pairs of `D`: at most two pairs per image. -/
theorem cs_card_image (n : ℕ) (D : Finset (ℕ × ℕ)) (g : ℕ → ℕ)
    (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j) (hD : ∀ p ∈ D, p.1 < n ∧ p.2 < n) :
    D.card ≤ 2 * (D.image fun p => (min (g p.1) (g p.2), max (g p.1) (g p.2))).card := by
  apply Finset.card_le_mul_card_image D 2
  intro b hb
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hb
  refine le_trans (Finset.card_le_card (t := {a0, a0.swap}) fun a ha => ?_) Finset.card_le_two
  simp only [Finset.mem_filter, Prod.mk.injEq] at ha
  obtain ⟨haD, he1, he2⟩ := ha
  have h1 := hD a haD
  have h2 := hD a0 ha0
  have hc : (g a.1 = g a0.1 ∧ g a.2 = g a0.2) ∨ (g a.1 = g a0.2 ∧ g a.2 = g a0.1) := by omega
  rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := hinj _ h1.1 _ h2.1 e1
    have := hinj _ h1.2 _ h2.2 e2
    have : a = a0 := Prod.ext (by assumption) (by assumption)
    simp [this]
  · have := hinj _ h1.1 _ h2.2 e1
    have := hinj _ h1.2 _ h2.1 e2
    have : a = a0.swap := Prod.ext (by simpa) (by simpa)
    simp [this]

end Pnp.Karp.CommonSub
