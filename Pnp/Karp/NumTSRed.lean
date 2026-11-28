import Pnp.Karp.NumTS
import Pnp.Karp.FourPartURed

/-!
# Unary NUMERICAL MATCHING WITH TARGET SUMS: correctness of the reduction

`ndm_iff_nmt`: for a unary NUMERICAL 3DM instance `u` (rows `items ++ [Bv]`),
`NDMLang u ↔ NMTLang (nmtT u)`.  `ndm_nmt`: `NDMLang (NDI w) ↔ NMTLang (NMTI w)`.
-/

namespace Pnp.Karp.NumTS

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.NumDM

theorem ntr_unSum_zero (rs : List (List SatSym)) (h : ℕ → ℕ) (g : ℕ)
    (hz : ∀ i < rs.length, h i ≠ g) : unSum rs h g = 0 := by
  induction rs generalizing h with
  | nil => simp [unSum]
  | cons r rs ih =>
    rw [unSum, if_neg (hz 0 (by simp)), ih]
    intro i hi; exact hz (i + 1) (by simp; omega)

theorem ntr_unSum_single (rs : List (List SatSym)) (h : ℕ → ℕ) (g a : ℕ)
    (ha : a < rs.length) (hh : ∀ i < rs.length, h i = g ↔ i = a) :
    unSum rs h g = (rs.getD a []).length := by
  induction rs generalizing h a with
  | nil => simp at ha
  | cons r rs ih =>
    rcases a with _ | a
    · rw [unSum, if_pos ((hh 0 (by simp)).2 rfl), ntr_unSum_zero]
      · simp
      intro i hi he; have := (hh (i + 1) (by simp; omega)).1 he; omega
    · rw [unSum, if_neg (fun he => by have := (hh 0 (by simp)).1 he; omega),
        ih (fun i => h (i + 1)) a (by simp at ha; omega)]
      · simp
      intro i hi; have := hh (i + 1) (by simp; omega); simp only [this]; omega

theorem ntr_unSum_split (rs : List (List SatSym)) (h : ℕ → ℕ) (g d : ℕ) (hd : d ≠ g)
    (P : ℕ → Prop) [DecidablePred P] :
    unSum rs h g = unSum rs (fun i => if P i then h i else d) g +
      unSum rs (fun i => if P i then d else h i) g := by
  induction rs generalizing h P with
  | nil => simp [unSum]
  | cons r rs ih =>
    rw [unSum, unSum, unSum, ih (fun i => h (i + 1)) (fun i => P (i + 1))]
    by_cases hp : P 0 <;> simp [hp, hd] <;> omega

/-- In every group there is exactly one item of each class. -/
theorem ntr_exists (L : ℕ) (hL : L % 3 = 0) (f : ℕ → ℕ) (hf : ∀ i < L, f i < L / 3)
    (hinj : ∀ i < L, ∀ j < L, i % 3 = j % 3 → f i = f j → i = j) (g : ℕ) (hg : g < L / 3)
    (c : ℕ) (hc : c < 3) : ∃ a < L, ∀ i < L, (i % 3 = c ∧ f i = g) ↔ i = a := by
  have hsub : (Finset.range (L / 3)).image (fun k => f (3 * k + c)) ⊆ Finset.range (L / 3) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact hf _ (by omega)
  have hcard : ((Finset.range (L / 3)).image (fun k => f (3 * k + c))).card = L / 3 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' he
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    have := hinj _ (by omega) _ (by omega) (by omega) he
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hgm : g ∈ (Finset.range (L / 3)).image (fun k => f (3 * k + c)) := by
    rw [heq]; simpa using hg
  simp only [Finset.mem_image, Finset.mem_range] at hgm
  obtain ⟨k, hk, hfk⟩ := hgm
  refine ⟨3 * k + c, by omega, fun i hi => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩⟩
  · exact hinj _ hi _ (by omega) (by omega) (h2.trans hfk.symm)
  · subst h; exact ⟨by omega, hfk⟩

/-- The three sums of a group in terms of its three items. -/
theorem ntr_sums (rs : List (List SatSym)) (hL : rs.length % 3 = 0) (f : ℕ → ℕ)
    (hf : ∀ i < rs.length, f i < rs.length / 3)
    (hinj : ∀ i < rs.length, ∀ j < rs.length, i % 3 = j % 3 → f i = f j → i = j) (g : ℕ)
    (hg : g < rs.length / 3) :
    ∃ a0 < rs.length, ∃ a1 < rs.length, ∃ a2 < rs.length,
      a0 % 3 = 0 ∧ a1 % 3 = 1 ∧ a2 % 3 = 2 ∧ (∀ rs' : List (List SatSym),
        rs'.length = rs.length →
        unSum rs' (fun i => if i % 3 = 0 then f i else rs.length) g =
            (rs'.getD a0 []).length ∧
          unSum rs' (fun i => if i % 3 = 0 then rs.length else f i) g =
            (rs'.getD a1 []).length + (rs'.getD a2 []).length ∧
          unSum rs' f g = (rs'.getD a0 []).length + (rs'.getD a1 []).length +
            (rs'.getD a2 []).length) := by
  obtain ⟨a0, ha0, h0⟩ := ntr_exists _ hL f hf hinj g hg 0 (by omega)
  obtain ⟨a1, ha1, h1⟩ := ntr_exists _ hL f hf hinj g hg 1 (by omega)
  obtain ⟨a2, ha2, h2⟩ := ntr_exists _ hL f hf hinj g hg 2 (by omega)
  have c0 := ((h0 a0 ha0).2 rfl).1
  have c1 := ((h1 a1 ha1).2 rfl).1
  have c2 := ((h2 a2 ha2).2 rfl).1
  have hd : rs.length ≠ g := by omega
  refine ⟨a0, ha0, a1, ha1, a2, ha2, c0, c1, c2, fun rs' hl => ?_⟩
  have e0 : unSum rs' (fun i => if i % 3 = 0 then f i else rs.length) g =
      (rs'.getD a0 []).length := by
    apply ntr_unSum_single _ _ _ _ (by omega)
    intro i hi
    rw [← h0 i (by omega)]
    split_ifs with h <;> simp [h, hd]
  have e12 : unSum rs' (fun i => if i % 3 = 0 then rs.length else f i) g =
      (rs'.getD a1 []).length + (rs'.getD a2 []).length := by
    rw [ntr_unSum_split rs' _ g rs.length hd (fun i => i % 3 = 1)]
    congr 1
    · apply ntr_unSum_single _ _ _ _ (by omega)
      intro i hi
      rw [← h1 i (by omega)]
      by_cases h : i % 3 = 1
      · simp [h]
      · by_cases h' : i % 3 = 0 <;> simp [h, h', hd]
    · apply ntr_unSum_single _ _ _ _ (by omega)
      intro i hi
      rw [← h2 i (by omega)]
      by_cases h : i % 3 = 1
      · simp [h, hd]
      · by_cases h' : i % 3 = 0
        · simp [h', hd]
        · have : i % 3 = 2 := by omega
          simp [this]
  refine ⟨e0, e12, ?_⟩
  rw [ntr_unSum_split rs' f g rs.length hd (fun i => i % 3 = 0), e0, e12, Nat.add_assoc]

theorem ntr_clauses (u : List SatSym) (items : List (List SatSym)) (Bv : List SatSym)
    (hu : clauses u = items ++ [Bv]) :
    clauses (nmtT u) = (items.zipIdx.map fun p =>
      uRow (nmtR Bv.length u.length p.2 p.1.length)) := by
  unfold nmtT
  rw [hu, List.dropLast_concat, List.getLastD_eq_getLast?, List.getLast?_concat]
  simp only [Option.getD_some]
  apply Pnp.Karp.Clique.clauses_flatMap
  intro r hr
  simp only [List.mem_map] at hr
  obtain ⟨x, -, rfl⟩ := hr
  exact tpu_sep_nmem _

theorem ntr_getD (B N : ℕ) (items : List (List SatSym)) (i : ℕ) (hi : i < items.length) :
    ((items.zipIdx.map fun p => uRow (nmtR B N p.2 p.1.length)).getD i []).length =
      nmtR B N i (items.getD i []).length := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp [tpu_uRow_len]

/-- **The generic reduction**: unary NUMERICAL 3DM to unary NUMERICAL MATCHING WITH TARGET
SUMS. -/
theorem ndm_iff_nmt (u : List SatSym) (items : List (List SatSym)) (Bv : List SatSym)
    (hu : clauses u = items ++ [Bv]) : NDMLang u ↔ NMTLang (nmtT u) := by
  have hc := ntr_clauses u items Bv hu
  have hlt := Pnp.Karp.FourPartU.fpr_rows_lt u items Bv hu
  have hrow : ∀ i < items.length, (items.getD i []).length < u.length := by
    intro i hi
    have : (items.getD i []).length ≤ (items.map List.length).sum := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
    omega
  set R := items.zipIdx.map fun p => uRow (nmtR Bv.length u.length p.2 p.1.length) with hR
  have hRl : R.length = items.length := by simp [hR]
  have hRg := ntr_getD Bv.length u.length items
  -- the key arithmetic for one group
  have key : ∀ a0 a1 a2, a0 < items.length → a1 < items.length → a2 < items.length →
      a0 % 3 = 0 → a1 % 3 = 1 → a2 % 3 = 2 →
      ((items.getD a0 []).length + (items.getD a1 []).length + (items.getD a2 []).length =
          Bv.length ↔
        (R.getD a1 []).length + (R.getD a2 []).length = (R.getD a0 []).length) := by
    intro a0 a1 a2 h0 h1 h2 c0 c1 c2
    rw [hRg a0 h0, hRg a1 h1, hRg a2 h2]
    have := hrow a0 h0
    simp only [nmtR, c0, c1, c2, if_true, show (1 : ℕ) ≠ 0 from by omega,
      show (2 : ℕ) ≠ 0 from by omega, show (2 : ℕ) ≠ 1 from by omega, if_false]
    omega
  constructor
  · rintro ⟨items', Bv', hu', h3, f, hf, hinj, hs⟩
    obtain ⟨rfl, hB⟩ := List.append_inj' (hu.symm.trans hu') rfl
    obtain rfl : Bv = Bv' := List.singleton_inj.1 hB
    unfold NMTLang
    rw [hc, hRl]
    refine ⟨h3, f, hf, hinj, fun g hg => ?_⟩
    obtain ⟨a0, h0, a1, h1, a2, h2, c0, c1, c2, he⟩ := ntr_sums items h3 f hf hinj g hg
    obtain ⟨e0, e12, -⟩ := he R hRl
    obtain ⟨-, -, e⟩ := he items rfl
    rw [e0, e12]
    exact (key a0 a1 a2 h0 h1 h2 c0 c1 c2).1 ((e.symm.trans (hs g hg)) ▸ rfl)
  · rintro ⟨h3, f, hf, hinj, hs⟩
    rw [hc, hRl] at h3 hf hinj hs
    refine ⟨items, Bv, hu, h3, f, hf, hinj, fun g hg => ?_⟩
    obtain ⟨a0, h0, a1, h1, a2, h2, c0, c1, c2, he⟩ := ntr_sums items h3 f hf hinj g hg
    obtain ⟨e0, e12, -⟩ := he R hRl
    obtain ⟨-, -, e⟩ := he items rfl
    have := hs g hg
    rw [e0, e12] at this
    rw [e]
    exact (key a0 a1 a2 h0 h1 h2 c0 c1 c2).2 this

theorem ntr_NDI_clauses (w : List SatSym) :
    ∃ items Bv, clauses (NDI w) = items ++ [Bv] := by
  refine ⟨(els3 (qB w) (tris w)).map (fun x => uRow (uval (qB w) (mT (qB w) (tris w)) x)),
    uRow (uB (mT (qB w) (tris w))), ?_⟩
  unfold NDI NDW
  apply Pnp.Karp.Clique.clauses_flatMap
  intro r hr
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨x, -, hx⟩ | hx
  · rw [← hx]; exact tpu_sep_nmem _
  · rw [hx]; exact tpu_sep_nmem _

theorem ndm_nmt (w : List SatSym) : NDMLang (NDI w) ↔ NMTLang (NMTI w) := by
  obtain ⟨items, Bv, h⟩ := ntr_NDI_clauses w
  exact ndm_iff_nmt (NDI w) items Bv h


end Pnp.Karp.NumTS
