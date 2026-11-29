import Pnp.Karp.GraphPartRedC

/-!
# GRAPH PARTITIONING: the two directions of the reduction from unary 3-PARTITION

* `gpr_fwd`: a 3-partition `f` gives the class map `c v = f (grpOf I v)`: all classes have `B`
  vertices, no doubled pair is cut, and exactly `N (N - B) / 2` complete-graph pairs are cut;
* `gpr_bwd`: for words `I ++ [Bv]` with `B / 4 < aᵢ < B / 2` and `Σ aᵢ = (|I| / 3) B`, a class
  map with classes of at most `B` vertices and at most `N (N - B) / 2` cut edges has all classes
  of exactly `B` vertices and splits no group; its classes, renumbered to `[0, m)`
  (`Finset.equivFin` of the set of labels), form a 3-partition.
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The class counts of a class map that is constant on the groups. -/
theorem gpr_cnt (I : List (List SatSym)) (c h : ℕ → ℕ)
    (hc : ∀ q < (I.map List.length).sum, c q = h (grpOf I q)) (j : ℕ) :
    ((Finset.range (I.map List.length).sum).filter (fun q => c q = j)).card = unSum I h j := by
  rw [← gpr_unSum_count j I h, ← gpr_len_filter, ← List.countP_eq_length_filter]
  refine List.countP_congr fun q hq => ?_
  rw [hc q (List.mem_range.mp hq)]

/-- **(⇒)** A 3-partition gives a graph partition. -/
theorem gpr_fwd (x : List SatSym) (h : TPULang x) : GPLang (gpT x) := by
  obtain ⟨I, Bv, hc, -, -, f, hf, hg⟩ := h
  rw [gpr_lang_iff x I Bv hc]
  refine ⟨fun v => f (grpOf I v), ?_⟩
  have hsz : ∀ p < (I.map List.length).sum, sz (fun v => f (grpOf I v)) (I.map List.length).sum p
      = Bv.length := by
    intro p hp
    unfold sz
    rw [gpr_cnt I _ f (fun q _ => rfl)]
    exact hg _ (hf _ (gpr_grpOf_lt I p hp))
  refine ⟨fun v hv => (hsz v hv).le, ?_⟩
  have hG : (grpL 0 I).countP (fun x => decide (f (grpOf I x.1) ≠ f (grpOf I x.2))) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy
    have := gpr_grpL_same 0 I y hy
    simp only [Nat.sub_zero] at this
    simp [this]
  have h2 := gpr_two_D (fun v => f (grpOf I v)) (I.map List.length).sum
  rw [Finset.sum_congr rfl fun p hp => by rw [hsz p (Finset.mem_range.mp hp)]] at h2
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  rw [hG]
  beta_reduce at h2 ⊢
  generalize (I.map List.length).sum * ((I.map List.length).sum - Bv.length) = M at h2 ⊢
  omega

/-- **(⇐)** A graph partition of the instance of a 3-PARTITION word with the bounds and the
total `m B` gives a 3-partition. -/
theorem gpr_bwd (x : List SatSym) (I : List (List SatSym)) (Bv : List SatSym)
    (hc : clauses x = I ++ [Bv]) (hmod : I.length % 3 = 0)
    (hbd : ∀ r ∈ I, Bv.length < 4 * r.length ∧ 2 * r.length < Bv.length)
    (htot : (I.map List.length).sum = I.length / 3 * Bv.length) (h : GPLang (gpT x)) :
    TPULang x := by
  rw [gpr_lang_iff x I Bv hc] at h
  obtain ⟨c, hs, hcut⟩ := h
  set N := (I.map List.length).sum with hN
  set B := Bv.length with hB
  set m := I.length / 3 with hm
  have hs' : ∀ p < N, sz c N p ≤ B := hs
  have h2D := gpr_two_D c N
  obtain ⟨hlo, heq⟩ := gpr_low c N B hs'
  generalize hD : (pairsL 0 N).countP (fun x => decide (c x.1 ≠ c x.2)) = D at h2D hcut
  generalize hG : (grpL 0 I).countP (fun x => decide (c x.1 ≠ c x.2)) = G at hcut
  have hG0 : G = 0 := by
    generalize N * (N - B) = M at hlo hcut; omega
  have hDe : ∑ p ∈ Finset.range N, (N - sz c N p) = N * (N - B) := by
    generalize N * (N - B) = M at hlo hcut ⊢; omega
  have hBN : 0 < N → B ≤ N := by
    intro hN0
    rw [htot] at hN0 ⊢
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hN0)
  have hszB : ∀ p < N, sz c N p = B := by
    intro p hp
    have h1 := heq hDe p hp
    have h2 := gpr_sz_le c N p
    have h3 := hBN (by omega)
    have h4 := hs' p hp
    omega
  -- no group is split
  have hgrp : ∀ y ∈ grpL 0 I, c y.1 = c y.2 := by
    rw [hG0] at hG
    intro y hy
    have := List.countP_eq_zero.mp hG y hy
    simpa using this
  have hconst := gpr_const_grp c 0 I hgrp
  simp only [Nat.zero_add] at hconst
  have hcnt := gpr_cnt I c (fun i => c (off I i)) hconst
  have hpos : ∀ r ∈ I, 0 < r.length := fun r hr => by have := hbd r hr; omega
  -- the set of labels
  set T := (Finset.range N).image c with hT
  have hTj : ∀ j ∈ T, ((Finset.range N).filter (fun q => c q = j)).card = B := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact hszB p (Finset.mem_range.mp hp)
  have hcard : N = T.card * B := by
    have := Finset.card_eq_sum_card_image c (Finset.range N)
    rw [Finset.card_range, Finset.sum_congr rfl hTj, Finset.sum_const, smul_eq_mul] at this
    exact this
  have hTm : T.card = m := by
    rcases Nat.eq_zero_or_pos B with hB0 | hB0
    · have hI : I = [] := by
        rcases I with _ | ⟨r, rs⟩
        · rfl
        · have := hbd r (by simp); omega
      have hN0 : N = 0 := by rw [hN, hI]; rfl
      have : T = ∅ := by rw [hT, hN0]; rfl
      rw [this, hm, hI]; rfl
    · exact Nat.eq_of_mul_eq_mul_right hB0 (hcard.symm.trans htot)
  have hfT : ∀ i < I.length, c (off I i) ∈ T := fun i hi =>
    Finset.mem_image_of_mem c (Finset.mem_range.mpr (gpr_off_lt I hpos i hi))
  let φ : ℕ → ℕ := fun j => if h : j ∈ T then (T.equivFin ⟨j, h⟩ : ℕ) else 0
  refine ⟨I, Bv, hc, hmod, hbd, fun i => φ (c (off I i)), ?_, ?_⟩
  · intro i hi
    simp only [φ, dif_pos (hfT i hi)]
    have := (T.equivFin ⟨_, hfT i hi⟩).isLt
    omega
  · intro g hg
    let t := T.equivFin.symm ⟨g, by omega⟩
    rw [gpr_unSum_congr I _ (fun i => c (off I i)) g t.1 ?_, ← hcnt]
    · exact hTj t.1 t.2
    · intro i hi
      simp only [φ, dif_pos (hfT i hi)]
      constructor
      · intro e
        have : T.equivFin ⟨c (off I i), hfT i hi⟩ = ⟨g, by omega⟩ := Fin.ext e
        rw [Equiv.apply_eq_iff_eq_symm_apply] at this
        exact congrArg Subtype.val this
      · intro e
        have : (⟨c (off I i), hfT i hi⟩ : T) = t := Subtype.ext e
        simp [this, t]

end Pnp.Karp.GraphPart
