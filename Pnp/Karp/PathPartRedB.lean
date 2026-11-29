import Pnp.Karp.PathPartRedA

/-!
# PARTITION INTO PATHS OF LENGTH 2: the backward direction (a partition gives an exact cover)

Helpers for `PathPartRed`.  Fix a class map `c` with classes of size `3`, each with a centre
adjacent to the other members (`g = N + 9 i`, port `p = g + 3cc`, leaf `p + 1`, core `p + 2`).

* `ppr_port`: the leaf's only neighbour is its port, so the port is the centre of the leaf's
  class; every other member of the port's class is adjacent to the port.
* `ppr_portE`: if the core is not with its port (the corner is *free*), the port's
  class contains the element `e` of the corner.
* `ppr_free`, `ppr_freeAll`: a free core lies in a class of cores of its own gadget, which is
  then the whole core path; so either all three corners of a gadget are free or none is.
* `ppr_bwd`: triple `i` is selected iff corner `0` is free; each element lies in the class of
  exactly one port of a selected triple.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PathPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.PartTri

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N) (c : ℕ → ℕ)
  (H1 : ∀ v < N + 9 * rs.length,
    ((List.range (N + 9 * rs.length)).filter (fun j => c j = c v)).length = 3)
  (H2 : ∀ v < N + 9 * rs.length, ∃ j < N + 9 * rs.length, c j = c v ∧
    ∀ k < N + 9 * rs.length, c k = c v → k ≠ j → Adj (ppRows N rs) j k)
include hrs H1 H2

theorem ppr_port (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3) :
    c (N + 9 * i + 3 * cc + 1) = c (N + 9 * i + 3 * cc) ∧
    ∀ k < N + 9 * rs.length, c k = c (N + 9 * i + 3 * cc) →
      k = N + 9 * i + 3 * cc ∨ Adj (ppRows N rs) (N + 9 * i + 3 * cc) k := by
  obtain ⟨j, hj, hcj, hadj⟩ := H2 (N + 9 * i + 3 * cc + 1) (by omega)
  have hjl : j ≠ N + 9 * i + 3 * cc + 1 := by
    intro hjl
    rw [hjl] at hadj
    exact ptr_sub2 _ (fun k => c k = c (N + 9 * i + 3 * cc + 1)) (H1 _ (by omega))
      (N + 9 * i + 3 * cc + 1) (N + 9 * i + 3 * cc) (fun k hk hck => by
        by_cases hkj : k = N + 9 * i + 3 * cc + 1
        · exact Or.inl hkj
        · exact Or.inr (ppr_nbL N rs hrs i cc k hc (hadj k hk hck hkj)))
  have hjp : j = N + 9 * i + 3 * cc :=
    ppr_nbL N rs hrs i cc j hc (ptr_adj_symm _ (hadj _ (by omega) rfl (Ne.symm hjl)))
  subst hjp
  refine ⟨hcj.symm, fun k hk hck => ?_⟩
  by_cases hkj : k = N + 9 * i + 3 * cc
  · exact Or.inl hkj
  · exact Or.inr (hadj k hk (hck.trans hcj) hkj)

theorem ppr_portE (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3)
    (hfree : c (N + 9 * i + 3 * cc + 2) ≠ c (N + 9 * i + 3 * cc)) :
    ∃ e < N, ptr_S (rs.getD i []) cc e ∧ c e = c (N + 9 * i + 3 * cc) := by
  obtain ⟨-, hP⟩ := ppr_port N rs hrs c H1 H2 i cc hi hc
  by_contra hno
  push Not at hno
  exact ptr_sub2 _ (fun k => c k = c (N + 9 * i + 3 * cc)) (H1 _ (by omega))
    (N + 9 * i + 3 * cc) (N + 9 * i + 3 * cc + 1) (fun k hk hck => by
      rcases hP k hk hck with h | h
      · exact Or.inl h
      · rcases ppr_nbP N rs hrs i cc k hc h with h' | h' | ⟨h1, h2⟩
        · exact Or.inr h'
        · subst h'; exact absurd hck hfree
        · exact absurd hck (hno k h1 h2))

theorem ppr_free (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3)
    (hfree : c (N + 9 * i + 3 * cc + 2) ≠ c (N + 9 * i + 3 * cc)) :
    ∀ k < N + 9 * rs.length, c k = c (N + 9 * i + 3 * cc + 2) →
      k = N + 9 * i + 2 ∨ k = N + 9 * i + 5 ∨ k = N + 9 * i + 8 := by
  have hA : ∀ cc' < 3, c (N + 9 * i + 3 * cc') ≠ c (N + 9 * i + 3 * cc + 2) := by
    intro cc' hc' h
    rcases (ppr_port N rs hrs c H1 H2 i cc' hi hc').2 _ (by omega) h.symm with h1 | h1
    · omega
    · rcases ppr_nbP N rs hrs i cc' _ hc' h1 with h2 | h2 | ⟨h2, -⟩
      · omega
      · have : cc' = cc := by omega
        subst this; exact hfree h.symm
      · omega
  obtain ⟨j, hj, hcj, hadj⟩ := H2 (N + 9 * i + 3 * cc + 2) (by omega)
  have hjc : ∃ cc' < 3, j = N + 9 * i + 3 * cc' + 2 := by
    by_cases hjq : j = N + 9 * i + 3 * cc + 2
    · exact ⟨cc, hc, hjq⟩
    rcases ppr_nbQ N rs hrs i cc j hc
        (ptr_adj_symm _ (hadj _ (by omega) rfl (Ne.symm hjq))) with h | h | h | h
    · subst h; exact absurd hcj.symm hfree
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
  obtain ⟨cc', hc', rfl⟩ := hjc
  intro k hk hck
  by_cases hkj : k = N + 9 * i + 3 * cc' + 2
  · omega
  rcases ppr_nbQ N rs hrs i cc' k hc' (hadj k hk hck hkj) with h | h | h | h
  · subst h; exact absurd hck (hA cc' hc')
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem ppr_freeAll (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3)
    (hfree : c (N + 9 * i + 3 * cc + 2) ≠ c (N + 9 * i + 3 * cc)) (cc' : ℕ) (hc' : cc' < 3) :
    c (N + 9 * i + 3 * cc' + 2) ≠ c (N + 9 * i + 3 * cc') := by
  have hS := ppr_free N rs hrs c H1 H2 i cc hi hc hfree
  obtain ⟨h2, h5, h8⟩ := ptr_sub3 _ (fun k => c k = c (N + 9 * i + 3 * cc + 2)) (H1 _ (by omega))
    (N + 9 * i + 2) (N + 9 * i + 5) (N + 9 * i + 8) (by omega) (by omega) (by omega) hS
  intro h
  have hq' : c (N + 9 * i + 3 * cc' + 2) = c (N + 9 * i + 3 * cc + 2) := by
    rcases (show cc' = 0 ∨ cc' = 1 ∨ cc' = 2 by omega) with rfl | rfl | rfl
    · rw [show N + 9 * i + 3 * 0 + 2 = N + 9 * i + 2 by omega]; exact h2
    · rw [show N + 9 * i + 3 * 1 + 2 = N + 9 * i + 5 by omega]; exact h5
    · rw [show N + 9 * i + 3 * 2 + 2 = N + 9 * i + 8 by omega]; exact h8
  have := hS _ (by omega) (h.symm.trans hq')
  omega

end

theorem ppr_bwd (N : ℕ) (rs : List (List SatSym))
    (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3) (h : PPLang (PPW N rs)) :
    ∃ y : List Bool, ∀ p < N, covC rs y p = 1 := by
  obtain ⟨c, h1, h2⟩ := h
  rw [ppr_clauses, ppr_len] at h1 h2
  have hl : ∀ r ∈ rs, r.length = N := fun r hr => (hrs r hr).1
  let y : List Bool :=
    (List.range rs.length).map (fun i => decide (c (N + 9 * i + 2) ≠ c (N + 9 * i)))
  have hy : ∀ i < rs.length, y.getD i false = true ↔ c (N + 9 * i + 2) ≠ c (N + 9 * i) := by
    intro i hi; simp [y, List.getD_eq_getElem?_getD, hi]
  have hsel : ∀ i < rs.length, y.getD i false = true → ∀ cc < 3,
      c (N + 9 * i + 3 * cc + 2) ≠ c (N + 9 * i + 3 * cc) := fun i hi hyi =>
    ppr_freeAll N rs hl c h1 h2 i 0 hi (by omega) (by simpa using (hy i hi).1 hyi)
  refine ⟨y, fun p hp => ?_⟩
  have hge : 1 ≤ covC rs y p := by
    obtain ⟨j, hj, hcj, hadj⟩ := h2 p (by omega)
    obtain ⟨i, hi, cc, hc, hpt, hS⟩ : ∃ i < rs.length, ∃ cc < 3,
        c (N + 9 * i + 3 * cc) = c p ∧ ptr_S (rs.getD i []) cc p := by
      by_cases hjp : j = p
      · rw [hjp] at hadj
        obtain ⟨k, hk, hkp, hck⟩ : ∃ k < N + 9 * rs.length, k ≠ p ∧ c k = c p := by
          by_contra hno
          push Not at hno
          exact ptr_sub2 _ (fun j => c j = c p) (h1 p (by omega)) p p
            (fun j hj hcj => Or.inl (by_contra fun hjp => hno j hj hjp hcj))
        obtain ⟨i, hi, cc, hc, rfl, hS⟩ := ppr_nbE N rs hl p k hp (hadj k hk hck hkp)
        exact ⟨i, hi, cc, hc, hck, hS⟩
      · obtain ⟨i, hi, cc, hc, rfl, hS⟩ :=
          ppr_nbE N rs hl p j hp (ptr_adj_symm _ (hadj p (by omega) rfl (Ne.symm hjp)))
        exact ⟨i, hi, cc, hc, hcj, hS⟩
    have hfree : c (N + 9 * i + 3 * cc + 2) ≠ c (N + 9 * i + 3 * cc) := by
      intro hq
      obtain ⟨hlf, -⟩ := ppr_port N rs hl c h1 h2 i cc hi hc
      exact ptr_four _ (fun k => c k = c (N + 9 * i + 3 * cc)) (h1 _ (by omega))
        (N + 9 * i + 3 * cc) (N + 9 * i + 3 * cc + 1) (N + 9 * i + 3 * cc + 2) p
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl hlf hq hpt.symm
    have hyi : y.getD i false = true := (hy i hi).2 (by
      have := ppr_freeAll N rs hl c h1 h2 i cc hi hc hfree 0 (by omega)
      simpa using this)
    exact (SetCover.sr_covC_pos rs y p).2 ⟨i, hi, hyi, hS.1⟩
  have hle : covC rs y p ≤ 1 := by
    rw [Steiner.str_covC_sum, ← Finset.card_filter]
    apply Finset.card_le_one.2
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_range] at hi hi'
    obtain ⟨hi, hyi, hpi⟩ := hi
    obtain ⟨hi', hyi', hpi'⟩ := hi'
    by_contra hne
    have hcc : ((rs.getD i []).take p).count pos < 3 := by
      have := ptr_count_lt _ _ hpi
      rwa [(hrs _ (Steiner.str_mem rs i hi)).2] at this
    have hcc' : ((rs.getD i' []).take p).count pos < 3 := by
      have := ptr_count_lt _ _ hpi'
      rwa [(hrs _ (Steiner.str_mem rs i' hi')).2] at this
    have key : ∀ i₀ < rs.length, y.getD i₀ false = true → ∀ cc < 3,
        ptr_S (rs.getD i₀ []) cc p → c p = c (N + 9 * i₀ + 3 * cc) := by
      intro i₀ hi₀ hyi₀ cc hc hS
      obtain ⟨e, -, hSe, hce⟩ :=
        ppr_portE N rs hl c h1 h2 i₀ cc hi₀ hc (hsel i₀ hi₀ hyi₀ cc hc)
      rw [ptr_S_uniq _ _ _ _ hS hSe]; exact hce
    have e1 := key i hi hyi _ hcc ⟨hpi, rfl⟩
    have e2 := key i' hi' hyi' _ hcc' ⟨hpi', rfl⟩
    rcases (ppr_port N rs hl c h1 h2 i _ hi hcc).2 _ (by omega) (e2.symm.trans e1) with h | h
    · omega
    · rcases ppr_nbP N rs hl i _ _ hcc h with h' | h' | ⟨h', -⟩ <;> omega
  omega

end Pnp.Karp.PathPart
