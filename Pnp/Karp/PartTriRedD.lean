import Pnp.Karp.PartTriRedC

/-! Helpers for `PartTriRed`: the backward direction (a partition gives an exact cover). -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N) (c : ℕ → ℕ)
  (H1 : ∀ v < N + 9 * rs.length,
    ((List.range (N + 9 * rs.length)).filter (fun j => c j = c v)).length = 3)
  (H2 : ∀ a < N + 9 * rs.length, ∀ b < N + 9 * rs.length, a ≠ b → c a = c b →
    Adj (ptRows N rs) a b)
include hrs H1 H2

theorem ptr_cen (i : ℕ) (hi : i < rs.length) (hy : c (N + 9 * i + 2) = c (N + 9 * i + 5)) :
    (∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 2) →
      j = N + 9 * i + 2 ∨ j = N + 9 * i + 5 ∨ j = N + 9 * i + 8) ∧
    c (N + 9 * i + 8) = c (N + 9 * i + 2) := by
  have hs : ∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 2) →
      j = N + 9 * i + 2 ∨ j = N + 9 * i + 5 ∨ j = N + 9 * i + 8 := by
    intro j hj hcj
    by_cases h2 : j = N + 9 * i + 2
    · exact Or.inl h2
    have := ptr_nb2 N rs hrs i j (H2 _ (by omega) _ hj (Ne.symm h2) hcj.symm)
    rcases this with h | h | h | h
    · have := ptr_nb5 N rs hrs i j (H2 _ (by omega) _ hj (by omega) (by rw [← hy, hcj]))
      omega
    · have := ptr_nb5 N rs hrs i j (H2 _ (by omega) _ hj (by omega) (by rw [← hy, hcj]))
      omega
    · omega
    · omega
  exact ⟨hs, (ptr_sub3 _ (fun j => c j = c (N + 9 * i + 2)) (H1 _ (by omega)) _ _ _
    (by omega) (by omega) (by omega) hs).2.2⟩

theorem ptr_cenC (i cc e : ℕ) (hi : i < rs.length) (hc : cc < 3) (he : e < N)
    (hS : ptr_S (rs.getD i []) cc e) (hy : c (N + 9 * i + 2) = c (N + 9 * i + 5)) :
    c e = c (N + 9 * i + 3 * cc) ∧ c (N + 9 * i + 3 * cc + 1) = c (N + 9 * i + 3 * cc) := by
  obtain ⟨hC, h8⟩ := ptr_cen N rs hrs c H1 H2 i hi hy
  have hs : ∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 3 * cc) →
      j = N + 9 * i + 3 * cc ∨ j = N + 9 * i + 3 * cc + 1 ∨ j = e := by
    intro j hj hcj
    by_cases h0 : j = N + 9 * i + 3 * cc
    · exact Or.inl h0
    rcases ptr_nbC N rs hrs i cc j hc (H2 _ (by omega) _ hj (Ne.symm h0) hcj.symm) with
      h | h | ⟨-, h⟩
    · exact Or.inr (Or.inl h)
    · exfalso
      have h2 : c (N + 9 * i + 3 * cc + 2) = c (N + 9 * i + 2) := by
        interval_cases cc
        · rfl
        · rw [← hy]
        · exact h8
      have := hC (N + 9 * i + 3 * cc) (by omega) (by rw [← h2, ← h, hcj])
      omega
    · exact Or.inr (Or.inr (ptr_S_uniq _ _ _ _ h hS))
  obtain ⟨-, h1, h2⟩ := ptr_sub3 _ (fun j => c j = c (N + 9 * i + 3 * cc)) (H1 _ (by omega)) _ _ _
    (by omega) (by omega) (by omega) hs
  exact ⟨h2, h1⟩

theorem ptr_non2 (i : ℕ) (hi : i < rs.length) (hy : c (N + 9 * i + 2) ≠ c (N + 9 * i + 5)) :
    ∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 2) →
      j = N + 9 * i ∨ j = N + 9 * i + 1 ∨ j = N + 9 * i + 2 := by
  have h8 : c (N + 9 * i + 8) ≠ c (N + 9 * i + 2) := by
    intro h8
    refine ptr_sub2 _ (fun j => c j = c (N + 9 * i + 2)) (H1 _ (by omega))
      (N + 9 * i + 2) (N + 9 * i + 8) ?_
    intro j hj hcj
    by_cases h2 : j = N + 9 * i + 2
    · exact Or.inl h2
    rcases ptr_nb2 N rs hrs i j (H2 _ (by omega) _ hj (Ne.symm h2) hcj.symm) with h | h | h | h
    · have := ptr_nb8 N rs hrs i j (H2 _ (by omega) _ hj (by omega) (by rw [h8, hcj]))
      omega
    · have := ptr_nb8 N rs hrs i j (H2 _ (by omega) _ hj (by omega) (by rw [h8, hcj]))
      omega
    · exact absurd (h ▸ hcj).symm hy
    · exact Or.inr h
  intro j hj hcj
  by_cases h2 : j = N + 9 * i + 2
  · exact Or.inr (Or.inr h2)
  rcases ptr_nb2 N rs hrs i j (H2 _ (by omega) _ hj (Ne.symm h2) hcj.symm) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd (h ▸ hcj).symm hy
  · exact absurd (h ▸ hcj) h8

theorem ptr_non5 (i : ℕ) (hi : i < rs.length) (hy : c (N + 9 * i + 2) ≠ c (N + 9 * i + 5)) :
    ∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 5) →
      j = N + 9 * i + 3 ∨ j = N + 9 * i + 4 ∨ j = N + 9 * i + 5 := by
  have h8 : c (N + 9 * i + 8) ≠ c (N + 9 * i + 5) := by
    intro h8
    refine ptr_sub2 _ (fun j => c j = c (N + 9 * i + 5)) (H1 _ (by omega))
      (N + 9 * i + 5) (N + 9 * i + 8) ?_
    intro j hj hcj
    by_cases h5 : j = N + 9 * i + 5
    · exact Or.inl h5
    rcases ptr_nb5 N rs hrs i j (H2 _ (by omega) _ hj (Ne.symm h5) hcj.symm) with h | h | h | h
    · exact absurd (h ▸ hcj) hy
    · have := ptr_nb8 N rs hrs i j (H2 _ (by omega) _ hj (by omega) (by rw [h8, hcj]))
      omega
    · have := ptr_nb8 N rs hrs i j (H2 _ (by omega) _ hj (by omega) (by rw [h8, hcj]))
      omega
    · exact Or.inr h
  intro j hj hcj
  by_cases h5 : j = N + 9 * i + 5
  · exact Or.inr (Or.inr h5)
  rcases ptr_nb5 N rs hrs i j (H2 _ (by omega) _ hj (Ne.symm h5) hcj.symm) with h | h | h | h
  · exact absurd (h ▸ hcj) hy
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd (h ▸ hcj) h8

theorem ptr_non8 (i : ℕ) (hi : i < rs.length) (hy : c (N + 9 * i + 2) ≠ c (N + 9 * i + 5)) :
    ∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 8) →
      j = N + 9 * i + 6 ∨ j = N + 9 * i + 7 ∨ j = N + 9 * i + 8 := by
  intro j hj hcj
  by_cases h8 : j = N + 9 * i + 8
  · exact Or.inr (Or.inr h8)
  rcases ptr_nb8 N rs hrs i j (H2 _ (by omega) _ hj (Ne.symm h8) hcj.symm) with h | h | h | h
  · have := ptr_non2 N rs hrs c H1 H2 i hi hy (N + 9 * i + 8) (by omega) (by rw [← hcj, h])
    omega
  · have := ptr_non5 N rs hrs c H1 H2 i hi hy (N + 9 * i + 8) (by omega) (by rw [← hcj, h])
    omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem ptr_nonC (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3)
    (hy : c (N + 9 * i + 2) ≠ c (N + 9 * i + 5)) :
    (∀ j < N + 9 * rs.length, c j = c (N + 9 * i + 3 * cc + 2) →
      j = N + 9 * i + 3 * cc ∨ j = N + 9 * i + 3 * cc + 1 ∨ j = N + 9 * i + 3 * cc + 2) ∧
    c (N + 9 * i + 3 * cc) = c (N + 9 * i + 3 * cc + 2) ∧
    c (N + 9 * i + 3 * cc + 1) = c (N + 9 * i + 3 * cc + 2) := by
  have key : ∀ k, k < 9 → k % 3 = 2 →
      (∀ j < N + 9 * rs.length, c j = c (N + 9 * i + k) →
        j = N + 9 * i + (k - 2) ∨ j = N + 9 * i + (k - 1) ∨ j = N + 9 * i + k) →
      (∀ j < N + 9 * rs.length, c j = c (N + 9 * i + k) →
        j = N + 9 * i + (k - 2) ∨ j = N + 9 * i + (k - 1) ∨ j = N + 9 * i + k) ∧
      c (N + 9 * i + (k - 2)) = c (N + 9 * i + k) ∧
      c (N + 9 * i + (k - 1)) = c (N + 9 * i + k) := by
    intro k hk hk3 hs
    obtain ⟨h1, h2, -⟩ := ptr_sub3 _ (fun j => c j = c (N + 9 * i + k)) (H1 _ (by omega)) _ _ _
      (by omega) (by omega) (by omega) hs
    exact ⟨hs, h1, h2⟩
  interval_cases cc
  · exact key 2 (by omega) (by omega) (ptr_non2 N rs hrs c H1 H2 i hi hy)
  · exact key 5 (by omega) (by omega) (ptr_non5 N rs hrs c H1 H2 i hi hy)
  · exact key 8 (by omega) (by omega) (ptr_non8 N rs hrs c H1 H2 i hi hy)

end

theorem ptr_bwd (N : ℕ) (rs : List (List SatSym))
    (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3) (h : PTLang (PTW N rs)) :
    ∃ y : List Bool, ∀ p < N, covC rs y p = 1 := by
  obtain ⟨c, h1, h2⟩ := h
  rw [ptr_clauses, ptr_len] at h1 h2
  have hl : ∀ r ∈ rs, r.length = N := fun r hr => (hrs r hr).1
  let y : List Bool :=
    (List.range rs.length).map (fun i => decide (c (N + 9 * i + 2) = c (N + 9 * i + 5)))
  have hy : ∀ i < rs.length, y.getD i false = true ↔ c (N + 9 * i + 2) = c (N + 9 * i + 5) := by
    intro i hi; simp [y, List.getD_eq_getElem?_getD, hi]
  refine ⟨y, fun p hp => ?_⟩
  have hge : 1 ≤ covC rs y p := by
    obtain ⟨j, hj, hjp, hcj⟩ : ∃ j < N + 9 * rs.length, j ≠ p ∧ c j = c p := by
      by_contra hno
      push Not at hno
      exact ptr_sub2 _ (fun j => c j = c p) (h1 p (by omega)) p p
        (fun j hj hcj => Or.inl (by_contra fun hjp => hno j hj hjp hcj))
    obtain ⟨i, hi, cc, hc, hj', hS⟩ :=
      ptr_nbE N rs hl p j hp (h2 p (by omega) j hj (Ne.symm hjp) hcj.symm)
    by_cases hyi : c (N + 9 * i + 2) = c (N + 9 * i + 5)
    · exact (SetCover.sr_covC_pos rs y p).2 ⟨i, hi, (hy i hi).2 hyi, hS.1⟩
    · obtain ⟨hs, e0, e1⟩ := ptr_nonC N rs hl c h1 h2 i cc hi hc hyi
      have : c p = c (N + 9 * i + 3 * cc + 2) := by
        rcases hj' with rfl | rfl
        · rw [← hcj, e0]
        · rw [← hcj, e1]
      have := hs p (by omega) this
      omega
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
    obtain ⟨e1, e2⟩ := ptr_cenC N rs hl c h1 h2 i _ p hi hcc hp ⟨hpi, rfl⟩ ((hy i hi).1 hyi)
    obtain ⟨e1', -⟩ := ptr_cenC N rs hl c h1 h2 i' _ p hi' hcc' hp ⟨hpi', rfl⟩ ((hy i' hi').1 hyi')
    exact ptr_four _ (fun j => c j = c p) (h1 p (by omega)) p _ _ _ (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rfl e1.symm (e2.trans e1.symm) e1'.symm
  omega

end Pnp.Karp.PartTri
