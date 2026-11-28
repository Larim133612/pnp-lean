import Pnp.Karp.PartTriRedB

/-! Helpers for `PartTriRed`: adjacency in `ptRows N rs`, class counting. -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

theorem ptr_clauses (N : ℕ) (rs : List (List SatSym)) : clauses (PTW N rs) = ptRows N rs := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [ptRows, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with hc | ⟨i, -, hc⟩
  · rw [List.eq_of_mem_replicate hc]; simp
  · simp only [gad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [zr, List.mem_replicate, ptr_selP_sep]

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N)
include hrs

theorem ptr_adj (a b : ℕ) : Adj (ptRows N rs) a b ↔ ptr_E N rs a b ∨ ptr_E N rs b a := by
  unfold Adj; rw [ptr_ent N rs hrs, ptr_ent N rs hrs]

theorem ptr_nb2 (i b : ℕ) (h : Adj (ptRows N rs) (N + 9 * i + 2) b) :
    b = N + 9 * i ∨ b = N + 9 * i + 1 ∨ b = N + 9 * i + 5 ∨ b = N + 9 * i + 8 := by
  rcases (ptr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', rfl, hR⟩
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = 2 := by omega
    simp only [ptr_R] at hR; omega
  · interval_cases k' <;> simp only [ptr_R] at hR <;> omega

theorem ptr_nb5 (i b : ℕ) (h : Adj (ptRows N rs) (N + 9 * i + 5) b) :
    b = N + 9 * i + 2 ∨ b = N + 9 * i + 3 ∨ b = N + 9 * i + 4 ∨ b = N + 9 * i + 8 := by
  rcases (ptr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', rfl, hR⟩
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = 5 := by omega
    simp only [ptr_R] at hR; omega
  · interval_cases k' <;> simp only [ptr_R] at hR <;> omega

theorem ptr_nb8 (i b : ℕ) (h : Adj (ptRows N rs) (N + 9 * i + 8) b) :
    b = N + 9 * i + 2 ∨ b = N + 9 * i + 5 ∨ b = N + 9 * i + 6 ∨ b = N + 9 * i + 7 := by
  rcases (ptr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', rfl, hR⟩
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = 8 := by omega
    simp only [ptr_R] at hR; omega
  · interval_cases k' <;> simp only [ptr_R] at hR <;> omega

theorem ptr_nbC (i cc b : ℕ) (hc : cc < 3) (h : Adj (ptRows N rs) (N + 9 * i + 3 * cc) b) :
    b = N + 9 * i + 3 * cc + 1 ∨ b = N + 9 * i + 3 * cc + 2 ∨
      (b < N ∧ ptr_S (rs.getD i []) cc b) := by
  rcases (ptr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he, hR⟩ | ⟨i', -, k', hk', he, hR⟩
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = 3 * cc := by omega
    interval_cases cc <;> simp only [ptr_R] at hR <;> exact Or.inr (Or.inr hR)
  · subst he
    interval_cases k' <;> simp only [ptr_R] at hR <;> omega

theorem ptr_nbE (e b : ℕ) (he : e < N) (h : Adj (ptRows N rs) e b) :
    ∃ i < rs.length, ∃ cc < 3, (b = N + 9 * i + 3 * cc ∨ b = N + 9 * i + 3 * cc + 1) ∧
      ptr_S (rs.getD i []) cc e := by
  rcases (ptr_adj N rs hrs _ _).1 h with ⟨i', -, k', hk', he', hR⟩ | ⟨i', hi', k', hk', rfl, hR⟩
  · omega
  · interval_cases k' <;> simp only [ptr_R] at hR
    · exact ⟨i', hi', 0, by omega, by omega, hR.2⟩
    · rcases hR with hR | hR
      · exact ⟨i', hi', 0, by omega, by omega, hR.2⟩
      · omega
    · omega
    · exact ⟨i', hi', 1, by omega, by omega, hR.2⟩
    · rcases hR with hR | hR
      · exact ⟨i', hi', 1, by omega, by omega, hR.2⟩
      · omega
    · omega
    · exact ⟨i', hi', 2, by omega, by omega, hR.2⟩
    · rcases hR with hR | hR
      · exact ⟨i', hi', 2, by omega, by omega, hR.2⟩
      · omega
    · omega

theorem ptr_pe_cen (i : ℕ) (hi : i < rs.length) :
    Adj (ptRows N rs) (N + 9 * i + 2) (N + 9 * i + 5) ∧
    Adj (ptRows N rs) (N + 9 * i + 2) (N + 9 * i + 8) ∧
    Adj (ptRows N rs) (N + 9 * i + 5) (N + 9 * i + 8) := by
  refine ⟨(ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 5, by omega, rfl, by simp [ptr_R]⟩),
    (ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 8, by omega, rfl, by simp [ptr_R]⟩),
    (ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 8, by omega, rfl, by simp [ptr_R]⟩)⟩

theorem ptr_pe_cor (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3) :
    Adj (ptRows N rs) (N + 9 * i + 3 * cc) (N + 9 * i + 3 * cc + 1) ∧
    Adj (ptRows N rs) (N + 9 * i + 3 * cc) (N + 9 * i + 3 * cc + 2) ∧
    Adj (ptRows N rs) (N + 9 * i + 3 * cc + 1) (N + 9 * i + 3 * cc + 2) := by
  refine ⟨(ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc + 1, by omega, by omega, ?_⟩),
    (ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc + 2, by omega, by omega, ?_⟩),
    (ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc + 2, by omega, by omega, ?_⟩)⟩ <;>
  interval_cases cc <;> simp [ptr_R]

theorem ptr_pe_el (i cc e : ℕ) (hi : i < rs.length) (hc : cc < 3) (he : e < N)
    (hS : ptr_S (rs.getD i []) cc e) :
    Adj (ptRows N rs) e (N + 9 * i + 3 * cc) ∧ Adj (ptRows N rs) e (N + 9 * i + 3 * cc + 1) := by
  refine ⟨(ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc, by omega, by omega, ?_⟩),
    (ptr_adj N rs hrs _ _).2 (Or.inr ⟨i, hi, 3 * cc + 1, by omega, by omega, ?_⟩)⟩ <;>
  interval_cases cc <;> simp only [ptr_R] <;> first | exact ⟨he, hS⟩ | exact Or.inl ⟨he, hS⟩

end

/-! ## Counting classes -/

theorem ptr_lenF (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter (fun j => decide (p j))).length = ((Finset.range n).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1; ext j; simp

theorem ptr_sub3 (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h3 : ((List.range n).filter (fun j => decide (p j))).length = 3) (a b d : ℕ)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hs : ∀ j < n, p j → j = a ∨ j = b ∨ j = d) : p a ∧ p b ∧ p d := by
  rw [ptr_lenF] at h3
  have hsub : (Finset.range n).filter p ⊆ {a, b, d} := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rcases hs j hj.1 hj.2 with rfl | rfl | rfl <;> simp
  have hc : ({a, b, d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, h3])
  have : ∀ x ∈ ({a, b, d} : Finset ℕ), p x := by
    intro x hx; rw [← heq, Finset.mem_filter] at hx; exact hx.2
  exact ⟨this a (by simp), this b (by simp), this d (by simp)⟩

theorem ptr_sub2 (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h3 : ((List.range n).filter (fun j => decide (p j))).length = 3) (a b : ℕ)
    (hs : ∀ j < n, p j → j = a ∨ j = b) : False := by
  rw [ptr_lenF] at h3
  have hsub : (Finset.range n).filter p ⊆ {a, b} := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rcases hs j hj.1 hj.2 with rfl | rfl <;> simp
  have := Finset.card_le_card hsub
  have := Finset.card_le_two (a := a) (b := b)
  omega

theorem ptr_four (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h3 : ((List.range n).filter (fun j => decide (p j))).length = 3) (a b d e : ℕ)
    (ha : a < n) (hb : b < n) (hd : d < n) (he : e < n)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (pa : p a) (pb : p b) (pd : p d) (pe : p e) : False := by
  rw [ptr_lenF] at h3
  have hsub : ({a, b, d, e} : Finset ℕ) ⊆ (Finset.range n).filter p := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [*]
  have hc : ({a, b, d, e} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbd, hbe]), Finset.card_pair hde]
  have := Finset.card_le_card hsub
  omega

theorem ptr_card3 (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (a b d : ℕ)
    (ha : a < n) (hb : b < n) (hd : d < n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hs : ∀ j < n, p j ↔ j = a ∨ j = b ∨ j = d) :
    ((List.range n).filter (fun j => decide (p j))).length = 3 := by
  rw [ptr_lenF]
  have : (Finset.range n).filter p = {a, b, d} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact (hs j h1).1 h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨ha, (hs _ ha).2 (Or.inl rfl)⟩
      · exact ⟨hb, (hs _ hb).2 (Or.inr (Or.inl rfl))⟩
      · exact ⟨hd, (hs _ hd).2 (Or.inr (Or.inr rfl))⟩
  rw [this, Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]

end Pnp.Karp.PartTri
