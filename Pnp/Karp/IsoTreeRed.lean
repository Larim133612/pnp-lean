import Pnp.Karp.IsoTree
import Pnp.Karp.HPath
import Pnp.Karp.CliqueRed

/-!
# ISOMORPHIC SPANNING TREE: correctness of the reduction from HAMILTONIAN PATH

`uhp_iff_ist`: `UHPathLang x ↔ ISTLang (istT x)`.  The tree `T` of `istT x` is the path
`0 - 1 - ⋯ - (n - 1)`; a bijection mapping it into the graph is a Hamiltonian path.
-/

namespace Pnp.Karp.IsoTree

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham Pnp.Karp.Clique

theorem isr_pRow_sep (i : ℕ) : sep ∉ pRow i := by
  unfold pRow; split_ifs <;> simp [List.mem_replicate]

theorem isr_clauses (x : List SatSym) :
    clauses (istT x) = List.replicate (clauses x).length zero ::
      (clauses x ++ (List.range (clauses x).length).map pRow) := by
  unfold istT
  apply clauses_flatMap
  intro c hc
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | h | ⟨i, -, rfl⟩
  · simp [List.mem_replicate]
  · exact sep_not_mem_clauses x c h
  · exact isr_pRow_sep i

theorem isr_pRow_get (u v : ℕ) : (pRow u).getD v zero = pos ↔ v + 1 = u := by
  unfold pRow
  split_ifs with h
  · simp [h]
  · rw [List.getD_eq_getElem?_getD]
    constructor
    · intro hv
      by_contra hne
      rcases Nat.lt_or_ge v (u - 1) with hl | hl
      · rw [List.getElem?_append_left (by simpa using hl)] at hv
        simp [hl] at hv
      · rw [List.getElem?_append_right (by simpa using hl)] at hv
        have : v - (u - 1) ≠ 0 := by omega
        simp [this] at hv
    · intro hv
      rw [List.getElem?_append_right (by simp; omega)]
      have : v - (u - 1) = 0 := by omega
      simp [this]

theorem isr_entR (n u v : ℕ) :
    entR ((List.range n).map pRow) u v = pos ↔ u < n ∧ v + 1 = u := by
  unfold entR
  rw [List.getD_eq_getElem?_getD (l := (List.range n).map pRow), List.getElem?_map]
  by_cases hu : u < n
  · simp only [hu, true_and]
    rw [List.getElem?_range hu, Option.map_some, Option.getD_some, isr_pRow_get]
  · rw [List.getElem?_eq_none (by simpa using hu)]
    simp [hu]

theorem isr_adjR (n u v : ℕ) :
    adjR ((List.range n).map pRow) u v ↔ (u < n ∧ v + 1 = u) ∨ (v < n ∧ u + 1 = v) := by
  unfold adjR; rw [isr_entR, isr_entR]

theorem isr_tree (n : ℕ) : IsTreeR n ((List.range n).map pRow) := by
  refine ⟨List.range n, fun i => i - 1, List.Perm.refl _, ?_, ?_⟩
  · intro i hi hl
    simp only [List.length_range] at hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hl, Option.getD_some,
      List.take_range, List.mem_range]
    simp only [Nat.min_eq_left hl.le]
    refine ⟨by omega, ?_⟩
    rw [isr_adjR]; left; exact ⟨hl, by omega⟩
  · intro u hu v hv h
    rw [isr_adjR] at h
    have htail : ∀ a, 1 ≤ a → a < n → a ∈ (List.range n).tail := by
      intro a ha1 ha2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.range_succ_eq_map, List.tail_cons, List.mem_map]
      exact ⟨a - 1, List.mem_range.2 (by omega), by omega⟩
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · left; exact ⟨htail u (by omega) hu, by simp; omega⟩
    · right; exact ⟨htail v (by omega) hv, by simp; omega⟩

/-- **Correctness of the reduction** HAMILTONIAN PATH → ISOMORPHIC SPANNING TREE. -/
theorem uhp_iff_ist (x : List SatSym) : UHPathLang x ↔ ISTLang (istT x) := by
  have key : ISTLang (istT x) ↔ IsTreeR (clauses x).length
      ((List.range (clauses x).length).map pRow) ∧
      ∃ f : ℕ → ℕ, ((List.range (clauses x).length).map f).Perm (List.range (clauses x).length) ∧
        ∀ u < (clauses x).length, ∀ v < (clauses x).length,
          adjR ((List.range (clauses x).length).map pRow) u v → adjU x (f u) (f v) := by
    unfold ISTLang
    rw [isr_clauses]
    have hT : List.drop (clauses x).length (clauses x ++ (List.range (clauses x).length).map pRow)
        = (List.range (clauses x).length).map pRow := List.drop_left
    have hG : List.take (clauses x).length (clauses x ++ (List.range (clauses x).length).map pRow)
        = clauses x := List.take_left
    constructor
    · rintro ⟨hr, rest, h, ht, f, hp, hc⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      simp only [List.length_replicate, hT, hG] at ht hp hc
      exact ⟨ht, f, hp, hc⟩
    · rintro ⟨ht, f, hp, hc⟩
      refine ⟨_, _, rfl, ?_⟩
      simp only [List.length_replicate, hT, hG]
      exact ⟨ht, f, hp, hc⟩
  rw [key]
  unfold UHPathLang
  refine ⟨fun ⟨σ, hp, hc⟩ => ⟨isr_tree _, fun i => σ.getD i 0, ?_, ?_⟩,
    fun ⟨_, f, hp, hc⟩ => ⟨(List.range (clauses x).length).map f, hp, ?_⟩⟩
  · have hl : σ.length = (clauses x).length := by simpa using hp.length_eq
    have : (List.range (clauses x).length).map (fun i => σ.getD i 0) = σ := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, h2]
    rw [this]; exact hp
  · have hl : σ.length = (clauses x).length := by simpa using hp.length_eq
    intro u hu v hv h
    rw [isr_adjR] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · subst h
      have := hc v (by omega)
      unfold adjU at this ⊢; exact this.symm
    · subst h
      exact hc u (by omega)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_map, List.getElem?_range (by omega), List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    exact hc i (by omega) (i + 1) hi ((isr_adjR _ _ _).2 (Or.inr ⟨hi, rfl⟩))

end Pnp.Karp.IsoTree
