import Pnp.Karp.SetSplit
import Pnp.Karp.NAERed
import Pnp.Karp.CliqueRed

/-!
# SET SPLITTING: correctness of the reduction from NAE-3SAT

`ssr_gen`: a dense CNF word `x` is NAE-satisfiable iff `ssT x` has a splitting partition;
`sat_iff_ss`: `SATLang w ↔ SSLang (SSI w)`.
-/

namespace Pnp.Karp.SetSplit

open Pnp.CookLevin SatSym Pnp.Karp.NAE Pnp.Karp.Clique

theorem ssr_dg : ∀ (c : List SatSym) (i b : ℕ), b < 2 →
    (dbl c).getD (2 * i + b) zero = (dblS (c.getD i zero)).getD b zero
  | [], i, b, hb => by
    interval_cases b <;> simp [dbl, dblS]
  | s :: c, 0, b, hb => by
    have hl : (dblS s).length = 2 := by cases s <;> rfl
    simp only [dbl, List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hl ▸ hb)]
  | s :: c, i + 1, b, hb => by
    have hl : (dblS s).length = 2 := by cases s <;> rfl
    have := ssr_dg c i b hb
    simp only [dbl, List.flatMap_cons, List.getD_cons_succ] at this ⊢
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_append_right (by omega), hl,
      show 2 * (i + 1) + b - 2 = 2 * i + b by omega, this]

theorem ssr_even (c : List SatSym) (i : ℕ) :
    (dbl c).getD (2 * i) zero = pos ↔ c.getD i zero = pos := by
  have := ssr_dg c i 0 (by omega)
  rw [Nat.add_zero] at this
  rw [this]; cases c.getD i zero <;> simp [dblS]

theorem ssr_odd (c : List SatSym) (i : ℕ) :
    (dbl c).getD (2 * i + 1) zero = pos ↔ c.getD i zero = neg := by
  rw [ssr_dg c i 1 (by omega)]; cases c.getD i zero <;> simp [dblS]

theorem ssr_lt {c : List SatSym} {i : ℕ} (h : c.getD i zero ≠ zero) : i < c.length := by
  by_contra hc
  exact h (List.getD_eq_default _ _ (by omega))

theorem ssr_mem (c : List SatSym) (e : ℕ) (h : (dbl c).getD e zero = pos) :
    (e = 2 * (e / 2) ∧ c.getD (e / 2) zero = pos) ∨
      (e = 2 * (e / 2) + 1 ∧ c.getD (e / 2) zero = neg) := by
  rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
  · left
    have he : e = 2 * (e / 2) := by omega
    refine ⟨he, ?_⟩
    rw [he] at h; exact (ssr_even c _).1 h
  · right
    have he : e = 2 * (e / 2) + 1 := by omega
    refine ⟨he, ?_⟩
    rw [he] at h; exact (ssr_odd c _).1 h

theorem ssr_pair (i e : ℕ) : (pairRow i).getD e zero = pos ↔ e = 2 * i ∨ e = 2 * i + 1 := by
  simp only [pairRow, List.getD_eq_getElem?_getD]
  rcases lt_or_ge e (2 * i) with h | h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]; omega
  · rw [List.getElem?_append_right (by simpa using h)]
    simp only [List.length_replicate]
    rcases Nat.lt_or_ge (e - 2 * i) 2 with h' | h'
    · interval_cases hk : e - 2 * i <;> simp <;> omega
    · rw [List.getElem?_eq_none (by simpa using h')]; simp; omega

theorem ssr_split_pair (χ : ℕ → Bool) (i : ℕ) :
    Split χ (pairRow i) ↔ χ (2 * i + 1) = !χ (2 * i) := by
  simp only [Split, ssr_pair]
  constructor
  · rintro ⟨⟨e, he, h1⟩, ⟨f, hf, h2⟩⟩
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp_all
  · intro h
    cases h0 : χ (2 * i) <;> rw [h0] at h
    · exact ⟨⟨_, Or.inr rfl, h⟩, ⟨_, Or.inl rfl, h0⟩⟩
    · exact ⟨⟨_, Or.inl rfl, h0⟩, ⟨_, Or.inr rfl, h⟩⟩

theorem ssr_sep_dbl (c : List SatSym) : sep ∉ dbl c := by
  simp only [dbl, List.mem_flatMap, not_exists, not_and]
  intro s _; cases s <;> simp [dblS]

theorem ssr_clauses (x : List SatSym) :
    clauses (ssT x) = (clauses x).map dbl ++ (List.range x.length).map pairRow := by
  refine clauses_flatMap _ fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; exact ssr_sep_dbl d
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc; simp [pairRow]

theorem ssr_len_aux : ∀ (L : List (List SatSym)), ∀ c ∈ L,
    c.length ≤ (L.flatMap (· ++ [sep])).length
  | [], c, hc => by simp at hc
  | d :: L, c, hc => by
    simp only [List.flatMap_cons, List.length_append, List.length_singleton]
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := ssr_len_aux L c hc; omega

theorem ssr_len (x c : List SatSym) (hc : c ∈ clauses x) : c.length ≤ x.length :=
  (ssr_len_aux _ c hc).trans (length_trunc_le x)

theorem ssr_gen (x : List SatSym) :
    (∃ a : ℕ → Bool, ∀ c ∈ clauses x, NAESat a c) ↔ SSLang (ssT x) := by
  simp only [SSLang, ssr_clauses, List.forall_mem_append, List.forall_mem_map,
    List.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    let χ : ℕ → Bool := fun e => if e % 2 = 0 then a (e / 2) else !a (e / 2)
    have h0 : ∀ i, χ (2 * i) = a i := fun i => by
      simp only [χ]; rw [if_pos (by omega)]; congr 1; omega
    have h1 : ∀ i, χ (2 * i + 1) = !a i := fun i => by
      simp only [χ]; rw [if_neg (by omega)]; congr 2; omega
    refine ⟨χ, fun c hc => ?_, fun i _ => (ssr_split_pair χ i).2 (by rw [h0, h1])⟩
    obtain ⟨⟨j, _, hj⟩, ⟨k, _, hk⟩⟩ := ha c hc
    constructor
    · revert hj; cases hs : c.getD j zero <;> simp only [litTrue] <;> intro hj
      · exact ⟨2 * j, (ssr_even c j).2 hs, by rw [h0, hj]⟩
      · exact ⟨2 * j + 1, (ssr_odd c j).2 hs, by rw [h1, hj]; rfl⟩
      · exact hj.elim
      · exact hj.elim
    · revert hk; cases hs : c.getD k zero <;> simp only [litTrue] <;> intro hk
      · exact ⟨2 * k, (ssr_even c k).2 hs, by rw [h0]; simpa using hk⟩
      · exact ⟨2 * k + 1, (ssr_odd c k).2 hs, by rw [h1, hk]⟩
      · exact hk.elim
      · exact hk.elim
  · rintro ⟨χ, hc, hp⟩
    refine ⟨fun i => χ (2 * i), fun c hcx => ?_⟩
    have hpair : ∀ i, i < c.length → χ (2 * i + 1) = !χ (2 * i) := fun i hi =>
      (ssr_split_pair χ i).1 (hp i (lt_of_lt_of_le hi (ssr_len x c hcx)))
    obtain ⟨⟨e, he, h1⟩, ⟨f, hf, h2⟩⟩ := hc c hcx
    constructor
    · rcases ssr_mem c e he with ⟨hee, hs⟩ | ⟨hee, hs⟩
      · refine ⟨e / 2, ssr_lt (by rw [hs]; decide), ?_⟩
        rw [hs]; show χ (2 * (e / 2)) = true; rw [← hee]; exact h1
      · have hl := ssr_lt (c := c) (i := e / 2) (by rw [hs]; decide)
        refine ⟨e / 2, hl, ?_⟩
        rw [hs]; show χ (2 * (e / 2)) = false
        have := hpair _ hl; rw [← hee, h1] at this
        revert this; cases χ (2 * (e / 2)) <;> simp
    · rcases ssr_mem c f hf with ⟨hee, hs⟩ | ⟨hee, hs⟩
      · refine ⟨f / 2, ssr_lt (by rw [hs]; decide), ?_⟩
        rw [hs]; show (!χ (2 * (f / 2))) = true; rw [← hee, h2]; rfl
      · have hl := ssr_lt (c := c) (i := f / 2) (by rw [hs]; decide)
        refine ⟨f / 2, hl, ?_⟩
        rw [hs]; show (!χ (2 * (f / 2))) = false
        have := hpair _ hl; rw [← hee, h2] at this
        revert this; cases χ (2 * (f / 2)) <;> simp

theorem sat_iff_ss (w : List SatSym) : SATLang w ↔ SSLang (SSI w) :=
  (sat_iff_nae w).trans ⟨fun h => (ssr_gen _).mp h.2, fun h => ⟨is3_naeI w, (ssr_gen _).mpr h⟩⟩

end Pnp.Karp.SetSplit
