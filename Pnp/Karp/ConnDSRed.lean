import Pnp.Karp.ConnDS
import Pnp.Karp.BipDSRedA

/-!
# CONNECTED DOMINATING SET: correctness of the reduction from DOMINATING SET

`ds_iff_cds`: `DSLang x ↔ CDSLang (CDI x)`.  The rows of `CDI x` are the budget `zero^k`
and `cdr_R rows = cdRow rows u (u < n) ++ [] ^ n`; the new graph on `2n` vertices is the
clique on `[0, n)` plus the edges `u — n + v` with `v = u ∨ dAdj rows u v` (`cdr_adj`).
-/

namespace Pnp.Karp.ConnDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.Clique

/-- The rows of the new graph. -/
def cdr_R (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (cdRow rows) ++ List.replicate rows.length []

/-- The edge relation (one direction) of the new graph. -/
def cdr_E (rows : List (List SatSym)) (a b : ℕ) : Prop :=
  a < rows.length ∧ b < 2 * rows.length ∧
    ((b < rows.length ∧ b ≠ a) ∨
      (rows.length ≤ b ∧ (b - rows.length = a ∨ dAdj rows a (b - rows.length))))

theorem cdr_len (rows : List (List SatSym)) : (cdr_R rows).length = 2 * rows.length := by
  simp [cdr_R]; omega

theorem cdr_row (rows : List (List SatSym)) (a : ℕ) :
    (cdr_R rows).getD a [] = if a < rows.length then cdRow rows a else [] := by
  simp only [cdr_R, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_map, List.length_range]
  split_ifs <;> simp [List.getElem?_replicate, *] <;> split_ifs <;> rfl

theorem cdr_cdRow (rows : List (List SatSym)) (u b : ℕ) :
    (cdRow rows u).getD b zero = pos ↔ b < 2 * rows.length ∧
      ((b < rows.length ∧ b ≠ u) ∨
        (rows.length ≤ b ∧ (b - rows.length = u ∨ dAdj rows u (b - rows.length)))) := by
  by_cases hb : b < 2 * rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa [cdRow] using hb)]
    simp only [cdRow, List.getElem_map, List.getElem_range, dAdj]
    split_ifs with h1 h2 h3 <;> simp_all
  · rw [List.getD_eq_default _ _ (by simp [cdRow]; omega)]; simp [hb]

theorem cdr_ent (rows : List (List SatSym)) (a b : ℕ) :
    ((cdr_R rows).getD a []).getD b zero = pos ↔ cdr_E rows a b := by
  rw [cdr_row, cdr_E]
  split_ifs with h1
  · rw [cdr_cdRow]; constructor
    · rintro ⟨h3, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨-, h3, h4⟩; exact ⟨h3, h4⟩
  · simp only [List.getD_nil]; constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega

theorem cdr_adj (rows : List (List SatSym)) (a b : ℕ) :
    dAdj (cdr_R rows) a b ↔ cdr_E rows a b ∨ cdr_E rows b a := by
  unfold dAdj; rw [cdr_ent, cdr_ent]

theorem cdr_sep (rows : List (List SatSym)) (k : ℕ) :
    ∀ c ∈ List.replicate k zero :: cdr_R rows, sep ∉ c := by
  intro c hc
  simp only [cdr_R, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | ⟨-, rfl⟩
  · simp [List.mem_replicate]
  · simp only [cdRow, List.mem_map, not_exists, not_and]
    intro p _ h; split at h
    · split at h <;> cases h
    · split at h <;> cases h
  · exact List.not_mem_nil

theorem cdr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) :
    clauses (CDI x) = List.replicate kr.length zero :: cdr_R rows := by
  have : CDI x = (List.replicate kr.length zero :: cdr_R rows).flatMap (· ++ [sep]) := by
    simp only [CDI, h, cdr_R]
  rw [this]
  exact clauses_flatMap _ (cdr_sep rows _)

theorem cdr_dAdj_symm {rows : List (List SatSym)} {u v : ℕ} (h : dAdj rows u v) :
    dAdj rows v u := by
  unfold dAdj at *; tauto

/-- **DOMINATING SET ≤ CONNECTED DOMINATING SET**: correctness of the instance `CDI x`. -/
theorem ds_iff_cds (x : List SatSym) : DSLang x ↔ CDSLang (CDI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : CDI x = [] := by simp only [CDI, hx]
    rw [hB]
    constructor
    · rintro ⟨kr, rows, he, -⟩; rw [hx] at he; cases he
    · rintro ⟨kr, rows, he, -⟩; cases he
  have hc := cdr_clauses hx
  unfold CDSLang DSLang
  rw [hc, hx]
  constructor
  · rintro ⟨kr', rows, he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    set n := rows.length with hn
    refine ⟨_, _, rfl, D, by simpa using hcard, ?_, ?_, ?_⟩
    · rw [cdr_len]; intro u hu; have := hlt u hu; omega
    · rw [cdr_len]; intro v hv
      by_cases h1 : v < n
      · rcases hdom v h1 with hin | ⟨u, hu, -⟩
        · exact Or.inl hin
        · by_cases hvD : v ∈ D
          · exact Or.inl hvD
          · refine Or.inr ⟨u, hu, (cdr_adj _ _ _).2 (Or.inl ⟨hlt u hu, by omega, Or.inl ⟨h1, ?_⟩⟩)⟩
            rintro rfl; exact hvD hu
      · rcases hdom (v - n) (by omega) with hin | ⟨u, hu, hadj⟩
        · exact Or.inr ⟨v - n, hin,
            (cdr_adj _ _ _).2 (Or.inl ⟨hlt _ hin, hv, Or.inr ⟨by omega, Or.inl rfl⟩⟩)⟩
        · exact Or.inr ⟨u, hu,
            (cdr_adj _ _ _).2 (Or.inl ⟨hlt u hu, hv, Or.inr ⟨by omega, Or.inr hadj⟩⟩)⟩
    · intro u hu v hv
      by_cases huv : u = v
      · subst huv
        exact ⟨[u], rfl, rfl, by simpa using hu, List.isChain_singleton _⟩
      · refine ⟨[u, v], rfl, rfl, by simp [hu, hv], ?_⟩
        refine List.isChain_pair.2 ((cdr_adj _ _ _).2 (Or.inl ⟨hlt u hu, ?_, Or.inl ⟨hlt v hv, ?_⟩⟩))
        · have := hlt v hv; omega
        · exact fun h => huv h.symm
  · rintro ⟨kr', rows', he, D, hcard, hlt, hdom, -⟩
    simp only [List.cons.injEq] at he
    obtain ⟨hk, rfl⟩ := he
    subst hk
    rw [cdr_len] at hlt hdom
    rw [List.length_replicate] at hcard
    set n := rows.length with hn
    set A := D.image (fun a => if a < n then a else a - n) with hA
    refine ⟨_, _, rfl, A, (Finset.card_image_le).trans hcard, ?_, ?_⟩
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      have := hlt a ha
      split_ifs <;> omega
    · intro v hv
      rcases hdom (n + v) (by omega) with hin | ⟨a, ha, hadj⟩
      · refine Or.inl (Finset.mem_image.2 ⟨n + v, hin, ?_⟩)
        rw [if_neg (by omega)]; omega
      · rw [cdr_adj] at hadj; unfold cdr_E at hadj
        have han : a < n := by omega
        have haA : a ∈ A := Finset.mem_image.2 ⟨a, ha, if_pos han⟩
        rcases hadj with ⟨-, -, h⟩ | ⟨h, -⟩
        · rcases h with ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · rw [show n + v - n = v by omega] at h
            obtain rfl | h := h
            · exact Or.inl haA
            · exact Or.inr ⟨a, haA, h⟩
        · omega

end Pnp.Karp.ConnDS
