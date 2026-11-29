import Pnp.Karp.TotDS
import Pnp.Karp.BipDSRedA

/-!
# TOTAL DOMINATING SET: correctness of the reduction from DOMINATING SET

`ds_iff_tds`: `DSLang x ↔ TDSLang (TDI x)`.  The rows of `TDI x` are the budget `zero^(2k)`
and `tdr_R rows = bdRow rows u (u < n) ++ [] ^ n`; the new graph on `2n` vertices has the
edges `u — n + v` with `v = u ∨ dAdj rows u v` (`tdr_adj`).

* (→) for a dominating set `D`, `D ∪ (n + D)` is a total dominating set;
* (←) for a total dominating set `D'`, both `D' ∩ [0, n)` and `{v | n + v ∈ D'}` dominate
  the original graph, and one of them has at most `k` vertices.
-/

namespace Pnp.Karp.TotDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.Clique Pnp.Karp.BipDS

/-- The rows of the new graph. -/
def tdr_R (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (bdRow rows) ++ List.replicate rows.length []

/-- The edge relation (one direction) of the new graph. -/
def tdr_E (rows : List (List SatSym)) (a b : ℕ) : Prop :=
  a < rows.length ∧ rows.length ≤ b ∧ b < 2 * rows.length ∧
    (b - rows.length = a ∨ dAdj rows a (b - rows.length))

theorem tdr_len (rows : List (List SatSym)) : (tdr_R rows).length = 2 * rows.length := by
  simp [tdr_R]; omega

theorem tdr_row (rows : List (List SatSym)) (a : ℕ) :
    (tdr_R rows).getD a [] = if a < rows.length then bdRow rows a else [] := by
  simp only [tdr_R, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_map, List.length_range]
  split_ifs <;> simp [List.getElem?_replicate, *] <;> split_ifs <;> rfl

theorem tdr_ent (rows : List (List SatSym)) (a b : ℕ) :
    ((tdr_R rows).getD a []).getD b zero = pos ↔ tdr_E rows a b := by
  rw [tdr_row, tdr_E]
  split_ifs with h1
  · rw [bdr_bdRow]; constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨h1, h4, h3, h5⟩
    · rintro ⟨-, h4, h3, h5⟩; exact ⟨h3, h4, h5⟩
  · simp only [List.getD_nil]; constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega

theorem tdr_adj (rows : List (List SatSym)) (a b : ℕ) :
    dAdj (tdr_R rows) a b ↔ tdr_E rows a b ∨ tdr_E rows b a := by
  unfold dAdj; rw [tdr_ent, tdr_ent]

theorem tdr_sep (rows : List (List SatSym)) (k : ℕ) :
    ∀ c ∈ List.replicate k zero :: tdr_R rows, sep ∉ c := by
  intro c hc
  simp only [tdr_R, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | ⟨-, rfl⟩
  · simp [List.mem_replicate]
  · simp only [bdRow, List.mem_map, not_exists, not_and]
    intro p _ h; split at h <;> cases h
  · exact List.not_mem_nil

theorem tdr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) :
    clauses (TDI x) = List.replicate (2 * kr.length) zero :: tdr_R rows := by
  have : TDI x = (List.replicate (2 * kr.length) zero :: tdr_R rows).flatMap (· ++ [sep]) := by
    simp only [TDI, h, tdr_R]
  rw [this]
  exact clauses_flatMap _ (tdr_sep rows _)

theorem tdr_dAdj_symm {rows : List (List SatSym)} {u v : ℕ} (h : dAdj rows u v) :
    dAdj rows v u := by
  unfold dAdj at *; tauto

/-- **DOMINATING SET ≤ TOTAL DOMINATING SET**: correctness of the instance `TDI x`. -/
theorem ds_iff_tds (x : List SatSym) : DSLang x ↔ TDSLang (TDI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : TDI x = [] := by simp only [TDI, hx]
    rw [hB]
    constructor
    · rintro ⟨kr, rows, he, -⟩; rw [hx] at he; cases he
    · rintro ⟨kr, rows, he, -⟩; cases he
  have hc := tdr_clauses hx
  unfold TDSLang DSLang
  rw [hc, hx]
  constructor
  · rintro ⟨kr', rows, he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    set n := rows.length with hn
    refine ⟨_, _, rfl, D ∪ D.image (n + ·), ?_, ?_, ?_⟩
    · rw [List.length_replicate]
      refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_image_le (s := D) (f := (n + ·))
      omega
    · rw [tdr_len]; intro u hu
      rcases Finset.mem_union.1 hu with hu | hu
      · have := hlt u hu; omega
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
        have := hlt w hw; omega
    · rw [tdr_len]; intro v hv
      by_cases h1 : v < n
      · rcases hdom v h1 with hin | ⟨u, hu, hadj⟩
        · refine ⟨n + v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hin),
            (tdr_adj _ _ _).2 (Or.inr ⟨h1, by omega, by omega, Or.inl (by omega)⟩)⟩
        · have hu' := hlt u hu
          refine ⟨n + u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu),
            (tdr_adj _ _ _).2 (Or.inr ⟨h1, by omega, by omega, Or.inr ?_⟩)⟩
          rw [show n + u - n = u by omega]; exact tdr_dAdj_symm hadj
      · rcases hdom (v - n) (by omega) with hin | ⟨u, hu, hadj⟩
        · refine ⟨v - n, Finset.mem_union_left _ hin,
            (tdr_adj _ _ _).2 (Or.inl ⟨by omega, by omega, hv, Or.inl rfl⟩)⟩
        · exact ⟨u, Finset.mem_union_left _ hu,
            (tdr_adj _ _ _).2 (Or.inl ⟨hlt u hu, by omega, hv, Or.inr hadj⟩)⟩
  · rintro ⟨kr', rows', he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨hk, rfl⟩ := he
    subst hk
    rw [tdr_len] at hlt hdom
    rw [List.length_replicate] at hcard
    set n := rows.length with hn
    set A := D.filter (· < n) with hA
    set B := (D.filter (n ≤ ·)).image (· - n) with hB
    have hAB : A.card + B.card ≤ 2 * kr.length := by
      have h1 : B.card ≤ (D.filter (n ≤ ·)).card := Finset.card_image_le
      have h2 := Finset.card_filter_add_card_filter_not (s := D) (p := (· < n))
      have h3 : D.filter (n ≤ ·) = D.filter (fun a => ¬ a < n) := by
        congr 1; ext a; omega
      rw [h3] at h1
      have h4 : A.card = (D.filter (· < n)).card := rfl
      omega
    by_cases hAk : A.card ≤ kr.length
    · refine ⟨_, _, rfl, A, hAk, fun u hu => (Finset.mem_filter.1 hu).2, ?_⟩
      intro v hv
      obtain ⟨a, ha, hadj⟩ := hdom (n + v) (by omega)
      rw [tdr_adj] at hadj; unfold tdr_E at hadj
      have han : a < n := by omega
      have haA : a ∈ A := Finset.mem_filter.2 ⟨ha, han⟩
      rcases hadj with ⟨-, -, -, h⟩ | ⟨h, -⟩
      · rw [show n + v - n = v by omega] at h
        obtain rfl | h := h
        · exact Or.inl haA
        · exact Or.inr ⟨a, haA, h⟩
      · omega
    · refine ⟨_, _, rfl, B, by omega, ?_, ?_⟩
      · intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        have := (Finset.mem_filter.1 ha); have := hlt a this.1; omega
      · intro v hv
        obtain ⟨a, ha, hadj⟩ := hdom v (by omega)
        rw [tdr_adj] at hadj; unfold tdr_E at hadj
        have hna : n ≤ a := by omega
        have haB : a - n ∈ B := Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hna⟩, rfl⟩
        rcases hadj with ⟨h, -⟩ | ⟨-, -, -, h⟩
        · omega
        · obtain h | h := h
          · exact Or.inl (h ▸ haB)
          · exact Or.inr ⟨a - n, haB, tdr_dAdj_symm h⟩

end Pnp.Karp.TotDS
