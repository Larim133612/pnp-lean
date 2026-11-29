import Pnp.Karp.ConnDSProgA
import Pnp.Karp.ConnDSRed

/-!
# The CONNECTED DOMINATING SET reduction program (part B): the printed word

The program prints `cdp_CDI x`, which differs from `CDI x` only by a loop at every `u < n`
(row `u` starts with `pos ^ n` instead of `pos ^ u zero pos ^ (n - 1 - u)`).
`cdp_ds_iff`: `DSLang x ↔ CDSLang (cdp_CDI x)` (same proof as `ds_iff_cds`).
-/

namespace Pnp.Karp.ConnDS

open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.Clique Pnp.Karp.BipDS Pnp.Karp.TotDS

/-- The printed row `u < n` (without the separator). -/
def cdp_row2 (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  List.replicate rows.length pos ++ bdp_seg rows u 0 rows.length

/-- The rows of the printed graph. -/
def cdp_R (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (cdp_row2 rows) ++ List.replicate rows.length []

/-- The printed word. -/
def cdp_CDI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate kr.length zero :: cdp_R rows).flatMap (· ++ [sep])

/-- The printed word for `kr :: rows`, in printing order. -/
def cdp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (List.replicate kr.length zero ++ [sep]) ++
    (cdp_oRows rows 0 rows.length ++ (List.replicate rows.length [sep]).flatten)

theorem cdp_CDI_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) : cdp_CDI w = cdp_out kr rows := by
  unfold cdp_CDI
  rw [h]
  simp only [cdp_R, List.flatMap_cons, List.flatMap_append, List.flatMap_map, bdp_flatMap_rep,
    cdp_out, cdp_oRows, List.nil_append]
  have e : (List.range rows.length).flatMap (fun u => cdp_row2 rows u ++ [sep]) =
      (List.range' 0 rows.length).flatMap (cdp_oRow rows) := by
    rw [List.range_eq_range']
    refine List.flatMap_congr fun u _ => ?_
    rw [cdp_row2, cdp_oRow]
  rw [e]

/-- The edge relation (one direction) of the printed graph. -/
def cdp_E (rows : List (List SatSym)) (a b : ℕ) : Prop :=
  a < rows.length ∧ b < 2 * rows.length ∧
    (b < rows.length ∨
      (rows.length ≤ b ∧ (b - rows.length = a ∨ dAdj rows a (b - rows.length))))

theorem cdp_len (rows : List (List SatSym)) : (cdp_R rows).length = 2 * rows.length := by
  simp [cdp_R]; omega

theorem cdp_rowD (rows : List (List SatSym)) (a : ℕ) :
    (cdp_R rows).getD a [] = if a < rows.length then cdp_row2 rows a else [] := by
  simp only [cdp_R, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  simp only [List.length_map, List.length_range]
  split_ifs <;> simp [List.getElem?_replicate, *] <;> split_ifs <;> rfl

theorem cdp_row2_ent (rows : List (List SatSym)) (u b : ℕ) :
    (cdp_row2 rows u).getD b zero = pos ↔ b < 2 * rows.length ∧
      (b < rows.length ∨
        (rows.length ≤ b ∧ (b - rows.length = u ∨ dAdj rows u (b - rows.length)))) := by
  by_cases hb : b < rows.length
  · simp only [cdp_row2, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using hb)]
    simp [List.getElem?_replicate, hb]; omega
  · have e : (cdp_row2 rows u).getD b zero = (bdRow rows u).getD b zero := by
      simp only [cdp_row2, bdp_bdRow, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp
    rw [e, bdr_bdRow]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
    · rintro ⟨h1, h | ⟨h2, h3⟩⟩
      · exact absurd h hb
      · exact ⟨h1, h2, h3⟩

theorem cdp_ent (rows : List (List SatSym)) (a b : ℕ) :
    ((cdp_R rows).getD a []).getD b zero = pos ↔ cdp_E rows a b := by
  rw [cdp_rowD, cdp_E]
  split_ifs with h1
  · rw [cdp_row2_ent]; constructor
    · rintro ⟨h3, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨-, h3, h4⟩; exact ⟨h3, h4⟩
  · simp only [List.getD_nil]; constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega

theorem cdp_adj (rows : List (List SatSym)) (a b : ℕ) :
    dAdj (cdp_R rows) a b ↔ cdp_E rows a b ∨ cdp_E rows b a := by
  unfold dAdj; rw [cdp_ent, cdp_ent]

theorem cdp_sep (rows : List (List SatSym)) (k : ℕ) :
    ∀ c ∈ List.replicate k zero :: cdp_R rows, sep ∉ c := by
  intro c hc
  simp only [cdp_R, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | ⟨-, rfl⟩
  · simp [List.mem_replicate]
  · intro hm
    simp only [cdp_row2, List.mem_append, List.mem_replicate] at hm
    rcases hm with ⟨-, h⟩ | hm
    · cases h
    · have : sep ∈ bdRow rows u := by
        rw [bdp_bdRow]; exact List.mem_append_right _ hm
      simp only [bdRow, List.mem_map] at this
      obtain ⟨p, _, h⟩ := this
      split at h <;> cases h
  · exact List.not_mem_nil

theorem cdp_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) :
    clauses (cdp_CDI x) = List.replicate kr.length zero :: cdp_R rows := by
  have : cdp_CDI x =
      (List.replicate kr.length zero :: cdp_R rows).flatMap (· ++ [sep]) := by
    simp only [cdp_CDI, h]
  rw [this]
  exact clauses_flatMap _ (cdp_sep rows _)

/-- **DOMINATING SET ≤ CONNECTED DOMINATING SET** for the printed word `cdp_CDI x`. -/
theorem cdp_ds_iff (x : List SatSym) : DSLang x ↔ CDSLang (cdp_CDI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : cdp_CDI x = [] := by simp only [cdp_CDI, hx]
    rw [hB]
    constructor
    · rintro ⟨kr, rows, he, -⟩; rw [hx] at he; cases he
    · rintro ⟨kr, rows, he, -⟩; cases he
  have hc := cdp_clauses hx
  unfold CDSLang DSLang
  rw [hc, hx]
  constructor
  · rintro ⟨kr', rows, he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    set n := rows.length with hn
    refine ⟨_, _, rfl, D, by simpa using hcard, ?_, ?_, ?_⟩
    · rw [cdp_len]; intro u hu; have := hlt u hu; omega
    · rw [cdp_len]; intro v hv
      by_cases h1 : v < n
      · rcases hdom v h1 with hin | ⟨u, hu, -⟩
        · exact Or.inl hin
        · exact Or.inr ⟨u, hu, (cdp_adj _ _ _).2 (Or.inl ⟨hlt u hu, by omega, Or.inl h1⟩)⟩
      · rcases hdom (v - n) (by omega) with hin | ⟨u, hu, hadj⟩
        · exact Or.inr ⟨v - n, hin,
            (cdp_adj _ _ _).2 (Or.inl ⟨hlt _ hin, hv, Or.inr ⟨by omega, Or.inl rfl⟩⟩)⟩
        · exact Or.inr ⟨u, hu,
            (cdp_adj _ _ _).2 (Or.inl ⟨hlt u hu, hv, Or.inr ⟨by omega, Or.inr hadj⟩⟩)⟩
    · intro u hu v hv
      refine ⟨[u, v], rfl, rfl, by simp [hu, hv], ?_⟩
      have := hlt v hv
      exact List.isChain_pair.2 ((cdp_adj _ _ _).2 (Or.inl ⟨hlt u hu, by omega, Or.inl this⟩))
  · rintro ⟨kr', rows', he, D, hcard, hlt, hdom, -⟩
    simp only [List.cons.injEq] at he
    obtain ⟨hk, rfl⟩ := he
    subst hk
    rw [cdp_len] at hlt hdom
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
      · rw [cdp_adj] at hadj; unfold cdp_E at hadj
        have han : a < n := by omega
        have haA : a ∈ A := Finset.mem_image.2 ⟨a, ha, if_pos han⟩
        rcases hadj with ⟨-, -, h⟩ | ⟨h, -⟩
        · rcases h with h | ⟨-, h⟩
          · omega
          · rw [show n + v - n = v by omega] at h
            obtain rfl | h := h
            · exact Or.inl haA
            · exact Or.inr ⟨a, haA, h⟩
        · omega

end Pnp.Karp.ConnDS
