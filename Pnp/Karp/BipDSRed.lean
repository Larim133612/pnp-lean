import Pnp.Karp.BipDSRedA

/-!
# Bipartite DOMINATING SET: correctness of the reduction from DOMINATING SET

`ds_iff_bds`: `DSLang x ↔ BDSLang (BDI x)`.  With `n = |rows|` the new graph has the edges
`u — n + v` (`v = u ∨ dAdj rows u v`), `x — u` (`x = 2n`, `u < n`) and `x — y` (`y = 2n + 1`)
(`bdr_adj`); it is 2-coloured by `a ↦ (n ≤ a ≤ 2n)`.

* (→) `D ∪ {x}` dominates: `u < n` by `x`, `n + v` by `v` or its neighbour in `D`, `y` by `x`;
* (←) `y` forces `x` or `y` into `D'`; the image of `D' ∩ [0, 2n)` under `a ↦ a mod n`
  (`a` or `a - n`) has size `≤ k` and dominates: the dominator of `n + v` is some `u < n`
  with `u = v` or `dAdj rows u v`.
-/

namespace Pnp.Karp.BipDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.Clique

theorem bdr_adj (rows : List (List SatSym)) (a b : ℕ) :
    dAdj (bdrR rows) a b ↔ bdrE rows a b ∨ bdrE rows b a := by
  unfold dAdj; rw [bdr_ent, bdr_ent]

theorem bdr_sep (rows : List (List SatSym)) (k : ℕ) :
    ∀ c ∈ List.replicate k zero :: bdrR rows, sep ∉ c := by
  intro c hc
  simp only [bdrR, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate, or_assoc] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | ⟨-, rfl⟩ | rfl | rfl | h
  · simp [List.mem_replicate]
  · simp only [bdRow, List.mem_map, not_exists, not_and]
    intro p _ h; split at h <;> cases h
  all_goals first | exact List.not_mem_nil | simp [bdrX, List.mem_replicate] | exact absurd h (List.not_mem_nil)

theorem bdr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) :
    clauses (BDI x) = List.replicate (kr.length + 1) zero :: bdrR rows := by
  have : BDI x = (List.replicate (kr.length + 1) zero :: bdrR rows).flatMap (· ++ [sep]) := by
    simp only [BDI, h, bdrR, bdrX]
  rw [this]
  exact clauses_flatMap _ (bdr_sep rows _)

/-- **DOMINATING SET ≤ bipartite DOMINATING SET**: correctness of the instance `BDI x`. -/
theorem ds_iff_bds (x : List SatSym) : DSLang x ↔ BDSLang (BDI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : BDI x = [] := by simp only [BDI, hx]
    rw [hB]
    constructor
    · rintro ⟨kr, rows, he, -⟩; rw [hx] at he; cases he
    · rintro ⟨-, kr, rows, he, -⟩; cases he
  have hc := bdr_clauses hx
  unfold BDSLang DSLang
  rw [hc, hx]
  constructor
  · rintro ⟨kr', rows, he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨fun a => decide (rows.length ≤ a ∧ a ≤ 2 * rows.length), ?_⟩, _, _, rfl,
      insert (2 * rows.length) D, ?_, ?_, ?_⟩
    · rw [bdr_len]; intro a _ b _ hab
      rw [bdr_adj] at hab
      unfold bdrE at hab
      intro he
      simp only [decide_eq_decide] at he
      omega
    · rw [List.length_replicate]; exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [bdr_len]; intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · omega
      · have := hlt u hu; omega
    · rw [bdr_len]; intro v hv
      by_cases h1 : v < rows.length
      · exact Or.inr ⟨_, Finset.mem_insert_self _ _, (bdr_adj _ _ _).2
          (Or.inl (Or.inr ⟨rfl, Or.inl h1⟩))⟩
      by_cases h2 : v < 2 * rows.length
      · rcases hdom (v - rows.length) (by omega) with hin | ⟨u, hu, hadj⟩
        · exact Or.inr ⟨_, Finset.mem_insert_of_mem hin, (bdr_adj _ _ _).2
            (Or.inl (Or.inl ⟨by omega, by omega, h2, Or.inl rfl⟩))⟩
        · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, (bdr_adj _ _ _).2
            (Or.inl (Or.inl ⟨hlt u hu, by omega, h2, Or.inr hadj⟩))⟩
      by_cases h3 : v = 2 * rows.length
      · exact Or.inl (h3 ▸ Finset.mem_insert_self _ _)
      · exact Or.inr ⟨_, Finset.mem_insert_self _ _, (bdr_adj _ _ _).2
          (Or.inl (Or.inr ⟨rfl, Or.inr (by omega)⟩))⟩
  · rintro ⟨-, kr', rows', he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨hk, rfl⟩ := he
    subst hk
    rw [bdr_len] at hlt hdom
    rw [List.length_replicate] at hcard
    set n := rows.length with hn
    -- `x` or `y` is in `D`
    obtain ⟨z, hz, hz2⟩ : ∃ z ∈ D, 2 * n ≤ z := by
      rcases hdom (2 * n + 1) (by omega) with hin | ⟨a, ha, hadj⟩
      · exact ⟨_, hin, by omega⟩
      · rw [bdr_adj] at hadj; unfold bdrE at hadj
        exact ⟨a, ha, by omega⟩
    refine ⟨_, _, rfl, (D.filter (· < 2 * n)).image fun a => if a < n then a else a - n,
      ?_, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      have hsub : D.filter (· < 2 * n) ⊆ D.erase z := by
        intro a ha
        rw [Finset.mem_filter] at ha
        exact Finset.mem_erase.2 ⟨by omega, ha.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz] at this
      omega
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter] at ha
      split <;> omega
    · intro v hv
      rcases hdom (n + v) (by omega) with hin | ⟨a, ha, hadj⟩
      · left
        exact Finset.mem_image.2 ⟨n + v, Finset.mem_filter.2 ⟨hin, by omega⟩,
          by rw [if_neg (by omega)]; omega⟩
      · rw [bdr_adj] at hadj; unfold bdrE at hadj
        have han : a < n := by omega
        have haD : a ∈ (D.filter (· < 2 * n)).image fun a => if a < n then a else a - n :=
          Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, by omega⟩, by rw [if_pos han]⟩
        have hv' : n + v - n = v := by omega
        rcases hadj with ⟨⟨-, -, -, h⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rw [hv'] at h
          obtain rfl | h := h
          · exact Or.inl haD
          · exact Or.inr ⟨a, haD, h⟩
        all_goals omega

end Pnp.Karp.BipDS
