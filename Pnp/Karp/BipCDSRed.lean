import Pnp.Karp.BipCDS
import Pnp.Karp.BipDSRed

/-!
# Bipartite CONNECTED DOMINATING SET: correctness of the reduction from DOMINATING SET

`ds_iff_bcds`: `DSLang x ↔ BCDSLang (BDI x)`.
* (→) the colouring comes from `ds_iff_bds`; for a dominating set `D ⊆ [0, n)` of `x`,
  `D ∪ {x}` (`x = 2n`, adjacent to every `u < n`) is a connected dominating set of `BDI x`
  (walks `[u]`, `[u, x]`, `[x, v]`, `[u, x, v]`);
* (←) a connected dominating set is a dominating set; `ds_iff_bds`.
-/

namespace Pnp.Karp.BipCDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.ConnDS Pnp.Karp.BipDS

/-- **DOMINATING SET ≤ bipartite CONNECTED DOMINATING SET**: correctness of `BDI x`. -/
theorem ds_iff_bcds (x : List SatSym) : DSLang x ↔ BCDSLang (BDI x) := by
  constructor
  · intro h
    refine ⟨((ds_iff_bds x).1 h).1, ?_⟩
    obtain ⟨kr, rows, hx, D, hcard, hlt, hdom⟩ := h
    unfold CDSLang
    rw [bdr_clauses hx]
    set n := rows.length with hn
    have hxa : ∀ u, u < n → dAdj (bdrR rows) (2 * n) u := fun u hu =>
      (bdr_adj _ _ _).2 (Or.inl (Or.inr ⟨rfl, Or.inl hu⟩))
    have hax : ∀ u, u < n → dAdj (bdrR rows) u (2 * n) := fun u hu =>
      (bdr_adj _ _ _).2 (Or.inr (Or.inr ⟨rfl, Or.inl hu⟩))
    refine ⟨_, _, rfl, insert (2 * n) D, ?_, ?_, ?_, ?_⟩
    · rw [List.length_replicate]; exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [bdr_len]; intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · omega
      · have := hlt u hu; omega
    · rw [bdr_len]; intro v hv
      by_cases h1 : v < n
      · exact Or.inr ⟨_, Finset.mem_insert_self _ _, hxa v h1⟩
      by_cases h2 : v < 2 * n
      · rcases hdom (v - n) (by omega) with hin | ⟨u, hu, hadj⟩
        · exact Or.inr ⟨_, Finset.mem_insert_of_mem hin, (bdr_adj _ _ _).2
            (Or.inl (Or.inl ⟨by omega, by omega, h2, Or.inl rfl⟩))⟩
        · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, (bdr_adj _ _ _).2
            (Or.inl (Or.inl ⟨hlt u hu, by omega, h2, Or.inr hadj⟩))⟩
      by_cases h3 : v = 2 * n
      · exact Or.inl (h3 ▸ Finset.mem_insert_self _ _)
      · exact Or.inr ⟨_, Finset.mem_insert_self _ _, (bdr_adj _ _ _).2
          (Or.inl (Or.inr ⟨rfl, Or.inr (by omega)⟩))⟩
    · intro u hu v hv
      by_cases huv : u = v
      · subst huv
        exact ⟨[u], rfl, rfl, by simpa using hu, List.isChain_singleton _⟩
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · rcases Finset.mem_insert.1 hv with rfl | hv'
        · exact absurd rfl huv
        · exact ⟨[2 * n, v], rfl, rfl, by simp [hv'],
            List.isChain_pair.2 (hxa v (hlt v hv'))⟩
      · rcases Finset.mem_insert.1 hv with rfl | hv'
        · exact ⟨[u, 2 * n], rfl, rfl, by simp [hu'],
            List.isChain_pair.2 (hax u (hlt u hu'))⟩
        · refine ⟨[u, 2 * n, v], rfl, rfl, by simp [hu', hv'], ?_⟩
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hax u (hlt u hu'), hxa v (hlt v hv')⟩
  · rintro ⟨hc, kr, rows, he, D, hcard, hlt, hdom, -⟩
    exact (ds_iff_bds x).2 ⟨hc, kr, rows, he, D, hcard, hlt, hdom⟩

end Pnp.Karp.BipCDS
