import Pnp.Karp.BipHamRedA
import Pnp.Karp.DHamRed

/-!
# Bipartite HAMILTONIAN CYCLE: correctness of the reduction from the directed version

`dham_iff_bham`: `x ∈ DHamLang ↔ BHI x ∈ BHamLang`.  The adjacency of `BHI x` is the generic
4-vertex split `bhr_S` (`Pnp/Karp/BipHamRedA.lean`) of the arcs `u → v`, `u ≠ v`, of `x`.
-/

namespace Pnp.Karp.BipHam

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- The arcs of `x` used by the split: no loops, endpoints in range. -/
def bhr_A (x : List SatSym) (a b : ℕ) : Prop :=
  a < (clauses x).length ∧ b < (clauses x).length ∧ a ≠ b ∧ ent x a b = pos

theorem bhr_sep_row (x : List SatSym) (n r : ℕ) : sep ∉ bhRow x n r := by
  simp only [bhRow, List.mem_map, List.mem_range, not_exists, not_and]
  intro j _; split_ifs <;> simp

theorem bhr_clauses (x : List SatSym) (hn : 3 ≤ (clauses x).length) :
    clauses (BHI x) = (List.range (4 * (clauses x).length)).map (bhRow x (clauses x).length) := by
  rw [BHI, if_neg (by omega)]
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  exact bhr_sep_row x _ r

theorem bhr_ent (x : List SatSym) (hn : 3 ≤ (clauses x).length) (u v : ℕ) :
    ent (BHI x) u v = pos ↔ bhr_E (clauses x).length (bhr_A x) u v := by
  unfold ent bhr_E bhr_A
  rw [bhr_clauses x hn]
  rcases Nat.lt_or_ge u (4 * (clauses x).length) with hu | hu
  · have e : ((List.range (4 * (clauses x).length)).map (bhRow x (clauses x).length)).getD u []
        = bhRow x (clauses x).length u := by
      rw [List.getD_eq_getElem _ _ (by simpa using hu)]; simp
    rw [e]
    rcases Nat.lt_or_ge v (4 * (clauses x).length) with hv | hv
    · rw [bhRow, List.getD_eq_getElem _ _ (by simpa using hv)]
      simp only [List.getElem_map, List.getElem_range]
      by_cases h3 : u % 4 = 3
      · rw [if_pos h3]
        by_cases hc : v % 4 = 0 ∧ v / 4 ≠ u / 4 ∧ ent x (u / 4) (v / 4) = pos
        · rw [if_pos hc]
          exact ⟨fun _ => Or.inr ⟨h3, hc.1, by omega, by omega, fun h => hc.2.1 h.symm,
            hc.2.2⟩, fun _ => rfl⟩
        · rw [if_neg hc]
          refine ⟨fun h => absurd h (by decide), ?_⟩
          rintro (⟨-, h, -⟩ | ⟨-, h1, -, -, h2, h3'⟩)
          · exact absurd h3 h
          · exact absurd ⟨h1, fun h => h2 h.symm, h3'⟩ hc
      · rw [if_neg h3]
        by_cases hc : v = u + 1
        · rw [if_pos hc]; exact ⟨fun _ => Or.inl ⟨hu, h3, hc⟩, fun _ => rfl⟩
        · rw [if_neg hc]
          refine ⟨fun h => absurd h (by decide), ?_⟩
          rintro (⟨-, -, h⟩ | ⟨h, -⟩)
          · exact absurd h hc
          · exact absurd h h3
    · rw [List.getD_eq_default _ _ (by simpa [bhRow] using hv)]
      refine ⟨fun h => absurd h (by decide), ?_⟩
      rintro (⟨-, h, h'⟩ | ⟨-, -, -, h, -⟩) <;> omega
  · rw [List.getD_eq_default ((List.range (4 * (clauses x).length)).map _) _
      (by simpa using hu)]
    refine ⟨fun h => absurd h (by simp), ?_⟩
    rintro (⟨h, -⟩ | ⟨-, -, h, -⟩) <;> omega

theorem bhr_adj_iff (x : List SatSym) (hn : 3 ≤ (clauses x).length) (u v : ℕ) :
    adjU (BHI x) u v ↔ bhr_S (clauses x).length (bhr_A x) u v := by
  unfold adjU bhr_S
  rw [bhr_ent x hn, bhr_ent x hn]

theorem bhr_col {V : ℕ} {A : ℕ → ℕ → Prop} {u v : ℕ} (h : bhr_S V A u v) :
    decide (u % 4 % 2 = 1) ≠ decide (v % 4 % 2 = 1) := by
  simp only [ne_eq, decide_eq_decide]
  rcases h with (⟨-, h1, h2⟩ | ⟨h1, h2, -⟩) | (⟨-, h1, h2⟩ | ⟨h1, h2, -⟩) <;> omega

/-- **Correctness of the reduction** DIRECTED → bipartite HAMILTONIAN CYCLE. -/
theorem dham_iff_bham (x : List SatSym) : DHamLang x ↔ BHamLang (BHI x) := by
  by_cases hn : 3 ≤ (clauses x).length
  · have hlen : (clauses (BHI x)).length = 4 * (clauses x).length := by
      rw [bhr_clauses x hn]; simp
    have hcyc : ∀ τ, IsHamCycle (clauses (BHI x)).length (adjU (BHI x)) τ ↔
        IsHamCycle (4 * (clauses x).length) (bhr_S (clauses x).length (bhr_A x)) τ := by
      intro τ; rw [hlen]; exact dr_cycle_iff (fun u _ v _ => bhr_adj_iff x hn u v) τ
    unfold DHamLang BHamLang UHamLang
    constructor
    · rintro ⟨-, σ, hσ⟩
      have hσ' : IsHamCycle (clauses x).length (bhr_A x) σ := by
        refine ⟨hσ.1, fun i hi => ?_⟩
        have hL := hb_len hσ
        have hi' : (i + 1) % σ.length < σ.length := Nat.mod_lt _ (by omega)
        refine ⟨hb_getD_lt hσ hi, hb_getD_lt hσ hi', fun h => ?_, hσ.2 i hi⟩
        have := hb_getD_inj hσ hi hi' h
        rw [hb_mod_succ hi] at this
        split_ifs at this <;> omega
      refine ⟨⟨fun r => decide (r % 4 % 2 = 1), fun u _ v _ h =>
        bhr_col ((bhr_adj_iff x hn u v).1 h)⟩, by omega, _,
        (hcyc _).2 (bhr_fwd hσ'.1 (hr_chain_of_cycle hσ'))⟩
    · rintro ⟨-, -, τ, hτ⟩
      obtain ⟨σ, hσ⟩ := bhr_bwd (by omega) ((hcyc τ).1 hτ)
      exact ⟨hn, σ, hσ.1, fun i hi => (hσ.2 i hi).2.2.2⟩
  · constructor
    · rintro ⟨h, -⟩; exact absurd h hn
    · rintro ⟨-, h, -⟩
      rw [BHI, if_pos (by omega)] at h
      simp [clauses, clausesAux] at h
end Pnp.Karp.BipHam
