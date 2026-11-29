import Pnp.Karp.DomaticRedA

/-!
# DOMATIC NUMBER reduction: the two directions

* (⇐, `dmr_bwd`) three dominating classes `d` give the colouring `d` (cut to `Fin 3`): the
  closed neighbourhood of the pair vertex of a `pos` entry `(i, j)` is `{p, i, j}`, so `i`, `j`
  lie in different classes.
* (⇒, `dmr_fwd`) a colouring `c`, extended by the colours `0, 1, 2` on the triangle, gives the
  classes: the colour on the vertices `< M`, the third colour on the pair vertex of an edge and
  `0` on the other pair vertices.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.Domatic

open Pnp.CookLevin SatSym

theorem dmr_lang_iff (x : List SatSym) :
    DomLang (dmT x) ↔ ∃ d : ℕ → ℕ,
      (∀ v < (dmM (clauses x) + 3) + (dmM (clauses x) + 3) * (dmM (clauses x) + 3), d v < 3) ∧
      ∀ v < (dmM (clauses x) + 3) + (dmM (clauses x) + 3) * (dmM (clauses x) + 3), ∀ k < 3,
        ∃ u < (dmM (clauses x) + 3) + (dmM (clauses x) + 3) * (dmM (clauses x) + 3),
          d u = k ∧ (u = v ∨ Adj (dmRows (clauses x)) u v) := by
  unfold DomLang
  rw [dmr_clauses]
  dsimp only
  rw [dmr_rows_len]
  rfl

section
variable (R : List (List SatSym))

/-- (⇐) Three dominating classes separate the ends of every `pos` entry. -/
theorem dmr_sep (d : ℕ → ℕ)
    (hd : ∀ v < (dmM R + 3) + (dmM R + 3) * (dmM R + 3), ∀ k < 3,
        ∃ u < (dmM R + 3) + (dmM R + 3) * (dmM R + 3), d u = k ∧ (u = v ∨ Adj (dmRows R) u v))
    (i j : ℕ) (h : ent R i j = pos) : d i ≠ d j := by
  obtain ⟨hi, hj⟩ := dmr_ent_lt R i j h
  have hE : dmE R i j := Or.inl ⟨hi, hj, h⟩
  have hp := dmr_pv_lt R i j (by omega) (by omega)
  have key : ∀ k < 3, d (dmM R + 3 + i * (dmM R + 3) + j) = k ∨ d i = k ∨ d j = k := by
    intro k hk
    obtain ⟨u, -, hu, hu'⟩ := hd _ hp k hk
    rcases hu' with rfl | hu'
    · exact Or.inl hu
    · have := (dmr_adj_pair R i j u (by omega) (by omega)).1 (dmr_adj_symm _ hu')
      rcases this with ⟨-, ⟨-, rfl | rfl⟩ | ⟨hn, -⟩⟩
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr hu)
      · exact absurd hE hn
  intro hij
  have h0 := key 0 (by omega); have h1 := key 1 (by omega); have h2 := key 2 (by omega)
  omega

/-- The colour on the vertices `< M`: `c` below `m`, then `0, 1, 2` on the triangle. -/
def dmr_c' (c : ℕ → Fin 3) (v : ℕ) : ℕ := if v < dmM R then (c v).val else v - dmM R

/-- The class map of the forward direction. -/
def dmr_d (c : ℕ → Fin 3) (v : ℕ) : ℕ :=
  if v < dmM R + 3 then dmr_c' R c v
  else if dmE R ((v - (dmM R + 3)) / (dmM R + 3)) ((v - (dmM R + 3)) % (dmM R + 3)) then
    3 - dmr_c' R c ((v - (dmM R + 3)) / (dmM R + 3)) - dmr_c' R c ((v - (dmM R + 3)) % (dmM R + 3))
  else 0

theorem dmr_c'_lt (c : ℕ → Fin 3) (v : ℕ) (hv : v < dmM R + 3) : dmr_c' R c v < 3 := by
  unfold dmr_c'; split
  · exact (c v).isLt
  · omega

theorem dmr_c'_tri (c : ℕ → Fin 3) (k : ℕ) : dmr_c' R c (dmM R + k) = k := by
  unfold dmr_c'; rw [if_neg (by omega)]; omega

theorem dmr_d_lo (c : ℕ → Fin 3) (v : ℕ) (hv : v < dmM R + 3) : dmr_d R c v = dmr_c' R c v := by
  unfold dmr_d; rw [if_pos hv]

theorem dmr_d_hi (c : ℕ → Fin 3) (i j : ℕ) (hj : j < dmM R + 3) :
    dmr_d R c (dmM R + 3 + i * (dmM R + 3) + j) =
      if dmE R i j then 3 - dmr_c' R c i - dmr_c' R c j else 0 := by
  unfold dmr_d
  rw [if_neg (by omega)]
  have hM : 0 < dmM R + 3 := by omega
  have e : dmM R + 3 + i * (dmM R + 3) + j - (dmM R + 3) = j + i * (dmM R + 3) := by
    rw [Nat.add_assoc (dmM R + 3), Nat.add_sub_cancel_left, Nat.add_comm]
  rw [e, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The ends of an edge get different colours. -/
theorem dmr_c'_ne (c : ℕ → Fin 3) (hc : ∀ i j, ent R i j = pos → c i ≠ c j) (i j : ℕ)
    (h : dmE R i j) : dmr_c' R c i ≠ dmr_c' R c j := by
  rcases h with ⟨hi, hj, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold dmr_c'; rw [if_pos hi, if_pos hj]
    exact fun e => hc i j h (Fin.ext e)
  all_goals (unfold dmr_c'; rw [if_neg (by omega), if_neg (by omega)]; omega)

theorem dmr_tri_adj (k v : ℕ) (hk : k < 3) (hv : v < dmM R + 3) :
    dmM R + k = v ∨ Adj (dmRows R) (dmM R + k) v := by
  by_cases h : dmM R + k = v
  · exact Or.inl h
  · exact Or.inr (dmr_adj_clique R _ _ (by omega) hv h)

/-- (⇒) A colouring gives three dominating classes. -/
theorem dmr_fwd (c : ℕ → Fin 3) (hc : ∀ i j, ent R i j = pos → c i ≠ c j) :
    (∀ v < (dmM R + 3) + (dmM R + 3) * (dmM R + 3), dmr_d R c v < 3) ∧
    ∀ v < (dmM R + 3) + (dmM R + 3) * (dmM R + 3), ∀ k < 3,
      ∃ u < (dmM R + 3) + (dmM R + 3) * (dmM R + 3), dmr_d R c u = k ∧
        (u = v ∨ Adj (dmRows R) u v) := by
  have htri : ∀ k < 3, dmr_d R c (dmM R + k) = k := fun k hk => by
    rw [dmr_d_lo R c _ (by omega), dmr_c'_tri]
  refine ⟨fun v hv => ?_, fun v hv k hk => ?_⟩
  · rcases dmr_dec R v hv with hv' | ⟨i, hi, j, hj, rfl⟩
    · rw [dmr_d_lo R c v hv']; exact dmr_c'_lt R c v hv'
    · rw [dmr_d_hi R c i j hj]
      split
      · have := dmr_c'_ne R c hc i j ‹_›; omega
      · omega
  · rcases dmr_dec R v hv with hv' | ⟨i, hi, j, hj, rfl⟩
    · exact ⟨dmM R + k, by omega, htri k hk, dmr_tri_adj R k v hk hv'⟩
    · by_cases hE : dmE R i j
      · have hne := dmr_c'_ne R c hc i j hE
        have hci := dmr_c'_lt R c i hi
        have hcj := dmr_c'_lt R c j hj
        have hpi : Adj (dmRows R) i (dmM R + 3 + i * (dmM R + 3) + j) :=
          dmr_adj_symm _ ((dmr_adj_pair R i j i hi hj).2 ⟨hi, Or.inl ⟨hE, Or.inl rfl⟩⟩)
        have hpj : Adj (dmRows R) j (dmM R + 3 + i * (dmM R + 3) + j) :=
          dmr_adj_symm _ ((dmr_adj_pair R i j j hi hj).2 ⟨hj, Or.inl ⟨hE, Or.inr rfl⟩⟩)
        by_cases h1 : dmr_c' R c i = k
        · exact ⟨i, by omega, by rw [dmr_d_lo R c i hi, h1], Or.inr hpi⟩
        by_cases h2 : dmr_c' R c j = k
        · exact ⟨j, by omega, by rw [dmr_d_lo R c j hj, h2], Or.inr hpj⟩
        exact ⟨_, hv, by rw [dmr_d_hi R c i j hj, if_pos hE]; omega, Or.inl rfl⟩
      · refine ⟨dmM R + k, by omega, htri k hk, Or.inr ?_⟩
        exact dmr_adj_symm _ ((dmr_adj_pair R i j _ hi hj).2 ⟨by omega, Or.inr ⟨hE, by omega⟩⟩)

end

/-- **3-COLORING ↔ DOMATIC NUMBER** on any source word. -/
theorem dmr_generic (x : List SatSym) : Color.ColLang x ↔ DomLang (dmT x) := by
  rw [dmr_lang_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨dmr_d _ c, dmr_fwd _ c hc⟩
  · rintro ⟨d, hd3, hd⟩
    refine ⟨fun i => if h : d i < 3 then ⟨d i, h⟩ else 0, fun i j h => ?_⟩
    have hne := dmr_sep _ d hd i j h
    obtain ⟨hi, hj⟩ := dmr_ent_lt _ i j h
    have hi3 := hd3 i (by omega)
    have hj3 := hd3 j (by omega)
    simp only [dif_pos hi3, dif_pos hj3, ne_eq, Fin.mk.injEq]
    exact hne

end Pnp.Karp.Domatic
