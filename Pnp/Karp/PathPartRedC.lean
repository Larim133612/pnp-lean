import Pnp.Karp.PathPartRedA

/-!
# PARTITION INTO PATHS OF LENGTH 2: the forward direction (an exact cover gives a partition)

Helpers for `PathPartRed`.  The class map is `ptr_cl` of PARTITION INTO TRIANGLES
(`Pnp/Karp/PartTriRedE.lean`), whose classes are exactly the ones needed here (`g = N + 9 i`):

* selected triple `i`: `{e_cc, g + 3cc, g + 3cc + 1}` (centre the port `g + 3cc`) for `cc < 3`
  and the core path `{g + 2, g + 5, g + 8}` (centre `g + 5`);
* unselected triple `i`: `{g + 3cc, g + 3cc + 1, g + 3cc + 2}` (centre the port) for `cc < 3`.

`ppr_path` lists the class of each vertex with its centre first; `ppr_fwd` concludes.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PathPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.PartTri

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3)
  (y : List Bool) (hy : ∀ p < N, covC rs y p = 1)
include hrs hy

theorem ppr_path (v : ℕ) (hv : v < N + 9 * rs.length) :
    ∃ a b d, a < N + 9 * rs.length ∧ b < N + 9 * rs.length ∧ d < N + 9 * rs.length ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ Adj (ppRows N rs) a b ∧ Adj (ppRows N rs) a d ∧
      ∀ j < N + 9 * rs.length, ptr_cl N rs y j = ptr_cl N rs y v ↔ j = a ∨ j = b ∨ j = d := by
  have hl : ∀ r ∈ rs, r.length = N := fun r hr => (hrs r hr).1
  by_cases hvN : v < N
  · obtain ⟨i, hi, cc, hc, hyi, hS, hcl⟩ := ptr_cl_el' N rs hrs y hy v hvN
    refine ⟨N + 9 * i + 3 * cc, v, N + 9 * i + 3 * cc + 1, by omega, by omega, by omega,
      by omega, by omega, by omega, ppr_pe_el N rs hl i cc v hi hc hvN hS,
      (ppr_pe_pl N rs hl i cc hi hc).1, ?_⟩
    rw [hcl]
    exact fun j hj => (ptr_TA N rs hrs y hy i cc v hi hc hyi hvN hS j hj).trans or_left_comm
  obtain ⟨i, hi, k, hk, rfl⟩ := ptr_dec N rs.length v hv hvN
  rw [ptr_cl_gad N rs y i k hk]
  by_cases hyi : y.getD i false = true
  · by_cases hk3 : k % 3 = 2
    · rw [if_pos ⟨hyi, hk3⟩]
      obtain ⟨p1, p2⟩ := ppr_pe_core N rs hl i hi
      exact ⟨_, _, _, by omega, by omega, by omega, by omega, by omega, by omega, p1, p2,
        fun j hj => (ptr_TB N rs hrs y hy i hi hyi j hj).trans or_left_comm⟩
    · rw [if_neg (fun h => hk3 h.2)]
      have hc : k / 3 < 3 := by omega
      have hr := hrs _ (Steiner.str_mem rs i hi)
      obtain ⟨e, hS⟩ := ptr_S_exists (rs.getD i []) (k / 3) (by rw [hr.2]; exact hc)
      have he : e < N := hr.1 ▸ ptr_S_lt hS
      exact ⟨_, e, _, by omega, by omega, by omega, by omega, by omega, by omega,
        ppr_pe_el N rs hl i _ e hi hc he hS, (ppr_pe_pl N rs hl i _ hi hc).1,
        fun j hj => (ptr_TA N rs hrs y hy i _ e hi hc hyi he hS j hj).trans or_left_comm⟩
  · rw [if_neg (fun h => hyi h.1)]
    have hc : k / 3 < 3 := by omega
    obtain ⟨p1, p2⟩ := ppr_pe_pl N rs hl i _ hi hc
    exact ⟨_, _, _, by omega, by omega, by omega, by omega, by omega, by omega, p1, p2,
      ptr_TD N rs hrs y hy i _ hi hc hyi⟩

theorem ppr_fwd : PPLang (PPW N rs) := by
  unfold PPLang
  rw [ppr_clauses, ppr_len]
  refine ⟨ptr_cl N rs y, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd, -, -, hs⟩ := ppr_path N rs hrs y hy v hv
    exact ptr_card3 _ (fun j => ptr_cl N rs y j = ptr_cl N rs y v) a b d ha hb hd hab had hbd hs
  · obtain ⟨a, b, d, ha, -, -, -, -, -, pab, pad, hs⟩ := ppr_path N rs hrs y hy v hv
    refine ⟨a, ha, (hs a ha).2 (Or.inl rfl), fun k hk hck hka => ?_⟩
    rcases (hs k hk).1 hck with h | h | h
    · exact absurd h hka
    · rw [h]; exact pab
    · rw [h]; exact pad

end

end Pnp.Karp.PathPart
