import Pnp.Karp.NonTaut

/-!
# SAT ≤ DNF NON-TAUTOLOGY: correctness of `flipW` (De Morgan)

`ntv_clauses_flipW`: the rows of `flipW w` are the rows of `w` with `pos`/`neg` exchanged;
`ntv_not_termTrue`: a flipped clause is a false term iff the clause is satisfied;
`sat_iff_nt`: `SATLang w ↔ NTLang (flipW w)`.
-/

namespace Pnp.Karp.NonTaut

open Pnp.CookLevin SatSym

theorem ntv_flipS_flipS (s : SatSym) : flipS (flipS s) = s := by cases s <;> rfl

theorem ntv_flipW_flipW (w : List SatSym) : flipW (flipW w) = w := by
  simp [flipW, Function.comp_def, ntv_flipS_flipS]

theorem ntv_clausesAux_map : ∀ (w cur : List SatSym),
    clausesAux (w.map flipS) (cur.map flipS) = (clausesAux w cur).map (List.map flipS)
  | [], _ => by simp [clausesAux]
  | sep :: w, cur => by
    have := ntv_clausesAux_map w []
    simp only [List.map_nil] at this
    simp only [List.map_cons, flipS, clausesAux, List.map_reverse, this]
  | pos :: w, cur => by
    simp only [List.map_cons, flipS, clausesAux]
    exact ntv_clausesAux_map w (pos :: cur)
  | neg :: w, cur => by
    simp only [List.map_cons, flipS, clausesAux]
    exact ntv_clausesAux_map w (neg :: cur)
  | zero :: w, cur => by
    simp only [List.map_cons, flipS, clausesAux]
    exact ntv_clausesAux_map w (zero :: cur)

theorem ntv_clauses_flipW (w : List SatSym) :
    clauses (flipW w) = (clauses w).map (List.map flipS) := by
  simpa [clauses, flipW] using ntv_clausesAux_map w []

theorem ntv_not_litOk (a : ℕ → Bool) (j : ℕ) (s : SatSym) :
    ¬ litOk a j (flipS s) ↔ litTrue a j s := by
  cases s <;> simp [litOk, litTrue, flipS]

theorem ntv_not_termTrue (a : ℕ → Bool) (c : List SatSym) :
    ¬ TermTrue a (c.map flipS) ↔ ClauseSat a c := by
  unfold TermTrue ClauseSat
  simp only [List.length_map, not_forall, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    ← List.getD_eq_getElem _ zero hj]
  exact ntv_not_litOk a j _

/-- **De Morgan**: `w` is satisfiable iff the DNF `flipW w` is not a tautology. -/
theorem sat_iff_nt (w : List SatSym) : SATLang w ↔ NTLang (flipW w) := by
  rw [clauses_sat_iff]
  unfold NTLang
  rw [ntv_clauses_flipW]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ntv_not_termTrue]

end Pnp.Karp.NonTaut
