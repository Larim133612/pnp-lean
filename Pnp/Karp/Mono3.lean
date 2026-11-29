import Pnp.Karp.MonoSatRed
import Pnp.Karp.MonoSatProg

/-!
# MONOTONE 3SAT: the language and the reduction from 3SAT

Garey–Johnson LO2 (remark): 3SAT remains NP-complete when every clause contains only
un-negated literals or only negated literals (Gold 1974).

## The language (dense CNF format of `Pnp/CookLevin/SAT.lean`)

`Mono3Lang w` holds iff every finished clause of `w` is monotone (`MonoSat.Mono`), has at most
three literals (`ThreeSAT.Is3`), and `w` is satisfiable (`SATLang`; symbols after the last `sep`
are ignored).

## The reduction (from 3SAT)

The MONOTONE SATISFIABILITY instance `MonoSat.MSI` of `Pnp/Karp/MonoSat.lean`: a clause `c`
becomes the all-positive clause `mrow c` with exactly as many literals as `c`, and the pair rows
`x_{2j} ∨ x_{2j+1}`, `¬x_{2j} ∨ ¬x_{2j+1}` have two literals each, so `Is3 (MSI w) ↔ Is3 w`.

* `m3_sat3_iff : SAT3Lang w ↔ Mono3Lang (MSI w)`;
* `sat3_le_mono3`: the official reduction, by the program `MonoSat.mop_cmd` of
  `Pnp/Karp/MonoSatProg.lean`.
-/

namespace Pnp.Karp.Mono3

open Pnp.CookLevin SatSym Pnp.Karp.MonoSat Pnp.Karp.ThreeSAT

/-- **MONOTONE 3SAT** over `SatSym` (see the module docstring). -/
def Mono3Lang : Millennium.Language (List SatSym) := fun w =>
  (∀ c ∈ clauses w, MonoSat.Mono c) ∧ ThreeSAT.Is3 w ∧ SATLang w

theorem m3_mrow_len : ∀ c : List SatSym, sep ∉ c →
    ((mrow c).filter (· ≠ zero)).length = (c.filter (· ≠ zero)).length
  | [], _ => rfl
  | s :: c, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have ih := m3_mrow_len c hc
    have hm : mrow (s :: c) = sym2 s ++ mrow c := by simp [mrow]
    rw [hm, List.filter_append, List.length_append, ih]
    cases s <;> simp_all [sym2] <;> omega

theorem m3_mono_msi (w : List SatSym) : ∀ c ∈ clauses (MSI w), Mono c := by
  rw [mor_clauses]
  intro c hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, pairRows, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ⟨d, _, rfl⟩ | ⟨j, _, rfl | rfl⟩
  · exact Or.inl (mor_neg_not_mem_mrow d)
  · left; simp
  · right; simp

theorem m3_is3_msi (w : List SatSym) : Is3 (MSI w) ↔ Is3 w := by
  unfold Is3
  rw [mor_clauses]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · intro h c hc
    have := h (mrow c) (Or.inl ⟨c, hc, rfl⟩)
    rwa [m3_mrow_len c (Clique.sep_not_mem_clauses w c hc)] at this
  · rintro h c (⟨d, hd, rfl⟩ | ⟨j, _, hj⟩)
    · rw [m3_mrow_len d (Clique.sep_not_mem_clauses w d hd)]; exact h d hd
    · simp only [pairRows, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [List.filter_append]

/-- Correctness of the reduction: `SAT3Lang w ↔ Mono3Lang (MSI w)`. -/
theorem m3_sat3_iff (w : List SatSym) : SAT3Lang w ↔ Mono3Lang (MSI w) := by
  unfold SAT3Lang Mono3Lang
  rw [m3_is3_msi, sat_iff_mono]
  unfold MonoLang
  have := m3_mono_msi w
  tauto

/-- **3SAT ≤ₚ MONOTONE 3SAT**. -/
theorem sat3_le_mono3 :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SAT3Lang Mono3Lang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mop_cmd 1 5 (fun x => MSI (FunBridge.dec2 x)) mop_exec_cmd MSI
    (fun w => by
      show MSI w = MSI (FunBridge.dec2 (w.flatMap ic))
      rw [FunBridge.dec2_flatMap_ic])
  exact ⟨MSI, hc, fun w => m3_sat3_iff w⟩

end Pnp.Karp.Mono3
