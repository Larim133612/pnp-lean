import Pnp.Karp.MonoSat
import Pnp.Karp.Clique
import Pnp.Karp.ThreeSAT

/-!
# MONOTONE SATISFIABILITY: correctness of the reduction from SAT

`sat_iff_mono : SATLang w ↔ MonoLang (MSI w)`.
-/

namespace Pnp.Karp.MonoSat

open Pnp.CookLevin SatSym

theorem mor_mrow : ∀ (c : List SatSym) (a b : ℕ → Bool),
    (∀ j < c.length, b (2 * j) = a j ∧ b (2 * j + 1) = !a j) →
      (ClauseSat b (mrow c) ↔ ClauseSat a c)
  | [], a, b, _ => by
    simp only [mrow, List.flatMap_nil]
    exact iff_of_false (ThreeSAT.clauseSat_nil _) (ThreeSAT.clauseSat_nil _)
  | s :: c, a, b, h => by
    have ih := mor_mrow c (fun i => a (i + 1)) (fun i => b (i + 1 + 1)) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      refine ⟨?_, ?_⟩
      · have e : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
        simp only [e]; exact this.1
      · have e : 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 := by omega
        simp only [e]; exact this.2)
    have h0 := h 0 (by simp)
    simp only [Nat.mul_zero, Nat.zero_add] at h0
    have hm : mrow (s :: c) = sym2 s ++ mrow c := by simp [mrow]
    rw [hm, ThreeSAT.clauseSat_cons a]
    cases s <;>
      simp only [sym2, List.cons_append, List.nil_append, ThreeSAT.clauseSat_cons, ih,
        litTrue, false_or, Nat.zero_add]
    all_goals (try simp only [h0.1, h0.2])
    all_goals (cases a 0 <;> simp)

theorem mor_neg_not_mem_mrow (c : List SatSym) : neg ∉ mrow c := by
  simp only [mrow, List.mem_flatMap, not_exists, not_and]
  intro s _; cases s <;> simp [sym2]

theorem mor_sep_not_mem_mrow (c : List SatSym) : sep ∉ mrow c := by
  simp only [mrow, List.mem_flatMap, not_exists, not_and]
  intro s _; cases s <;> simp [sym2]

theorem mor_clauses (w : List SatSym) :
    clauses (MSI w) = (clauses w).map mrow ++ (List.range w.length).flatMap pairRows := by
  refine ThreeSAT.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, pairRows, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ⟨d, _, rfl⟩ | ⟨j, _, rfl | rfl⟩
  · exact mor_sep_not_mem_mrow d
  · simp
  · simp

theorem mor_length_le (w c : List SatSym) (hc : c ∈ clauses w) : c.length ≤ w.length := by
  refine le_trans ?_ (Clique.length_trunc_le w)
  unfold Clique.trunc
  have : c ++ [sep] <:+: (clauses w).flatMap (· ++ [sep]) := by
    rw [List.flatMap_def]
    exact List.infix_of_mem_flatten (List.mem_map_of_mem hc)
  have := this.length_le
  simp only [List.length_append, List.length_singleton] at this; omega

theorem mor_pair (b : ℕ → Bool) (j : ℕ) :
    (∀ r ∈ pairRows j, ClauseSat b r) ↔ b (2 * j + 1) = !b (2 * j) := by
  simp only [pairRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  rw [ThreeSAT.clauseSat_zs, ThreeSAT.clauseSat_zs]
  simp only [ThreeSAT.clauseSat_cons, litTrue, Nat.zero_add]
  simp only [ThreeSAT.clauseSat_nil, or_false]
  have e : 1 + 2 * j = 2 * j + 1 := by omega
  rw [e]
  cases b (2 * j) <;> cases b (2 * j + 1) <;> simp

theorem sat_iff_mono (w : List SatSym) : SATLang w ↔ MonoLang (MSI w) := by
  unfold MonoLang
  rw [clauses_sat_iff, clauses_sat_iff, mor_clauses]
  have hmono : ∀ c ∈ (clauses w).map mrow ++ (List.range w.length).flatMap pairRows, Mono c := by
    intro c hc
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, pairRows, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨d, _, rfl⟩ | ⟨j, _, rfl | rfl⟩
    · exact Or.inl (mor_neg_not_mem_mrow d)
    · left; simp
    · right; simp
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨hmono, fun k => if k % 2 = 0 then a (k / 2) else !a (k / 2), fun c hc => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hc
    rcases hc with ⟨d, hd, rfl⟩ | ⟨j, _, hj⟩
    · refine (mor_mrow d a _ fun i _ => ⟨?_, ?_⟩).2 (ha d hd)
      · simp
      · have e1 : (2 * i + 1) % 2 = 1 := by omega
        have e2 : (2 * i + 1) / 2 = i := by omega
        simp [e1, e2]
    · refine (mor_pair _ j).2 ?_ c hj
      have e1 : (2 * j + 1) % 2 = 1 := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      simp [e1, e2]
  · rintro ⟨-, b, hb⟩
    refine ⟨fun j => b (2 * j), fun c hc => ?_⟩
    refine (mor_mrow c _ b fun j hj => ⟨rfl, ?_⟩).1
      (hb _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
    have hjw : j < w.length := lt_of_lt_of_le hj (mor_length_le w c hc)
    exact (mor_pair b j).1 fun r hr => hb r (List.mem_append_right _
      (List.mem_flatMap.2 ⟨j, List.mem_range.2 hjw, hr⟩))

end Pnp.Karp.MonoSat
