import Pnp.Karp.KCenter
import Pnp.Karp.DomSetRed

/-!
# MINIMUM K-CENTER (unit lengths): correctness of the reduction from SAT

`sat_iff_kc`: `KCI w` (= `DSI w` with `B = 1`) is a yes-instance iff `DSI w` is.  A walk with at
most one edge from `u` to `v` is `u = v` or an edge (`kcr_walk_one`), so "every vertex is within
distance `1` of a center" is "the centers dominate the graph".
-/

namespace Pnp.Karp.KCenter

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.DomSet

theorem kcr_walk_zero {rows : List (List SatSym)} {u : ℕ} (hu : u < rows.length) (d : ℕ) :
    WalkLe rows d u u :=
  ⟨[u], rfl, rfl, by simp, by simpa using hu, List.isChain_singleton _⟩

theorem kcr_walk_adj {rows : List (List SatSym)} {u v : ℕ} (hu : u < rows.length)
    (hv : v < rows.length) (h : dAdj rows u v) {d : ℕ} (hd : 1 ≤ d) : WalkLe rows d u v :=
  ⟨[u, v], rfl, rfl, by simp; omega, by simp [hu, hv], List.isChain_pair.2 h⟩

/-- A walk with at most one edge is trivial or an edge. -/
theorem kcr_walk_one {rows : List (List SatSym)} {d u v : ℕ} (hd : d ≤ 1)
    (h : WalkLe rows d u v) : u = v ∨ dAdj rows u v := by
  obtain ⟨p, hh, hl, hlen, -, hc⟩ := h
  match p, hh, hl, hlen, hc with
  | [x], hh, hl, _, _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    exact Or.inl (hh.symm.trans hl)
  | [x, y], hh, hl, _, hc =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hl
    subst hh hl
    exact Or.inr (List.isChain_pair.1 hc)
  | _ :: _ :: _ :: _, _, _, hlen, _ => simp at hlen; omega

theorem kcr_clauses (w : List SatSym) :
    clauses (KCI w) = List.replicate (NV w) zero :: [zero] :: dsRows w := by
  refine clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, dsRows, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | rfl | ⟨i, _, rfl⟩ | ⟨c, _, rfl⟩
  · simp [List.mem_replicate]
  · simp
  · exact dsr_sep_triRow _ _
  · exact dsr_sep_trp _

/-- **SAT ≤ MINIMUM K-CENTER**: correctness of the instance `KCI w`. -/
theorem sat_iff_kc (w : List SatSym) : SATLang w ↔ KCLang (KCI w) := by
  rw [sat_iff_ds]
  unfold DSLang KCLang
  rw [dsr_clauses, kcr_clauses]
  constructor
  · rintro ⟨kr, rows, he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨_, _, _, rfl, D, hcard, hlt, fun v hv => ?_⟩
    rcases hdom v hv with hin | ⟨u, hu, hadj⟩
    · exact ⟨v, hin, kcr_walk_zero hv _⟩
    · exact ⟨u, hu, kcr_walk_adj (hlt u hu) hv hadj le_rfl⟩
  · rintro ⟨kr, br, rows, he, P, hcard, hlt, hcov⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨_, _, rfl, P, hcard, hlt, fun v hv => ?_⟩
    obtain ⟨u, hu, hw⟩ := hcov v hv
    rcases kcr_walk_one (by simp) hw with rfl | hadj
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, hadj⟩

end Pnp.Karp.KCenter
