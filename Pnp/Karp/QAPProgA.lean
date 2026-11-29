import Pnp.Karp.QAP

/-!
# QUADRATIC ASSIGNMENT program, part 1: the printed word

The reduction program prints the word `qp_T w`, which differs from `QAPI w`
(`Pnp/Karp/QAP.lean`) only in the cost rows: row `i` is `qcRow n i = neg^((i+1) % n) pos`
(the trailing empty chunks of `cRow n i` dropped).  Both have the same unary entries, so
`QAPLang (qp_T w) ↔ QAPLang (QAPI w)` (`qp_T_iff`).
-/

namespace Pnp.Karp.QAP

open Pnp.CookLevin SatSym Pnp.Karp.Tsp

/-- Row `i` of the printed cost matrix on `n` facilities. -/
def qcRow (n i : ℕ) : List SatSym := List.replicate ((i + 1) % n) neg ++ [pos]

/-- The printed instance. -/
def qp_T (w : List SatSym) : List SatSym :=
  ([] :: List.replicate (max (clauses w).length 3) zero ::
    (List.range (max (clauses w).length 3)).map (qcRow (max (clauses w).length 3)) ++
    (List.range (clauses w).length).map (tRow w)).flatMap (· ++ [sep])

theorem qp_wchunk_rep : ∀ (k j : ℕ),
    wchunk (List.replicate k neg ++ [pos]) j = if j = k then [pos] else []
  | 0, 0 => by simp [wchunk]
  | 0, j + 1 => by simp [wchunk]
  | k + 1, 0 => by simp [wchunk, List.replicate_succ]
  | k + 1, j + 1 => by
    simp only [List.replicate_succ, List.cons_append, wchunk, if_true]
    rw [qp_wchunk_rep k j]; simp

theorem qp_wchunk_app (c r : List SatSym) (hc : neg ∉ c) :
    ∀ j, wchunk (c ++ neg :: r) j = if j = 0 then c else wchunk r (j - 1) := by
  induction c with
  | nil => intro j; cases j <;> simp [wchunk]
  | cons s c ih =>
    intro j
    have hs : s ≠ neg := fun e => hc (e ▸ List.mem_cons_self ..)
    have hc' : neg ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
    cases j with
    | zero => simp [wchunk, hs, ih hc' 0]
    | succ j => simp [wchunk, hs, ih hc' (j + 1)]

theorem qp_wchunk_fm : ∀ (L : List (List SatSym)), (∀ c ∈ L, neg ∉ c) →
    ∀ j, wchunk (L.flatMap (· ++ [neg])) j = L.getD j []
  | [], _, j => by cases j <;> simp [wchunk]
  | c :: L, h, j => by
    have ih := qp_wchunk_fm L (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      qp_wchunk_app c _ (h c List.mem_cons_self)]
    cases j <;> simp [ih]

theorem qp_wchunk_cRow (n i j : ℕ) :
    wchunk (cRow n i) j = if j < n ∧ j = (i + 1) % n then [pos] else [] := by
  have e : cRow n i = ((List.range n).map fun j =>
      if j = (i + 1) % n then [pos] else []).flatMap (· ++ [neg]) := by
    rw [cRow, List.flatMap_map]
  rw [e, qp_wchunk_fm _ (by
    intro c hc; simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc; split_ifs <;> simp)]
  by_cases hj : j < n
  · simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, hj]

theorem qp_uent (n : ℕ) (hn : 0 < n) (i j : ℕ) (hi : i < n) :
    uent ((List.range n).map (qcRow n)) i j = uent ((List.range n).map (cRow n)) i j := by
  simp only [uent, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, qcRow, qp_wchunk_rep, qp_wchunk_cRow]
  have : (i + 1) % n < n := Nat.mod_lt _ hn
  by_cases h : j = (i + 1) % n
  · simp [h, this]
  · simp [h]

theorem qp_qcost (n : ℕ) (C C' D : List (List SatSym)) (f : ℕ → ℕ)
    (h : ∀ i < n, ∀ j, uent C i j = uent C' i j) : qcost n C D f = qcost n C' D f := by
  unfold qcost
  congr 1
  refine List.map_congr_left fun i hi => ?_
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [h i (List.mem_range.mp hi) j]

theorem qp_sep_tRow (w : List SatSym) (u : ℕ) : sep ∉ tRow w u := by
  simp only [tRow, List.mem_flatMap, List.mem_append, not_exists, not_and]
  intro v _; unfold tEnt; split_ifs <;> simp

theorem qp_sep_rows (w : List SatSym) (n : ℕ) (R : ℕ → List SatSym) (hR : ∀ i, sep ∉ R i) :
    ∀ c ∈ ([] :: List.replicate n zero :: (List.range n).map R ++
      (List.range (clauses w).length).map (tRow w)), sep ∉ c := by
  intro c hc
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with (rfl | rfl | ⟨i, _, rfl⟩) | ⟨u, _, rfl⟩
  · simp
  · simp
  · exact hR i
  · exact qp_sep_tRow w u

theorem qp_T_iff (w : List SatSym) : QAPLang (qp_T w) ↔ QAPLang (QAPI w) := by
  set n := max (clauses w).length 3
  have hn : 0 < n := by omega
  unfold QAPLang qp_T QAPI
  rw [Pnp.Karp.Clique.clauses_flatMap _ (qp_sep_rows w n _ (fun i => by simp [qcRow])),
    Pnp.Karp.Clique.clauses_flatMap _ (qp_sep_rows w n _ (fun i => by
      simp only [cRow, List.mem_flatMap, List.mem_append, not_exists, not_and]
      intro j _; split_ifs <;> simp))]
  simp only [List.length_replicate, List.cons_append]
  have hl : ∀ R : ℕ → List SatSym, ((List.range n).map R).length = n := by simp
  simp only [List.take_left' (hl _), List.drop_left' (hl _)]
  constructor
  · rintro ⟨f, h1, h2, h3⟩
    exact ⟨f, h1, h2, by rwa [← qp_qcost n _ _ _ f (fun i hi j => qp_uent n hn i j hi)]⟩
  · rintro ⟨f, h1, h2, h3⟩
    exact ⟨f, h1, h2, by rwa [qp_qcost n _ _ _ f (fun i hi j => qp_uent n hn i j hi)]⟩

end Pnp.Karp.QAP
