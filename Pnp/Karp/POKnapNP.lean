import Pnp.Karp.POKnapVerB

/-!
# PARTIALLY ORDERED KNAPSACK (unary) ∈ NP (official definition)

The checking relation is `pkv_vres w y = true` (`Pnp/Karp/POKnapVerA.lean`): `y` is the
indicator list of the selected items (bits beyond the items are free; the certificate built
for a solution `U` sets them, so that `pos` columns `≥ N` of predecessor rows never matter).

* `pkv_cl_iff`, `pkv_go_iff`: the meaning of the verifier;
* `pkv_lang_iff`: `POKLang w ↔ ∃ y, |y| ≤ |w| ∧ pkv_vres w y`;
* `pok_in_np`: `POKLang ∈ NP`.
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

theorem pkv_cl_iff : ∀ (r : List SatSym) (Y : Str),
    pkv_cl r Y = true ↔ ∀ j, r.getD j zero = pos → Y.getD j false = true
  | [], Y => by simp [pkv_cl]
  | s :: r, Y => by
    rw [pkv_cl, Bool.and_eq_true, pkv_cl_iff r Y.tail]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases j with _ | j
      · simp only [List.getD_cons_zero] at hj
        subst hj
        cases Y <;> simp_all [isPos]
      · have := h2 j (by simpa using hj)
        cases Y <;> simp_all
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · cases s <;> simp only [isPos, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
        have := h 0 (by simp)
        cases Y <;> simp_all
      · have := h (j + 1) (by simpa using hj)
        cases Y <;> simp_all

/-! ## Sums and closure over the groups -/

/-- The sum of the lengths of the rows `3u + t` over the items `u` with `g u`. -/
def pkv_S (L : List (List SatSym)) (g : ℕ → Bool) (t : ℕ) : ℕ :=
  ((Finset.range (L.length / 3)).filter (fun u => g u = true)).sum
    (fun u => (L.getD (3 * u + t) []).length)

/-- Closure: every `pos` column of the predecessor row of a selected item has a set bit. -/
def pkv_C (L : List (List SatSym)) (g Yf : ℕ → Bool) : Prop :=
  ∀ u < L.length / 3, g u = true → ∀ j, (L.getD (3 * u + 2) []).getD j zero = pos → Yf j = true

section Cons

variable (r0 r1 r2 : List SatSym) (L : List (List SatSym))

theorem pkv_getD3 (u t : ℕ) : (r0 :: r1 :: r2 :: L).getD (3 * (u + 1) + t) [] = L.getD (3 * u + t) [] := by
  rw [show 3 * (u + 1) + t = 3 * u + t + 1 + 1 + 1 by ring]
  simp

theorem pkv_len3 : (r0 :: r1 :: r2 :: L).length / 3 = L.length / 3 + 1 := by
  simp only [List.length_cons]; omega

theorem pkv_S_cons (g : ℕ → Bool) (t : ℕ) : pkv_S (r0 :: r1 :: r2 :: L) g t =
    (if g 0 = true then ((r0 :: r1 :: r2 :: L).getD t []).length else 0) +
      pkv_S L (fun u => g (u + 1)) t := by
  unfold pkv_S
  rw [Finset.sum_filter, Finset.sum_filter, pkv_len3, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [pkv_getD3]

theorem pkv_C_cons (g Yf : ℕ → Bool) : pkv_C (r0 :: r1 :: r2 :: L) g Yf ↔
    ((g 0 = true → ∀ j, r2.getD j zero = pos → Yf j = true) ∧ pkv_C L (fun u => g (u + 1)) Yf) := by
  unfold pkv_C
  rw [pkv_len3]
  constructor
  · intro h
    refine ⟨fun h0 j hj => h 0 (by omega) h0 j (by simpa using hj), fun u hu hg j hj => ?_⟩
    exact h (u + 1) (by omega) hg j (by rw [pkv_getD3]; exact hj)
  · rintro ⟨h0, h⟩ u hu hg j hj
    rcases u with _ | u
    · exact h0 hg j (by simpa using hj)
    · exact h u (by omega) hg j (by rw [pkv_getD3] at hj; exact hj)

end Cons

theorem pkv_getD_pad : ∀ (A : Str) (j : ℕ), (A ++ [false]).getD j false = A.getD j false
  | [], j => by cases j <;> simp
  | a :: A, 0 => by simp
  | a :: A, j + 1 => by
    simp only [List.cons_append, List.getD_cons_succ]; exact pkv_getD_pad A j

theorem pkv_getD_app (A R : Str) (j : ℕ) : (A ++ R).getD (A.length + j) false = R.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem pkv_go_iff : ∀ (L : List (List SatSym)) (R Dn : Str) (b k : ℕ) (y : Str),
    (∀ j, (Dn.reverse ++ R).getD j false = y.getD j false) →
    (pkv_go L R Dn b k = true ↔
      pkv_C L (fun u => y.getD (Dn.length + u) false) (fun j => y.getD j false) ∧
      pkv_S L (fun u => y.getD (Dn.length + u) false) 0 ≤ b ∧
      k ≤ pkv_S L (fun u => y.getD (Dn.length + u) false) 1)
  | [], R, Dn, b, k, y, _ => by simp [pkv_go, pkv_S, pkv_C]
  | [r0], R, Dn, b, k, y, _ => by simp [pkv_go, pkv_S, pkv_C]
  | [r0, r1], R, Dn, b, k, y, _ => by simp [pkv_go, pkv_S, pkv_C]
  | r0 :: r1 :: r2 :: L, R, Dn, b, k, y, hY => by
    have hH : y.getD (Dn.length + 0) false = R.headD false := by
      rw [← hY, ← List.length_reverse, pkv_getD_app]; cases R <;> simp
    have hY' : ∀ j, ((R.headD false :: Dn).reverse ++ R.tail).getD j false = y.getD j false := by
      intro j
      rcases R with _ | ⟨x, R⟩
      · have := hY j; simp only [List.headD_nil, List.reverse_cons, List.tail_nil,
          List.append_nil] at this ⊢
        rw [pkv_getD_pad]; exact this
      · have := hY j; simpa using this
    have hcl : pkv_cl r2 (Dn.reverse ++ R) = true ↔
        ∀ j, r2.getD j zero = pos → y.getD j false = true := by
      rw [pkv_cl_iff]; simp only [hY]
    have hgo : pkv_go (r0 :: r1 :: r2 :: L) R Dn b k = if R.headD false then
        pkv_cl r2 (Dn.reverse ++ R) && decide (r0.length ≤ b) &&
          pkv_go L R.tail (true :: Dn) (b - r0.length) (k - r1.length)
        else pkv_go L R.tail (false :: Dn) b k := by rw [pkv_go]
    rw [hgo, pkv_C_cons, pkv_S_cons, pkv_S_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    generalize R.headD false = c at hY' hH ⊢
    generalize R.tail = R' at hY' ⊢
    have e : ∀ u, Dn.length + 1 + u = Dn.length + (u + 1) := by omega
    rw [hH]
    cases c
    · have ih := pkv_go_iff L R' (false :: Dn) b k y hY'
      simp only [List.length_cons, e] at ih
      simp only [ih, Bool.false_eq_true, if_false, false_implies, true_and, Nat.zero_add]
    · have ih := pkv_go_iff L R' (true :: Dn) (b - r0.length) (k - r1.length) y hY'
      simp only [List.length_cons, e] at ih
      simp only [if_true, Bool.and_eq_true, decide_eq_true_eq, ih, hcl, true_implies]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        exact ⟨⟨h1, h3⟩, by omega, by omega⟩
      · rintro ⟨⟨h1, h3⟩, h4, h5⟩
        exact ⟨⟨h1, by omega⟩, h3, by omega, by omega⟩

/-! ## The language -/

theorem pkv_row_le (w : List SatSym) (L : List (List SatSym)) (hL : ∀ r ∈ L, r ∈ clauses w)
    (i : ℕ) : (L.getD i []).length ≤ w.length := by
  have hw := length_trunc_le w
  have hs := sum_length_le (clauses w)
  rw [List.getD_eq_getElem?_getD]
  rcases h : L[i]? with _ | r
  · simp
  · have hr : r ∈ clauses w := hL r (List.mem_of_getElem? h)
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hr)
    simp only [Option.getD_some]
    unfold trunc at hw
    omega

theorem pkv_lang_iff (w : List SatSym) :
    POKLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ pkv_vres w y = true := by
  classical
  have hcl := length_clauses_le w
  unfold POKLang pkv_vres
  rcases hc : clauses w with _ | ⟨br, _ | ⟨kr, items⟩⟩
  · simp
  · simp
  · rw [hc] at hcl
    simp only [List.length_cons] at hcl
    have hrow : ∀ i, (items.getD i []).length ≤ w.length :=
      pkv_row_le w items (fun r hr => by rw [hc]; simp [hr])
    have key : ∀ y : Str, pkv_go items y [] br.length kr.length = true ↔
        pkv_C items (fun u => y.getD u false) (fun j => y.getD j false) ∧
        pkv_S items (fun u => y.getD u false) 0 ≤ br.length ∧
        kr.length ≤ pkv_S items (fun u => y.getD u false) 1 := by
      intro y
      have := pkv_go_iff items y [] br.length kr.length y (by simp)
      simpa using this
    set N := items.length / 3 with hN
    have hNw : N ≤ w.length := by omega
    constructor
    · rintro ⟨U, hU1, hU2, hU3, hU4⟩
      let y : Str := (List.range w.length).map (fun j => decide (j ∈ U ∨ N ≤ j))
      have hy : ∀ j, y.getD j false = true ↔ j < w.length ∧ (j ∈ U ∨ N ≤ j) := by
        intro j
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map]
        by_cases hj : j < w.length <;> simp [hj]
      have hF : (Finset.range N).filter (fun u => y.getD u false = true) = U := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, hy]
        constructor
        · rintro ⟨hu, -, h | h⟩
          · exact h
          · omega
        · intro hu
          have := hU1 u hu
          exact ⟨this, by omega, Or.inl hu⟩
      refine ⟨y, by simp [y], (key y).2 ⟨?_, ?_, ?_⟩⟩
      · intro u hu hg j hj
        have huU : u ∈ U := by
          rw [hy] at hg; rcases hg.2 with h | h
          · exact h
          · omega
        rw [hy]
        have hjl : j < (items.getD (3 * u + 2) []).length := by
          by_contra hn
          rw [List.getD_eq_default _ _ (by omega)] at hj
          exact absurd hj (by decide)
        have := hrow (3 * u + 2)
        by_cases hjN : j < N
        · exact ⟨by omega, Or.inl (hU2 u huU j hjN hj)⟩
        · exact ⟨by omega, Or.inr (by omega)⟩
      · unfold pkv_S; rw [← hN, hF]; exact hU3
      · unfold pkv_S; rw [← hN, hF]; exact hU4
    · rintro ⟨y, -, hy⟩
      obtain ⟨hC, hB, hK⟩ := (key y).1 hy
      refine ⟨(Finset.range N).filter (fun u => y.getD u false = true), ?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        exact hu.1
      · intro u hu u' hu' hp
        simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
        exact ⟨hu', hC u hu.1 hu.2 u' hp⟩
      · exact hB
      · exact hK

/-! ## Transfer to the official class -/

/-- **PARTIALLY ORDERED KNAPSACK (unary) ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem pok_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      POKLang := by
  classical
  have hrun := fun z => ((pkv_exec_ver z).mono (pkv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg pkv_ver) (tb 9 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg pkv_ver, 9, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => pkv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => pkv_vres w y = true, 1, hR, fun w => ?_⟩
  rw [pkv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.POKnap
