import Pnp.Karp.KernelVer

/-!
# KERNEL ∈ NP (official definition)

The checking relation is `vresK w y = true` (`Pnp/Karp/KernelVer.lean`): the certificate `y`
is the indicator list of the kernel (`K = {v | y_v}`; every set bit must be a vertex index).

* `cnt_eq_zero_iff`: a row has no hit iff no set column bit meets a `pos` entry;
* `goK_iff`: the verifier's main loop accepts iff all set bits are vertex indices and, for every
  vertex `v`, "`v` has no arc to another selected vertex" is equivalent to "`v` is selected";
* `kerLang_iff`: `KerLang w ↔ ∃ y, |y| ≤ |w| ∧ vresK w y`;
* `ker_in_np`: `KerLang ∈ NP`, via `exec_verK` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.Kernel

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.IndSet (checkRowI checkRowI_iff)

/-! ## Semantics of the row check -/

theorem cnt_eq_zero_iff_check : ∀ (r : List SatSym) (Y : Str), cnt r Y = 0 ↔ checkRowI r Y = true
  | [], _ => by simp [cnt, checkRowI]
  | _ :: r, [] => by rw [cnt, checkRowI]; exact cnt_eq_zero_iff_check r []
  | s :: r, c :: Y => by
    have ih := cnt_eq_zero_iff_check r Y
    rw [cnt, checkRowI]
    cases c <;> cases s <;> simp [isPos, ih]

theorem cnt_eq_zero_iff (r : List SatSym) (Y : Str) :
    cnt r Y = 0 ↔ ∀ j, Y.getD j false = true → r.getD j zero ≠ pos := by
  rw [cnt_eq_zero_iff_check, checkRowI_iff]

/-! ## The main loop -/

theorem getD_headD_tail (R : Str) (k : ℕ) :
    (R.headD false :: R.tail).getD k false = R.getD k false := by
  rcases R with _ | ⟨b, R⟩
  · rcases k with _ | k <;> simp
  · simp

theorem goK_iff : ∀ (rows : List (List SatSym)) (R Dn : Str) (f : ℕ → Bool),
    (∀ j, (Dn.reverse ++ R).getD j false = f j) →
    (goK rows R Dn = true ↔ (∀ j, Dn.length + rows.length ≤ j → f j = false) ∧
      ∀ i < rows.length, ((∀ j, j ≠ Dn.length + i → f j = true →
        (rows.getD i []).getD j zero ≠ pos) ↔ f (Dn.length + i) = true))
  | [], R, Dn, f, hf => by
    have hR : ∀ k, R.getD k false = f (Dn.length + k) := by
      intro k
      rw [← hf, getD_append_right _ _ _ (by simp)]; simp
    rw [goK, allF_iff]
    simp only [List.length_nil, Nat.add_zero, Nat.not_lt_zero, false_imp_iff, implies_true,
      and_true]
    constructor
    · intro h j hj
      have := h (j - Dn.length); rw [hR, Nat.add_sub_cancel' hj] at this; exact this
    · intro h k; rw [hR]; exact h _ (by omega)
  | r :: rows, R, Dn, f, hf => by
    set p := Dn.length with hp
    have hY : ∀ j, (Dn.reverse ++ false :: R.tail).getD j false = (f j && j != p) := by
      intro j
      rcases lt_trichotomy j p with h | rfl | h
      · rw [getD_append_left _ _ _ (by simp; omega), ← hf,
          getD_append_left _ _ _ (by simp; omega)]
        simp [Nat.ne_of_lt h]
      · rw [getD_append_right _ _ _ (by simp [hp])]; simp [hp]
      · rw [getD_append_right _ _ _ (by simp; omega), ← hf, getD_append_right _ _ _ (by simp; omega)]
        simp only [List.length_reverse]
        rw [show j - Dn.length = (j - Dn.length - 1) + 1 by omega, List.getD_cons_succ,
          ← getD_headD_tail R, List.getD_cons_succ]
        simp [Nat.ne_of_gt h]
    have hhd : R.headD false = f p := by
      rw [← hf, getD_append_right _ _ _ (by simp [hp]), List.length_reverse, ← hp, Nat.sub_self,
        ← getD_headD_tail R]; simp
    have hf' : ∀ j, ((R.headD false :: Dn).reverse ++ R.tail).getD j false = f j := by
      intro j
      rw [← hf, List.reverse_cons, List.append_assoc, List.singleton_append]
      by_cases hj : j < Dn.length
      · rw [getD_append_left _ _ _ (by simpa using hj), getD_append_left _ _ _ (by simpa using hj)]
      · rw [getD_append_right _ _ _ (by simp; omega), getD_append_right _ _ _ (by simp; omega),
          getD_headD_tail]
    have ih := goK_iff rows R.tail (R.headD false :: Dn) f hf'
    have hrow : (decide (cnt r (Dn.reverse ++ false :: R.tail) = 0) == R.headD false) = true ↔
        ((∀ j, j ≠ p → f j = true → r.getD j zero ≠ pos) ↔ f p = true) := by
      have hc := cnt_eq_zero_iff r (Dn.reverse ++ false :: R.tail)
      simp only [hY, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      have hc' : cnt r (Dn.reverse ++ false :: R.tail) = 0 ↔
          ∀ j, j ≠ p → f j = true → r.getD j zero ≠ pos :=
        hc.trans ⟨fun h j hj hfj => h j ⟨hfj, hj⟩, fun h j hj => h j hj.2 hj.1⟩
      rw [hhd]
      cases f p <;> simp [hc']
    rw [goK, Bool.and_eq_true, hrow, ih]
    simp only [List.length_cons]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun j hj => h1 j (by omega), fun i hi => ?_⟩
      rcases i with _ | i
      · simpa using h0
      · have := h2 i (by omega)
        rw [show Dn.length + 1 + i = p + (i + 1) by omega] at this
        simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h2 0 (by omega), fun j hj => h1 j (by omega), fun i hi => ?_⟩
      have := h2 (i + 1) (by omega)
      rw [show p + (i + 1) = Dn.length + 1 + i by omega] at this
      simpa using this

theorem vresK_iff (w : List SatSym) (y : Str) :
    vresK w y = true ↔ (∀ j, (clauses w).length ≤ j → y.getD j false = false) ∧
      ∀ i < (clauses w).length, ((∀ j, j ≠ i → y.getD j false = true →
        ((clauses w).getD i []).getD j zero ≠ pos) ↔ y.getD i false = true) := by
  unfold vresK
  have := goK_iff (clauses w) y [] (fun j => y.getD j false) (fun j => by simp)
  simpa using this

/-! ## Transfer to the official class -/

theorem inNP_of_vresK (L : Millennium.Language (List SatSym))
    (hL : ∀ w, L w ↔ ∃ y : Str, y.length ≤ w.length ∧ vresK w y = true) :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym) L := by
  classical
  have hrun := fun z => ((exec_verK z).mono (TverK_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg verK) (tb 8 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg verK, 8, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => vresK w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => vresK w y = true, 1, hR, fun w => ?_⟩
  rw [hL]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

/-! ## Short certificates for KERNEL -/

theorem kerLang_iff (w : List SatSym) :
    KerLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ vresK w y = true := by
  classical
  have hcl := length_clauses_le w
  simp only [vresK_iff]
  unfold KerLang arc Pnp.Karp.CommonSub.ent
  set rows := clauses w
  constructor
  · rintro ⟨K, hK, hind, habs⟩
    let y : Str := (List.range rows.length).map fun i => decide (i ∈ K)
    have hy : ∀ i, y.getD i false = decide (i ∈ K) := by
      intro i
      by_cases hi : i < rows.length
      · simp [y, List.getD_eq_getElem?_getD, hi]
      · rw [List.getD_eq_default _ _ (by simp [y]; omega)]
        symm; simp only [decide_eq_false_iff_not]; exact fun h => hi (hK i h)
    refine ⟨y, by simp [y]; omega, fun j hj => ?_, fun i hi => ?_⟩
    · rw [hy]; simp only [decide_eq_false_iff_not]; exact fun h => by have := hK j h; omega
    · simp only [hy, decide_eq_true_eq]
      constructor
      · intro h
        by_contra hiK
        obtain ⟨u, huK, hu⟩ := habs i hi hiK
        exact h u (fun e => hiK (e ▸ huK)) huK hu
      · intro hiK j hji hjK
        exact hind i hiK j hjK (Ne.symm hji)
  · rintro ⟨y, -, h1, h2⟩
    have hlt : ∀ j, y.getD j false = true → j < rows.length := by
      intro j hj; by_contra h; rw [h1 j (by omega)] at hj; cases hj
    refine ⟨(Finset.range rows.length).filter fun i => y.getD i false = true, ?_, ?_, ?_⟩
    · intro v hv; simpa using (Finset.mem_filter.1 hv).1
    · intro u hu v hv huv
      simp only [Finset.mem_filter, Finset.mem_range] at hu hv
      exact ((h2 u hu.1).2 hu.2) v (Ne.symm huv) hv.2
    · intro v hv hvK
      have hyv : ¬ y.getD v false = true := fun h => hvK (Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, h⟩)
      have hn := mt (h2 v hv).1 hyv
      push Not at hn
      obtain ⟨u, huv, hyu, hu⟩ := hn
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt u hyu), hyu⟩, hu⟩

/-- **KERNEL ∈ NP** for the official class `NP`. -/
theorem ker_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      KerLang :=
  inNP_of_vresK KerLang kerLang_iff

end Pnp.Karp.Kernel
