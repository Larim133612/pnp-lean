import Pnp.Karp.SchedIDVerC

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES ∈ NP (official definition)

The checking relation is `sdv_vres w y = true` (`Pnp/Karp/SchedIDVerA.lean`): the certificate
`y` lists the slots `σ j` in unary (`sdv_cv y j`, each value followed by `false`).

* `sdv_go_iff`, `sdv_ok_iff`, `sdv_cnt_eq`: the meaning of the verifier;
* `sdv_cv_cert`: the certificate `sdv_cert L` of a list of values;
* `sdv_lang_iff`: `SIDLang w ↔ ∃ y, |y| ≤ |w|² ∧ sdv_vres w y`;
* `sid_in_np`: `SIDLang ∈ NP`, via `sdv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.SchedID

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## Meaning of the verifier -/

theorem sdv_getD_tail (P : Str) (i : ℕ) : P.tail.getD i false = P.getD (i + 1) false := by
  cases P <;> simp

theorem sdv_ok_iff (s : ℕ) : ∀ (k : ℕ) (P W : Str),
    sdv_ok s k P W = true ↔ ∀ i < k, P.getD i false = true → sdv_cv W i < s
  | 0, P, W => by simp [sdv_ok]
  | k + 1, P, W => by
    rw [sdv_ok, Bool.and_eq_true, sdv_ok_iff s k P.tail (sdv_uv W).2]
    constructor
    · rintro ⟨h1, h2⟩ i hi hP
      rcases i with _ | i
      · have : P.headD false = true := by cases P <;> simp_all
        simp only [this, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
        exact h1
      · rw [sdv_cv_succ]
        exact h2 i (by omega) (by rw [sdv_getD_tail]; exact hP)
    · intro h
      refine ⟨?_, fun i hi hP => ?_⟩
      · cases hP : P.headD false
        · simp
        · have := h 0 (by omega) (by cases P <;> simp_all)
          simpa [sdv_cv_zero] using this
      · have := h (i + 1) (by omega) (by rw [← sdv_getD_tail]; exact hP)
        rwa [sdv_cv_succ] at this

theorem sdv_cnt_eq (s : ℕ) : ∀ (k : ℕ) (P W : Str),
    sdv_cnt s k P W = ((List.range k).filter fun i => sdv_cv W i = s).length
  | 0, P, W => by simp [sdv_cnt]
  | k + 1, P, W => by
    rw [sdv_cnt, sdv_cnt_eq s k P.tail (sdv_uv W).2, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have e : ((fun i => decide (sdv_cv W i = s)) ∘ Nat.succ) =
        fun i => decide (sdv_cv (sdv_uv W).2 i = s) := by
      funext i; simp [sdv_cv_succ]
    rw [e]
    by_cases h : sdv_cv W 0 = s
    · rw [sdv_cv_zero] at h
      simp [h, sdv_cv_zero]; omega
    · rw [sdv_cv_zero] at h
      simp [h, sdv_cv_zero]

theorem sdv_go_iff (m : ℕ) (Y : Str) (n : ℕ) : ∀ (rows : List (List SatSym)) (R : Str),
    sdv_go m Y n rows R = true ↔ ∀ j < rows.length / 2,
      sdv_ok (sdv_cv R j) n ((rows.getD (2 * j) []).map isPos) Y = true ∧
      sdv_cnt (sdv_cv R j) n ((rows.getD (2 * j) []).map isPos) Y ≤ m ∧
      sdv_cv R j < (rows.getD (2 * j + 1) []).length
  | [], R => by simp [sdv_go]
  | [p], R => by simp [sdv_go]
  | p :: d :: rows, R => by
    rw [sdv_go, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, sdv_go_iff m Y n rows (sdv_uv R).2]
    have hl : (p :: d :: rows).length / 2 = rows.length / 2 + 1 := by simp; omega
    rw [hl]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ j hj
      rcases j with _ | j
      · exact ⟨h1, h2, h3⟩
      · have := h4 j (by omega)
        rw [sdv_cv_succ]
        simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
          show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring] using this
    · intro h
      have h0 := h 0 (by omega)
      refine ⟨⟨⟨h0.1, h0.2.1⟩, h0.2.2⟩, fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rw [sdv_cv_succ] at this
      simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
        show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring] using this

theorem sdv_map_isPos (r : List SatSym) (i : ℕ) :
    (r.map isPos).getD i false = true ↔ r.getD i zero = pos := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases r[i]? with _ | x
  · simp
  · cases x <;> simp [isPos]

/-! ## Certificates -/

/-- The unary code of a list of values. -/
def sdv_cert (L : List ℕ) : Str := L.flatMap fun a => List.replicate a true ++ [false]

theorem sdv_uv_rep (r : Str) : ∀ a : ℕ, sdv_uv (List.replicate a true ++ false :: r) = (a, r)
  | 0 => rfl
  | a + 1 => by simp [List.replicate_succ, sdv_uv, sdv_uv_rep r a]

theorem sdv_wd_cert : ∀ (j : ℕ) (L : List ℕ), sdv_wd j (sdv_cert L) = sdv_cert (L.drop j)
  | 0, L => rfl
  | j + 1, [] => by
    simp only [sdv_wd, sdv_cert, List.flatMap_nil, List.drop_nil]
    show sdv_wd j [] = []
    simpa [sdv_cert] using sdv_wd_cert j []
  | j + 1, a :: L => by
    have : sdv_uv (sdv_cert (a :: L)) = (a, sdv_cert L) := by
      simp only [sdv_cert, List.flatMap_cons, List.append_assoc, List.singleton_append]
      exact sdv_uv_rep _ a
    simp only [sdv_wd, this, List.drop_succ_cons]
    exact sdv_wd_cert j L

theorem sdv_cv_cert (L : List ℕ) (j : ℕ) : sdv_cv (sdv_cert L) j = L.getD j 0 := by
  rw [sdv_cv, sdv_wd_cert]
  rcases h : L.drop j with _ | ⟨a, L'⟩
  · rw [List.drop_eq_nil_iff] at h
    rw [List.getD_eq_default _ _ h]; simp [sdv_cert, sdv_uv]
  · have : sdv_uv (sdv_cert (a :: L')) = (a, sdv_cert L') := by
      simp only [sdv_cert, List.flatMap_cons, List.append_assoc, List.singleton_append]
      exact sdv_uv_rep _ a
    rw [this]
    have h2 : L[j]? = some a := by
      have := congrArg (·[0]?) h
      simpa [List.getElem?_drop] using this
    rw [List.getD_eq_getElem?_getD, h2]; rfl

theorem sdv_length_cert : ∀ L : List ℕ, (sdv_cert L).length = (L.map (· + 1)).sum
  | [] => rfl
  | a :: L => by
    simp only [sdv_cert, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_singleton, List.map_cons, List.sum_cons] at *
    rw [← sdv_cert, sdv_length_cert L]

/-! ## The language -/

theorem sdv_lang_iff (w : List SatSym) :
    SIDLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ sdv_vres w y = true := by
  unfold SIDLang sdv_vres
  have hrow : ∀ r ∈ clauses w, r.length ≤ w.length := fun r hr => by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hr)
    have h2 := sum_length_le (clauses w)
    have h3 := length_trunc_le w
    unfold trunc at h3
    omega
  have hcl := length_clauses_le w
  rcases hc : clauses w with _ | ⟨mv, rest⟩
  · simp
  rw [hc] at hrow hcl
  simp only [List.length_cons] at hcl
  set N := rest.length / 2
  constructor
  · rintro ⟨σ, h1, h2, h3⟩
    set L := (List.range N).map σ
    have hL : ∀ j < N, L.getD j 0 = σ j := fun j hj => by
      simp [L, List.getD_eq_getElem?_getD, hj]
    refine ⟨sdv_cert L, ?_, (sdv_go_iff _ _ _ rest _).2 fun j hj => ?_⟩
    · rw [sdv_length_cert]
      have hb : ∀ x ∈ L.map (· + 1), x ≤ w.length := by
        intro x hx
        simp only [L, List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        have := h1 j hj
        have hm : rest.getD (2 * j + 1) [] ∈ mv :: rest := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.mem_cons_of_mem _ (List.getElem_mem _)
        have := hrow _ hm
        omega
      have := List.sum_le_card_nsmul _ _ hb
      simp only [List.length_map, List.length_range, smul_eq_mul, L] at this
      rw [pow_two]
      exact this.trans (Nat.mul_le_mul_right _ (by omega))
    · rw [sdv_cv_cert, hL j hj]
      refine ⟨(sdv_ok_iff _ _ _ _).2 fun i hi hp => ?_, ?_, h1 j hj⟩
      · rw [sdv_cv_cert, hL i hi]
        exact h3 j hj i hi ((sdv_map_isPos _ _).1 hp)
      · rw [sdv_cnt_eq]
        have e : ((List.range N).filter fun i => sdv_cv (sdv_cert L) i = σ j) =
            (List.range N).filter fun i => σ i = σ j := by
          apply List.filter_congr
          intro i hi
          rw [List.mem_range] at hi
          rw [sdv_cv_cert, hL i hi]
        rw [e]; exact h2 _
  · rintro ⟨y, -, hy⟩
    have hg := (sdv_go_iff _ _ _ rest _).1 hy
    refine ⟨sdv_cv y, fun j hj => (hg j hj).2.2, fun s => ?_, fun j hj i hi hp => ?_⟩
    · by_cases hs : ∃ j < N, sdv_cv y j = s
      · obtain ⟨j, hj, rfl⟩ := hs
        have := (hg j hj).2.1
        rwa [sdv_cnt_eq] at this
      · push Not at hs
        have : ((List.range N).filter fun j => sdv_cv y j = s) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          rw [List.mem_range] at hj
          simpa using hs j hj
        rw [this]; simp
    · exact (sdv_ok_iff _ _ _ _).1 (hg j hj).1 i hi ((sdv_map_isPos _ _).2 hp)

/-! ## Transfer to the official class -/

/-- **SCHEDULING WITH INDIVIDUAL DEADLINES ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem sid_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      SIDLang := by
  classical
  have hrun := fun z => ((sdv_exec_ver z).mono (sdv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg sdv_ver) (tb 11 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg sdv_ver, 11, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => sdv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => sdv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [sdv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.SchedID
