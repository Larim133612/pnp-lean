import Pnp.Karp.TestCollVerB
import Pnp.Karp.SetCoverNP

/-!
# MINIMUM TEST COLLECTION ∈ NP (official definition)

The checking relation is `tcv_vres w y = true` (`Pnp/Karp/TestCollVerB.lean`).

* `tcv_tri_getD`: the pair update ORs the pair bits `tcv_tri c []` into the pair vector;
* `tcv_pairs`: the OR of the pair bits of a family of vectors of length `n` is all set iff every
  pair `p < p' < n` is distinguished by some member of the family;
* `tcv_go_iff`, `tcv_vres_iff`: what the verifier accepts;
* `tcv_tcLang_iff`: `TCLang w ↔ ∃ y, |y| ≤ |w| ∧ tcv_vres w y` (the certificate is the
  indicator list of the finset `S`);
* `tc_in_np`: `TCLang ∈ NP`, via `tcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.TestColl

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover

/-! ## The pair vector -/

theorem tcv_in_getD (a : Bool) : ∀ (X P : Str) (j : ℕ), j < X.length →
    (tcv_in a X P).getD j false = (P.getD j false || (a ^^ X.getD j false))
  | [], _, j, hj => by simp at hj
  | x :: X, P, j, hj => by
    rcases j with _ | j
    · cases P <;> simp [tcv_in]
    · simp only [tcv_in, List.getD_cons_succ]
      rw [tcv_in_getD a X P.tail j (by simpa using hj)]
      cases P <;> simp

theorem tcv_getD_drop (P : Str) (m i : ℕ) : (P.drop m).getD i false = P.getD (m + i) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem tcv_tri_getD : ∀ (c P : Str) (j : ℕ), j < tcv_tl c.length →
    (tcv_tri c P).getD j false = (P.getD j false || (tcv_tri c []).getD j false)
  | [], _, j, hj => by simp [tcv_tl] at hj
  | a :: X, P, j, hj => by
    simp only [List.length_cons, tcv_tl] at hj
    simp only [tcv_tri, List.drop_nil]
    by_cases h : j < X.length
    · rw [List.getD_append _ _ _ _ (by rw [tcv_in_length]; exact h),
        List.getD_append _ _ _ _ (by rw [tcv_in_length]; exact h),
        tcv_in_getD a X P j h, tcv_in_getD a X [] j h]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [tcv_in_length]; omega),
        List.getD_append_right _ _ _ _ (by rw [tcv_in_length]; omega), tcv_in_length,
        tcv_tri_getD X _ _ (by omega), tcv_getD_drop]
      simp only [tcv_in_length]; congr 2; omega

theorem tcv_in_rep : ∀ n : ℕ, tcv_in false (List.replicate n false) [] = List.replicate n false
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, tcv_in, tcv_in_rep n]

theorem tcv_tri_rep : ∀ n : ℕ,
    tcv_tri (List.replicate n false) [] = List.replicate (tcv_tl n) false
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, tcv_tri, List.drop_nil, tcv_in_rep, List.length_replicate,
      tcv_tri_rep n, tcv_tl, List.replicate_append_replicate]

/-- The pair bits of `c` (length `n + 1`). -/
theorem tcv_tri_getD_cons (n : ℕ) (c : Str) (hc : c.length = n + 1) (j : ℕ) :
    (tcv_tri c []).getD j false = if j < n then (c.headD false ^^ c.tail.getD j false)
      else (tcv_tri c.tail []).getD (j - n) false := by
  obtain ⟨a, X, rfl⟩ := List.exists_cons_of_length_eq_add_one hc
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hc
  subst hc
  simp only [tcv_tri, List.drop_nil, List.headD_cons, List.tail_cons]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by rw [tcv_in_length]; exact h), tcv_in_getD a X [] j h]
    simp
  · rw [List.getD_append_right _ _ _ _ (by rw [tcv_in_length]; omega), tcv_in_length]

theorem tcv_pairs : ∀ (n : ℕ) (c : ℕ → Str) (S : ℕ → Prop), (∀ i, S i → (c i).length = n) →
    ((∀ j < tcv_tl n, ∃ i, S i ∧ (tcv_tri (c i) []).getD j false = true) ↔
      ∀ p p', p < p' → p' < n → ∃ i, S i ∧ (c i).getD p false ≠ (c i).getD p' false)
  | 0, c, S, _ => by simp [tcv_tl]
  | n + 1, c, S, hc => by
    have ih := tcv_pairs n (fun i => (c i).tail) S (fun i hi => by simp [hc i hi])
    have hL : (∀ j < tcv_tl (n + 1), ∃ i, S i ∧ (tcv_tri (c i) []).getD j false = true) ↔
        (∀ j < n, ∃ i, S i ∧ (c i).headD false ≠ (c i).tail.getD j false) ∧
        (∀ j < tcv_tl n, ∃ i, S i ∧ (tcv_tri (c i).tail []).getD j false = true) := by
      simp only [tcv_tl]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · obtain ⟨i, hi, h2⟩ := h j (by omega)
          rw [tcv_tri_getD_cons n _ (hc i hi), if_pos hj, Bool.xor_iff_ne] at h2
          exact ⟨i, hi, h2⟩
        · obtain ⟨i, hi, h2⟩ := h (n + j) (by omega)
          rw [tcv_tri_getD_cons n _ (hc i hi), if_neg (by omega), Nat.add_sub_cancel_left] at h2
          exact ⟨i, hi, h2⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjn : j < n
        · obtain ⟨i, hi, h3⟩ := h1 j hjn
          refine ⟨i, hi, ?_⟩
          rw [tcv_tri_getD_cons n _ (hc i hi), if_pos hjn, Bool.xor_iff_ne]
          exact h3
        · obtain ⟨i, hi, h3⟩ := h2 (j - n) (by omega)
          refine ⟨i, hi, ?_⟩
          rw [tcv_tri_getD_cons n _ (hc i hi), if_neg hjn]
          exact h3
    have hR : (∀ p p', p < p' → p' < n + 1 → ∃ i, S i ∧ (c i).getD p false ≠ (c i).getD p' false) ↔
        (∀ j < n, ∃ i, S i ∧ (c i).headD false ≠ (c i).tail.getD j false) ∧
        (∀ p p', p < p' → p' < n → ∃ i, S i ∧ (c i).tail.getD p false ≠ (c i).tail.getD p' false) := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun p p' hp hp' => ?_⟩
        · obtain ⟨i, hi, h2⟩ := h 0 (j + 1) (by omega) (by omega)
          rw [scv_getD_zero, scv_getD_succ] at h2
          exact ⟨i, hi, h2⟩
        · obtain ⟨i, hi, h2⟩ := h (p + 1) (p' + 1) (by omega) (by omega)
          rw [scv_getD_succ, scv_getD_succ] at h2
          exact ⟨i, hi, h2⟩
      · rintro ⟨h1, h2⟩ p p' hp hp'
        obtain ⟨q', rfl⟩ : ∃ q', p' = q' + 1 := ⟨p' - 1, by omega⟩
        rcases p with _ | q
        · obtain ⟨i, hi, h3⟩ := h1 q' (by omega)
          refine ⟨i, hi, ?_⟩
          rw [scv_getD_zero, scv_getD_succ]; exact h3
        · obtain ⟨i, hi, h3⟩ := h2 q q' (by omega) (by omega)
          refine ⟨i, hi, ?_⟩
          rw [scv_getD_succ, scv_getD_succ]; exact h3
    rw [hL, hR, ih]

/-! ## The main loop -/

theorem tcv_pre_false : ∀ (r : List SatSym) (V : Str), scv_pre false r V = V.take r.length
  | [], V => by simp [scv_pre]
  | _ :: _, [] => by simp [scv_pre]
  | s :: r, v :: V => by simp [scv_pre, tcv_pre_false r V]

theorem tcv_or_false (r : List SatSym) (V : Str) : scv_or false r V = V := by
  rw [scv_or, tcv_pre_false, List.take_append_drop]

theorem tcv_go_iff (N : ℕ) : ∀ (rows : List (List SatSym)) (P K y : Str),
    P.length = tcv_tl N →
    (tcv_go (List.replicate N false) P K rows y = true ↔
      (∑ i ∈ Finset.range rows.length, if y.getD i false = true then 1 else 0) ≤ K.length ∧
      ∀ j < tcv_tl N, P.getD j false = true ∨ ∃ i < rows.length, y.getD i false = true ∧
        (tcv_tri (scv_or true (rows.getD i []) (List.replicate N false)) []).getD j false = true)
  | [], P, K, y, hP => by
    simp only [tcv_go, xv_all_iff, hP, List.length_nil, Finset.range_zero, Finset.sum_empty,
      zero_le, true_and, Nat.not_lt_zero, false_and, exists_false, or_false]
  | r :: rows, P, K, y, hP => by
    rw [tcv_go, List.length_cons, Finset.sum_range_succ']
    simp only [scv_getD_succ, scv_getD_zero]
    by_cases hc : (y.headD false && K.isEmpty) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨h1, rfl⟩ := hc
      rw [h1]
      simp only [if_true, List.length_nil]
      constructor
      · intro h; exact absurd h Bool.false_ne_true
      · rintro ⟨h, -⟩; omega
    · rw [if_neg hc]
      rcases hb : y.headD false with _ | _
      · rw [if_neg Bool.false_ne_true, tcv_or_false, tcv_go_iff N rows P K y.tail hP]
        simp only [Bool.false_eq_true, if_false, add_zero]
        refine and_congr Iff.rfl (forall₂_congr fun j hj => or_congr Iff.rfl ?_)
        constructor
        · rintro ⟨i, hi, h1, h2⟩
          exact ⟨i + 1, by omega, by rwa [scv_getD_succ], by simpa using h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          rcases i with _ | i
          · rw [scv_getD_zero, hb] at h1; exact absurd h1 Bool.false_ne_true
          · exact ⟨i, by omega, by rwa [scv_getD_succ] at h1, by simpa using h2⟩
      · rw [hb] at hc
        simp only [Bool.true_and, List.isEmpty_iff] at hc
        have hK : 0 < K.length := List.length_pos_iff.2 hc
        have hl : (scv_or true r (List.replicate N false)).length = N := by
          rw [scv_or_length, List.length_replicate]
        rw [if_pos rfl, List.length_replicate,
          tcv_go_iff N rows _ K.tail y.tail (by rw [tcv_tri_length, hl])]
        simp only [if_true, List.length_tail]
        refine and_congr (by omega) (forall₂_congr fun j hj => ?_)
        rw [tcv_tri_getD _ _ _ (by rw [hl]; exact hj)]
        simp only [Bool.or_eq_true]
        constructor
        · rintro ((h | h) | ⟨i, hi, h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨0, by omega, by rwa [scv_getD_zero], by simpa using h⟩
          · exact Or.inr ⟨i + 1, by omega, by rwa [scv_getD_succ], by simpa using h2⟩
        · rintro (h | ⟨i, hi, h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · rcases i with _ | i
            · exact Or.inl (Or.inr (by simpa using h2))
            · exact Or.inr ⟨i, by omega, by rwa [scv_getD_succ] at h1, by simpa using h2⟩

theorem tcv_vec_getD (N : ℕ) (r : List SatSym) (p : ℕ) (hp : p < N) :
    (scv_or true r (List.replicate N false)).getD p false = decide (r.getD p zero = pos) := by
  rw [scv_or_getD _ _ _ _ (by simpa using hp), xv_getD_rep]
  simp

theorem tcv_vres_iff (w : List SatSym) (y : Str) :
    tcv_vres w y = true ↔ ∃ u kr rs, clauses w = u :: kr :: rs ∧
      (∑ i ∈ Finset.range rs.length, if y.getD i false = true then 1 else 0) ≤ kr.length ∧
      ∀ p p', p < p' → p' < u.length → ∃ i, (i < rs.length ∧ y.getD i false = true) ∧
        ¬((rs.getD i []).getD p zero = pos ↔ (rs.getD i []).getD p' zero = pos) := by
  unfold tcv_vres
  rcases clauses w with _ | ⟨u, _ | ⟨kr, rs⟩⟩
  · simp
  · simp
  · rw [tcv_go_iff u.length rs _ _ y (by rw [tcv_tri_length, List.length_replicate])]
    simp only [tcv_tri_rep, xv_getD_rep, Bool.false_eq_true, false_or, List.length_replicate,
      List.cons.injEq]
    have hp := tcv_pairs u.length (fun i => scv_or true (rs.getD i []) (List.replicate u.length false))
      (fun i => i < rs.length ∧ y.getD i false = true)
      (fun i _ => by rw [scv_or_length, List.length_replicate])
    have e1 : (∀ j < tcv_tl u.length, ∃ i < rs.length, y.getD i false = true ∧
        (tcv_tri (scv_or true (rs.getD i []) (List.replicate u.length false)) []).getD j false
          = true) ↔
        (∀ j < tcv_tl u.length, ∃ i, (i < rs.length ∧ y.getD i false = true) ∧
        (tcv_tri (scv_or true (rs.getD i []) (List.replicate u.length false)) []).getD j false
          = true) := by
      simp only [and_assoc]
    rw [e1, hp]
    have e2 : ∀ p p', p < p' → p' < u.length → ∀ i,
        ((scv_or true (rs.getD i []) (List.replicate u.length false)).getD p false ≠
          (scv_or true (rs.getD i []) (List.replicate u.length false)).getD p' false ↔
        ¬((rs.getD i []).getD p zero = pos ↔ (rs.getD i []).getD p' zero = pos)) := by
      intro p p' hpp hp' i
      rw [tcv_vec_getD _ _ _ (by omega), tcv_vec_getD _ _ _ hp', Ne, decide_eq_decide]
    constructor
    · rintro ⟨hcnt, h⟩
      refine ⟨u, kr, rs, ⟨rfl, rfl, rfl⟩, hcnt, fun p p' hpp hp' => ?_⟩
      obtain ⟨i, hi, h2⟩ := h p p' hpp hp'
      exact ⟨i, hi, (e2 p p' hpp hp' i).1 h2⟩
    · rintro ⟨u', kr', rs', ⟨rfl, rfl, rfl⟩, hcnt, h⟩
      refine ⟨hcnt, fun p p' hpp hp' => ?_⟩
      obtain ⟨i, hi, h2⟩ := h p p' hpp hp'
      exact ⟨i, hi, (e2 p p' hpp hp' i).2 h2⟩

/-! ## The language -/

theorem tcv_tcLang_iff (w : List SatSym) :
    TCLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ tcv_vres w y = true := by
  unfold TCLang
  simp only [tcv_vres_iff]
  constructor
  · rintro ⟨u, kr, rs, hw, S, hS, hSr, hsep⟩
    let y : Str := (List.range rs.length).map (fun i => decide (i ∈ S))
    have hy : ∀ i < rs.length, y.getD i false = decide (i ∈ S) := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa [y] using hi)]
      simp [y]
    refine ⟨y, ?_, u, kr, rs, hw, ?_, fun p p' hpp hp' => ?_⟩
    · have h1 := length_clauses_le w
      rw [hw] at h1
      simp only [List.length_cons] at h1
      simp only [y, List.length_map, List.length_range]
      omega
    · rw [← Finset.card_filter]
      refine le_trans (Finset.card_le_card fun i hi => ?_) hS
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [hy i hi.1] at hi
      simpa using hi.2
    · obtain ⟨i, hi, h⟩ := hsep p (by omega) p' hp' (by omega)
      exact ⟨i, ⟨hSr i hi, by rw [hy i (hSr i hi)]; simpa using hi⟩, h⟩
  · rintro ⟨y, -, u, kr, rs, hw, hcnt, hsep⟩
    refine ⟨u, kr, rs, hw, (Finset.range rs.length).filter (fun i => y.getD i false = true),
      ?_, fun i hi => ?_, fun p hp p' hp' hne => ?_⟩
    · rw [Finset.card_filter]; exact hcnt
    · exact Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    · rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨i, ⟨hi, h1⟩, h2⟩ := hsep p p' h hp'
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h1⟩, h2⟩
      · obtain ⟨i, ⟨hi, h1⟩, h2⟩ := hsep p' p h hp
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h1⟩, fun e => h2 e.symm⟩

/-! ## Transfer to the official class -/

/-- **MINIMUM TEST COLLECTION ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem tc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym) TCLang := by
  classical
  have hrun := fun z => ((tcv_exec_ver z).mono (tcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg tcv_ver) (tb 5 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg tcv_ver, 5, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => tcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => tcv_vres w y = true, 1, hR, fun w => ?_⟩
  rw [tcv_tcLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.TestColl
