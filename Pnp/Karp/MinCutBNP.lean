import Pnp.Karp.MinCutBVerA
import Pnp.Karp.MaxCutNP

/-!
# MINIMUM CUT INTO BOUNDED SETS ∈ NP (official definition)

The checking relation is `mbv_vres w y = true` (`Pnp/Karp/MinCutBVer.lean`,
`Pnp/Karp/MinCutBVerA.lean`): the certificate `y` puts vertex `v` on the side `y.getD v false`.

* `mbv_go_eq`: the main loop accepts iff `s`, `t` are vertices, `s` is on side `true`, `t` on
  side `false`, both sides have at most `B` vertices and the cut has at most `K` edges;
* `mbv_lang_iff`: `MBLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ mbv_vres w y`;
* `mb_in_np`: `MBLang ∈ NP`, via `mbv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.MinCutB

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.MaxCut

/-! ## Semantics of the main loop -/

/-- The number of vertices `< m` on side `b`. -/
def mbv_P (y : Str) (b : Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => y.getD i false = b)).card

theorem mbv_P_zero (y : Str) (b : Bool) : mbv_P y b 0 = 0 := by simp [mbv_P]

theorem mbv_P_succ (y : Str) (b : Bool) (m : ℕ) :
    mbv_P y b (m + 1) = mbv_P y b m + if y.getD m false = b then 1 else 0 := by
  unfold mbv_P
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem mbv_P_mono (y : Str) (b : Bool) {m m' : ℕ} (h : m ≤ m') : mbv_P y b m ≤ mbv_P y b m' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

theorem mbv_go_eq (K B s t : ℕ) (L : List (List SatSym)) (y : Str) :
    ∀ (n m c : ℕ), L.length - m = n → m ≤ L.length → mbv_P y true m ≤ B →
    mbv_P y false m ≤ B →
    (mbv_go K (L.drop m) (y.drop m) ((List.range m).map (fun i => y.getD i false)).reverse c
      (s + 1 - m) (t + 1 - m) (B - mbv_P y true m) (B - mbv_P y false m) = true ↔
    ((∀ i, m ≤ i → i < L.length → (i = s → y.getD i false = true) ∧
        (i = t → y.getD i false = false)) ∧
      s < L.length ∧ t < L.length ∧ mbv_P y true L.length ≤ B ∧ mbv_P y false L.length ≤ B ∧
      c + ∑ i ∈ Finset.Ico m L.length, rowCut L (fun i => y.getD i false) i ≤ K))
  | 0, m, c, h, hm, hP, hQ => by
    obtain rfl : m = L.length := by omega
    rw [List.drop_eq_nil_of_le (by omega), Finset.Ico_self]
    simp only [mbv_go, Finset.sum_empty, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i h h' => by omega, by omega, by omega, hP, hQ, by omega⟩
    · rintro ⟨-, h1, h2, -, -, h3⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  | n + 1, m, c, h, hm', hP, hQ => by
    have hm : m < L.length := by omega
    have e : ∀ b, y.getD m false = b → b :: ((List.range m).map (fun i => y.getD i false)).reverse =
        ((List.range (m + 1)).map (fun i => y.getD i false)).reverse := by
      intro b hb
      subst hb
      rw [List.range_succ, List.map_append, List.reverse_append]; rfl
    have hPs := mbv_P_succ y true m
    have hQs := mbv_P_succ y false m
    have hPm := mbv_P_mono y true (show m + 1 ≤ L.length by omega)
    have hQm := mbv_P_mono y false (show m + 1 ≤ L.length by omega)
    rw [List.drop_eq_getElem_cons hm, mbv_go, List.reverse_reverse, mcv_headD_drop,
      List.tail_drop, Finset.sum_eq_sum_Ico_succ_bot hm]
    have hc := mcv_rowCnt_cut L (fun i => y.getD i false) m hm
    cases hb : y.getD m false
    · simp only [hb] at hc hPs hQs
      simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero] at hPs hQs ⊢
      rw [hc, e false hb]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases hq : mbv_P y false m + 1 ≤ B
      · have ih := mbv_go_eq K B s t L y n (m + 1) (c + rowCut L (fun i => y.getD i false) m)
          (by omega) (by omega) (by omega) (by omega)
        rw [hPs, hQs, ← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub] at ih
        rw [ih]
        constructor
        · rintro ⟨h1, hA, hs, ht, hPn, hQn, hcs⟩
          refine ⟨fun i hi1 hi2 => ?_, hs, ht, hPn, hQn, by omega⟩
          rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
          · refine ⟨fun his => absurd (Or.inl (by omega)) h1, fun _ => hb⟩
          · exact hA i hlt hi2
        · rintro ⟨hA, hs, ht, hPn, hQn, hcs⟩
          refine ⟨?_, fun i hi1 hi2 => hA i (by omega) hi2, hs, ht, hPn, hQn, by omega⟩
          rintro (h1 | h1)
          · have := (hA m le_rfl hm).1 (by omega)
            rw [hb] at this; exact absurd this (by decide)
          · omega
      · constructor
        · rintro ⟨h1, -⟩; exact absurd (Or.inr (by omega)) h1
        · rintro ⟨-, -, -, -, hQn, -⟩; omega
    · simp only [hb] at hc hPs hQs
      simp only [if_false, reduceCtorEq, if_true, Nat.add_zero] at hPs hQs ⊢
      rw [hc, e true hb]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases hp : mbv_P y true m + 1 ≤ B
      · have ih := mbv_go_eq K B s t L y n (m + 1) (c + rowCut L (fun i => y.getD i false) m)
          (by omega) (by omega) (by omega) (by omega)
        rw [hPs, hQs, ← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub] at ih
        rw [ih]
        constructor
        · rintro ⟨h1, hA, hs, ht, hPn, hQn, hcs⟩
          refine ⟨fun i hi1 hi2 => ?_, hs, ht, hPn, hQn, by omega⟩
          rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
          · refine ⟨fun _ => hb, fun hit => absurd (Or.inl (by omega)) h1⟩
          · exact hA i hlt hi2
        · rintro ⟨hA, hs, ht, hPn, hQn, hcs⟩
          refine ⟨?_, fun i hi1 hi2 => hA i (by omega) hi2, hs, ht, hPn, hQn, by omega⟩
          rintro (h1 | h1)
          · have := (hA m le_rfl hm).2 (by omega)
            rw [hb] at this; exact absurd this (by decide)
          · omega
      · constructor
        · rintro ⟨h1, -⟩; exact absurd (Or.inr (by omega)) h1
        · rintro ⟨-, -, -, hPn, -, -⟩; omega

/-! ## Short certificates -/

theorem mbv_lang_iff (w : List SatSym) :
    MBLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ mbv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold MBLang mbv_vres
  rcases hcw : clauses w with _ | ⟨kr, _ | ⟨br, _ | ⟨sr, _ | ⟨tr, rows⟩⟩⟩⟩
  · simp [mbv_vc]
  · simp [mbv_vc]
  · simp [mbv_vc]
  · simp [mbv_vc]
  rw [hcw] at hcl
  simp only [List.length_cons] at hcl
  have key := fun y => mbv_go_eq kr.length br.length sr.length tr.length rows y _ 0 0 rfl
    (Nat.zero_le _) (by rw [mbv_P_zero]; omega) (by rw [mbv_P_zero]; omega)
  simp only [List.drop_zero, List.range_zero, List.map_nil, List.reverse_nil, Nat.sub_zero,
    mbv_P_zero, Nat.zero_add, ← Finset.range_eq_Ico] at key
  simp only [mbv_vc]
  constructor
  · rintro ⟨hs, ht, side, h1, h2, h3, h4, h5⟩
    have hS : ∀ i < rows.length, ((List.range rows.length).map side).getD i false = side i :=
      fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    refine ⟨(List.range rows.length).map side, ?_, (key _).2 ⟨fun i _ hi => ?_, hs, ht, ?_, ?_, ?_⟩⟩
    · simp only [List.length_map, List.length_range]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    · rw [hS i hi]
      exact ⟨fun e => e ▸ h1, fun e => e ▸ h2⟩
    · unfold mbv_P
      refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i hi => ?_)) h3
      rw [hS i (Finset.mem_range.1 hi)]
    · unfold mbv_P
      refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i hi => ?_)) h4
      rw [hS i (Finset.mem_range.1 hi)]
    · rw [← cutVal, mcv_cutVal_congr rows _ side hS]
      exact h5
  · rintro ⟨y, -, h⟩
    obtain ⟨hA, hs, ht, hP, hQ, hc⟩ := (key y).1 h
    exact ⟨hs, ht, fun i => y.getD i false, (hA _ (Nat.zero_le _) hs).1 rfl,
      (hA _ (Nat.zero_le _) ht).2 rfl, hP, hQ, hc⟩

/-! ## Transfer to the official class -/

/-- **MINIMUM CUT INTO BOUNDED SETS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem mb_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MBLang := by
  classical
  have hrun := fun z => ((mbv_exec_ver z).mono (mbv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg mbv_ver) (tb 8 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg mbv_ver, 8, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => mbv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => mbv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [mbv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.MinCutB
