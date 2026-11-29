import Pnp.Karp.PreSchedVerE
import Pnp.Karp.POKnapNP

/-!
# PREEMPTIVE SCHEDULING ∈ NP (official definition)

The checking relation is `psv_vres w y = true` (`Pnp/Karp/PreSchedVerA.lean` …
`PreSchedVerE.lean`): `y` lists `D` passes of `N` bits, bit `s * N + j` puts task `j` into
slot `s`.

* `psv_lang_iff`: `PSLang w ↔ ∃ y, |y| ≤ |w|² ∧ psv_vres w y`;
* `ps_in_np`: `PSLang ∈ NP`.
-/

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

theorem psv_pairs_length : ∀ L : List (List SatSym), (psv_pairs L).length = L.length / 2
  | [] => rfl
  | [_] => by simp [psv_pairs]
  | a :: b :: l => by
    have := psv_pairs_length l; simp only [psv_pairs, List.length_cons] at this ⊢; omega

theorem psv_pairs_getD : ∀ (L : List (List SatSym)) (j : ℕ), j < (psv_pairs L).length →
    (psv_pairs L).getD j ([], []) = (L.getD (2 * j) [], L.getD (2 * j + 1) [])
  | [], j, h => by simp [psv_pairs] at h
  | [_], j, h => by simp [psv_pairs] at h
  | a :: b :: l, 0, _ => by simp [psv_pairs]
  | a :: b :: l, j + 1, h => by
    simp only [psv_pairs, List.length_cons] at h
    have := psv_pairs_getD l j (by omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [psv_pairs, List.getD_cons_succ, this]

theorem psv_dv_getD (T : List (List SatSym × List SatSym)) (y : Str) (s i : ℕ) :
    (psv_dv (psv_cur T y s)).getD i true = true ↔
      (i < T.length → psv_lj T i ≤ psv_g y T.length s i) := by
  unfold psv_dv psv_cur
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < T.length
  · simp [hi]; omega
  · simp [hi]

theorem psv_g_mono (y : Str) (N j : ℕ) {s s' : ℕ} (h : s ≤ s') : psv_g y N s j ≤ psv_g y N s' j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

theorem psv_cnt_drop (y : Str) (a N : ℕ) :
    psv_cnt (y.drop a) N = ((List.range N).filter fun j => y.getD (a + j) false).length := by
  unfold psv_cnt; simp only [psv_drop_getD]

open Classical in
theorem psv_lang_iff (w : List SatSym) :
    PSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ psv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold PSLang psv_vres
  rcases hc : clauses w with _ | ⟨mv, _ | ⟨dv, rest⟩⟩
  · simp
  · simp
  · rw [hc] at hcl
    simp only [List.length_cons] at hcl
    have hdvw : dv.length ≤ w.length := pkv_row_le w [mv, dv] (fun r hr => by
      rw [hc]; simp at hr ⊢; tauto) 1
    simp only [psv_vres_iff']
    set T := psv_pairs rest with hT
    set N := T.length with hNdef
    set D := dv.length
    have hN : rest.length / 2 = N := by rw [hNdef, hT, psv_pairs_length]
    have hlj : ∀ j < N, (rest.getD (2 * j + 1) []).length = psv_lj T j := by
      intro j hj; unfold psv_lj; rw [hT, psv_pairs_getD rest j (by rw [← hT]; omega)]
    have hpr : ∀ j < N, (T.getD j ([], [])).1 = rest.getD (2 * j) [] := by
      intro j hj; rw [hT, psv_pairs_getD rest j (by rw [← hT]; omega)]
    rw [hN]
    constructor
    · rintro ⟨S, hS1, hS2, hS3⟩
      let y : Str := (List.range (D * N)).map (fun t => decide (t / N ∈ S (t % N)))
      have hy : ∀ s j, j < N → (y.getD (s * N + j) false = true ↔ s < D ∧ s ∈ S j) := by
        intro s j hj
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
        have e1 : (s * N + j) % N = j := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        have e2 : (s * N + j) / N = s := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj]; simp
        by_cases hs : s * N + j < D * N
        · have hsD : s < D := by
            by_contra hh; push_neg at hh
            have := Nat.mul_le_mul_right N hh; omega
          simp [hs, e1, e2, hsD]
        · have hsD : ¬ s < D := by
            intro hh; apply hs
            have := Nat.mul_le_mul_right N (show s + 1 ≤ D by omega)
            rw [Nat.succ_mul] at this; omega
          simp [hs, hsD]
      have hg : ∀ s ≤ D, ∀ j < N, psv_g y N s j = ((Finset.range s).filter (· ∈ S j)).card := by
        intro s hs j hj
        unfold psv_g
        congr 1
        refine Finset.filter_congr (fun s' hs' => ?_)
        rw [hy s' j hj]
        simp only [Finset.mem_range] at hs'
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      have hSD : ∀ j < N, (Finset.range D).filter (· ∈ S j) = S j := by
        intro j hj; ext s
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨(hS1 j hj).1 s h, h⟩⟩
      refine ⟨y, ?_, ⟨fun s hs => ⟨fun j hj hb => ?_, ?_⟩, fun j hj => ?_⟩⟩
      · simp only [y, List.length_map, List.length_range]
        have : N ≤ w.length := by omega
        rw [pow_two]; exact Nat.mul_le_mul hdvw this
      · have hsj := ((hy s j hj).1 hb).2
        refine ⟨?_, ?_⟩
        · rw [hg s hs.le j hj, ← hlj j hj, ← (hS1 j hj).2]
          have : (Finset.range s).filter (· ∈ S j) ⊂ S j := by
            refine Finset.ssubset_iff_of_subset (fun x hx => (Finset.mem_filter.1 hx).2) |>.2
              ⟨s, hsj, by simp⟩
          have := Finset.card_lt_card this
          omega
        · rw [psv_cl_iff]
          intro i hi
          rw [psv_dv_getD]
          intro hiN
          rw [hg s hs.le i hiN, ← hlj i hiN, ← (hS1 i hiN).2]
          refine Finset.card_le_card (fun a ha => ?_)
          have hpos : ent rest (2 * j) i = pos := by unfold ent; rw [← hpr j hj]; exact hi
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨hS3 j hj i hiN hpos a ha s hsj, ha⟩
      · rw [psv_cnt_drop]
        refine le_trans (le_of_eq ?_) (hS2 s)
        congr 1
        refine List.filter_congr (fun j hj => ?_)
        simp only [List.mem_range] at hj
        rw [Bool.eq_iff_iff, hy s j hj]
        simp [hs]
      · rw [hg D le_rfl j hj, hSD j hj, (hS1 j hj).2, hlj j hj]
    · rintro ⟨y, -, hP, hfin⟩
      have hle : ∀ j < N, ∀ s ≤ D, psv_g y N s j ≤ psv_lj T j := by
        intro j hj s
        induction s with
        | zero => intro _; simp [psv_g]
        | succ s ih =>
          intro hs
          rw [psv_g_succ]
          have := ih (by omega)
          split_ifs with hb
          · have := ((hP s (by omega)).1 j hj hb).1
            rw [← hNdef] at this; omega
          · omega
      refine ⟨fun j => (Finset.range D).filter fun s => y.getD (s * N + j) false = true,
        fun j hj => ⟨fun s hs => by simpa using (Finset.mem_filter.1 hs).1, ?_⟩,
        fun s => ?_, ?_⟩
      · rw [hlj j hj]
        exact le_antisymm (hle j hj D le_rfl) (hfin j hj)
      · by_cases hs : s < D
        · have := (hP s hs).2
          rw [psv_cnt_drop] at this
          refine le_trans (le_of_eq ?_) this
          congr 1
          refine List.filter_congr (fun j _ => ?_)
          simp [hs, hNdef]
        · have : ((List.range N).filter fun j =>
              decide (s ∈ (Finset.range D).filter fun s => y.getD (s * N + j) false = true)) = [] := by
            rw [List.filter_eq_nil_iff]; intro j _; simp [hs]
          rw [this]; simp
      · intro j hj i hi hpos a ha b hb
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        have hcl := ((hP b hb.1).1 j hj hb.2).2
        rw [psv_cl_iff] at hcl
        have h1 := hcl i (by rw [hpr j hj]; exact hpos)
        rw [psv_dv_getD] at h1
        have h2 := h1 hi
        rw [← hNdef] at h2
        by_contra hab; push_neg at hab
        have h3 := psv_g_mono y N i hab
        have h4 := psv_g_succ y N a i
        rw [if_pos ha.2] at h4
        have h5 := psv_g_mono y N i (show a + 1 ≤ D by omega)
        have h6 := hle i hi D le_rfl
        omega

/-! ## Transfer to the official class -/

/-- **PREEMPTIVE SCHEDULING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem ps_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      PSLang := by
  classical
  have hrun := fun z => ((psv_exec_ver z).mono (psv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg psv_ver) (tb 10 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg psv_ver, 10, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => psv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => psv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [psv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.PreSched
