import Pnp.Karp.LongestVerA
import Pnp.Karp.HamNP

/-!
# LONGEST CIRCUIT ∈ NP (official definition)

The checking relation is `lcv_vres w y = true` (`Pnp/Karp/LongestVerA.lean`): for rows
`kr :: M` (`m = |M|`), the certificate is `y = true^L ++ false :: y'`; the verifier checks
`3 ≤ L`, `|kr| ≤ L`, and that the blocks `B_i = hv_B m y' i` (`i < L`) are one-hot at distinct
positions and cyclically joined by edges of `M`.

* `lcv_vres_iff`: this characterization;
* `lcLang_iff`: `LCLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ lcv_vres w y`;
* `lc_in_np`: `LCLang ∈ NP`.
-/

namespace Pnp.Karp.Longest

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem lcv_lead_rep : ∀ (L : ℕ) (y : Str), lcv_lead (List.replicate L true ++ false :: y) = L
  | 0, y => rfl
  | L + 1, y => by simp [List.replicate_succ, lcv_lead, lcv_lead_rep L y]

theorem lcv_rest_rep : ∀ (L : ℕ) (y : Str), lcv_rest (List.replicate L true ++ false :: y) = y
  | 0, y => rfl
  | L + 1, y => by simp [List.replicate_succ, lcv_rest, lcv_rest_rep L y]

theorem lcv_vres_iff (w : List SatSym) (y : Str) (kr : List SatSym) (M : List (List SatSym))
    (hw : clauses w = kr :: M) :
    lcv_vres w y = true ↔ 3 ≤ lcv_lead y ∧ kr.length ≤ lcv_lead y ∧ ∀ i < lcv_lead y,
      hv_permOk (hv_B M.length (lcv_rest y) i) (hv_Sacc M.length (lcv_rest y) i) = true ∧
      hv_edgeB M (hv_B M.length (lcv_rest y) i)
        (hv_B M.length (lcv_rest y) ((i + 1) % lcv_lead y)) = true := by
  unfold lcv_vres
  rw [hw]
  simp only [lcv_res]
  set n := lcv_lead y
  set m := M.length
  set y' := lcv_rest y
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, and_assoc]
  refine and_congr_right fun hn => and_congr_right fun _ => ?_
  have h := hv_mainF_iff M m y' (hv_tk m y') (n - 1) 0
  have e0 : hv_B m y' 0 = hv_tk m y' := by simp [hv_B]
  have eS : hv_Sacc m y' 0 = List.replicate m false := rfl
  rw [e0, eS, show (0 + 1) * m = m by ring, hv_tk_tk] at h
  rw [h]
  constructor
  · intro H i hi
    have := H i (by omega) (by omega)
    refine ⟨by simpa [e0] using this.1, ?_⟩
    by_cases hl : i = n - 1
    · rw [if_pos (by omega)] at this
      rw [show (i + 1) % n = 0 by rw [show i + 1 = n by omega, Nat.mod_self], e0]
      simpa [e0] using this.2
    · rw [if_neg (by omega)] at this
      rw [Nat.mod_eq_of_lt (by omega)]
      simpa [e0] using this.2
  · intro H i _ hi
    have := H i (by omega)
    refine ⟨by simpa [e0] using this.1, ?_⟩
    by_cases hl : i = n - 1
    · rw [if_pos (by omega)]
      rw [show (i + 1) % n = 0 by rw [show i + 1 = n by omega, Nat.mod_self], e0] at this
      simpa [e0] using this.2
    · rw [if_neg (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)] at this
      simpa [e0] using this.2

/-! ## Short certificates -/

theorem lcLang_iff (w : List SatSym) :
    LCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ lcv_vres w y = true := by
  have hcl := length_clauses_le w
  rcases hw : clauses w with _ | ⟨kr, M⟩
  · simp only [LCLang, hw, false_iff, not_exists, not_and]
    intro y _
    simp [lcv_vres, hw, lcv_res]
  simp only [LCLang, hw]
  simp only [lcv_vres_iff w _ kr M hw]
  rw [hw] at hcl
  simp only [List.length_cons] at hcl
  set m := M.length
  constructor
  · rintro ⟨σ, hnd, hlt, h3, hk, hadj⟩
    set n := σ.length with hn
    have hnm : n ≤ m := by
      have hsub : σ ⊆ List.range m := fun x hx => List.mem_range.2 (hlt x hx)
      simpa using (List.subperm_of_subset hnd hsub).length_le
    set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
    have hsg : ∀ i < n, sg i < m := fun i hi => by
      have hm : σ.getD i 0 ∈ σ := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact hlt _ hm
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
        List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
      exact (hnd.getElem_inj_iff).1 h
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hsg 0 (by omega))
    set y' : Str := (List.range (n * m)).map fun p => decide (sg (p / m) = p % m) with hy
    have hB : ∀ i < n, ∀ v, (hv_B m y' i).getD v false = decide (v = sg i) := by
      intro i hi v
      rw [hv_B_bit]
      by_cases hv : v < m
      · have hp' : i * m + v < n * m := by
          have : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        simp only [y', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
          Option.map_some, Option.getD_some]
        rw [show (i * m + v) / m = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hv]; simp,
            show (i * m + v) % m = v by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
        simp [hv, eq_comm]
      · have := hsg i hi
        simp only [hv, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    refine ⟨List.replicate n true ++ false :: y', ?_, ?_⟩
    · simp only [y', List.length_append, List.length_replicate, List.length_cons,
        List.length_map, List.length_range]
      have : n * m ≤ m * m := Nat.mul_le_mul_right _ hnm
      nlinarith
    rw [lcv_lead_rep, lcv_rest_rep]
    refine ⟨h3, hk, fun i hi => ⟨?_, ?_⟩⟩
    · rw [hv_permOk_iff]
      refine ⟨sg i, hB i hi, ?_⟩
      rcases h : (hv_Sacc m y' i).getD (sg i) false
      · rfl
      · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit m y' i (sg i)).1 h
        rw [hB i' (by omega), decide_eq_true_iff] at h'
        have := hinj i hi i' (by omega) h'
        omega
    · rw [hv_edgeB_iff]
      have ha := hadj i (by omega)
      have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      rcases ha with ha | ha
      · exact ⟨sg i, sg ((i + 1) % n), ha, Or.inl ⟨by rw [hB i hi]; simp,
          by rw [hB _ hj]; simp⟩⟩
      · exact ⟨sg ((i + 1) % n), sg i, ha, Or.inr ⟨by rw [hB _ hj]; simp,
          by rw [hB i hi]; simp⟩⟩
  · rintro ⟨y, -, hn, hk, H⟩
    set n := lcv_lead y
    set y' := lcv_rest y
    have hex : ∀ i, i < n → ∃ u, (∀ v, (hv_B m y' i).getD v false = decide (v = u)) ∧
        (hv_Sacc m y' i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi).1
    choose! sg hsg1 hsg2 using hex
    have hlt : ∀ i < n, sg i < m := by
      intro i hi
      have := hsg1 i hi (sg i)
      rw [hv_B_bit] at this
      simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      by_contra hne
      wlog hij : j < i generalizing i j
      · exact this j hj i hi h.symm (Ne.symm hne) (by omega)
      have hb : (hv_B m y' j).getD (sg i) false = true := by rw [hsg1 j hj, h]; simp
      have := (hv_Sacc_bit m y' i (sg i)).2 ⟨j, hij, hb⟩
      rw [hsg2 i hi] at this
      exact absurd this (by simp)
    have hbit : ∀ i < n, ∀ v, (hv_B m y' i).getD v false = true ↔ v = sg i := by
      intro i hi v; rw [hsg1 i hi]; simp
    refine ⟨(List.range n).map sg, ?_, ?_, by simpa using hn, by simpa using hk, ?_⟩
    · exact List.Nodup.map_on (fun a ha b hb h => hinj a (List.mem_range.1 ha) b
        (List.mem_range.1 hb) h) List.nodup_range
    · intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact hlt a ha
    · intro i hi
      simp only [List.length_map, List.length_range] at hi ⊢
      have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨u, v, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hv_edgeB_iff _ _ _).1 (H i hi).2
      · rw [hbit i hi] at h1; rw [hbit _ hj] at h2
        subst h1 h2
        exact Or.inl he
      · rw [hbit _ hj] at h1; rw [hbit i hi] at h2
        subst h1 h2
        exact Or.inr he

/-! ## Transfer to the official class -/

/-- **LONGEST CIRCUIT ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem lc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      LCLang := by
  classical
  have hrun := fun z => ((lcv_exec_ver z).mono (lcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg lcv_ver) (tb 11 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg lcv_ver, 11, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => lcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => lcv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [lcLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.Longest
