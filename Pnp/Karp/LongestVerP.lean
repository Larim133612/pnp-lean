import Pnp.Karp.LongestVerPB

/-!
# LONGEST PATH ∈ NP (official definition)

The checking relation is `lpv_vres w y = true` (`Pnp/Karp/LongestVerPB.lean`): for the rows
`kr :: sr :: tr :: G` of `w` (`n = |G|`), the certificate `y` is read as a unary number `a`
(`lpv_lead y`, terminated by one bit) followed by the blocks `B_i = hv_B n (lpv_rest y) i` of
`n` bits; the verifier checks `|kr| ≤ a`, that `B_0` has the bit `|sr|`, that the blocks
`B_0, …, B_a` are one-hot at pairwise distinct positions (`hv_permOk` against `hv_Sacc`), that
consecutive blocks are joined by a `pos` entry of `G` (`hv_edgeB`), and that `B_a` has the bit
`|tr|`.

* `lpv_vresR_iff`: this characterization of the verifier's answer;
* `lpLang_iff`: `LPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ lpv_vres w y`;
* `lp_in_np`: `LPLang ∈ NP`, via `lpv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.Longest

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem lpv_mainF_iff (rows : List (List SatSym)) (n t : ℕ) (y : Str) : ∀ (k j : ℕ),
    lpv_mainF rows n t k (y.drop ((j + 1) * n)) (hv_B n y j) (hv_Sacc n y j) = true ↔
      (∀ i, j ≤ i → i ≤ j + k → hv_permOk (hv_B n y i) (hv_Sacc n y i) = true ∧
        (i < j + k → hv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true)) ∧
      (hv_B n y (j + k)).getD t false = true
  | 0, j => by
    rw [lpv_mainF, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi1 hi2 => ?_, h2⟩
      obtain rfl : i = j := by omega
      exact ⟨h1, fun h => by omega⟩
    · rintro ⟨h, h2⟩
      exact ⟨(h j le_rfl (by omega)).1, h2⟩
  | k + 1, j => by
    have ih := lpv_mainF_iff rows n t y k (j + 1)
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
    rw [lpv_mainF, e1, e2, e3, Bool.and_eq_true, Bool.and_eq_true, ih,
      show j + 1 + k = j + (k + 1) by omega]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i hi1 hi2 => ?_, h4⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact ⟨h1, fun _ => h2⟩
      · have := h3 i (by omega) (by omega)
        exact ⟨this.1, fun h => this.2 (by omega)⟩
    · rintro ⟨h, h4⟩
      have h0 := h j le_rfl (by omega)
      refine ⟨⟨h0.1, h0.2 (by omega)⟩, fun i hi1 hi2 => ?_, h4⟩
      have := h i (by omega) (by omega)
      exact ⟨this.1, fun h' => this.2 (by omega)⟩

theorem lpv_vresR_iff (rows : List (List SatSym)) (y : Str) :
    lpv_vresR rows y = true ↔
      (rows.headD []).length ≤ lpv_lead y ∧
      (hv_B rows.tail.tail.tail.length (lpv_rest y) 0).getD (rows.tail.headD []).length false
        = true ∧
      (∀ i ≤ lpv_lead y, hv_permOk (hv_B rows.tail.tail.tail.length (lpv_rest y) i)
          (hv_Sacc rows.tail.tail.tail.length (lpv_rest y) i) = true ∧
        (i < lpv_lead y → hv_edgeB rows.tail.tail.tail
          (hv_B rows.tail.tail.tail.length (lpv_rest y) i)
          (hv_B rows.tail.tail.tail.length (lpv_rest y) (i + 1)) = true)) ∧
      (hv_B rows.tail.tail.tail.length (lpv_rest y) (lpv_lead y)).getD
        (rows.tail.tail.headD []).length false = true := by
  unfold lpv_vresR
  set n := rows.tail.tail.tail.length
  have h := lpv_mainF_iff rows.tail.tail.tail n (rows.tail.tail.headD []).length (lpv_rest y)
    (lpv_lead y) 0
  have e0 : hv_B n (lpv_rest y) 0 = hv_tk n (lpv_rest y) := by simp [hv_B]
  have eS : hv_Sacc n (lpv_rest y) 0 = List.replicate n false := rfl
  rw [e0, eS, show (0 + 1) * n = n by ring, Nat.zero_add] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, h, e0]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, fun i hi => h3 i (Nat.zero_le _) hi, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, fun i _ hi => h3 i hi, h4⟩

theorem lpv_lead_rep : ∀ (a : ℕ) (Z : Str), lpv_lead (List.replicate a true ++ false :: Z) = a
  | 0, Z => rfl
  | a + 1, Z => by simp [List.replicate_succ, lpv_lead, lpv_lead_rep a Z]

theorem lpv_rest_rep : ∀ (a : ℕ) (Z : Str), lpv_rest (List.replicate a true ++ false :: Z) = Z
  | 0, Z => rfl
  | a + 1, Z => by simp [List.replicate_succ, lpv_rest, lpv_rest_rep a Z]

/-! ## Short certificates -/

theorem lpLang_iff (w : List SatSym) :
    LPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ lpv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold lpv_vres
  simp only [lpv_vresR_iff]
  rcases hc : clauses w with _ | ⟨kr, _ | ⟨sr, _ | ⟨tr, M⟩⟩⟩
  -- degenerate instances: no graph vertices, so the first block fails the permutation check
  rotate_left 3
  · simp only [LPLang, hc, List.tail_cons, List.headD_cons]
    rw [hc] at hcl
    simp only [List.length_cons] at hcl
    set n := M.length
    constructor
    · rintro ⟨σ, hnd, hlt, hhd, hlast, hlen, hadj⟩
      set L := σ.length with hL
      set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
      have hsg : ∀ i < L, sg i < n := fun i hi => by
        have hm : σ.getD i 0 ∈ σ := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact hlt _ hm
      have hinj : ∀ i < L, ∀ j < L, sg i = sg j → i = j := by
        intro i hi j hj h
        simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
          List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
        exact (hnd.getElem_inj_iff).1 h
      have hL1 : 1 ≤ L := by omega
      have hn0 : 0 < n := by have := hsg 0 (by omega); omega
      have hLn : L ≤ n := by
        have hsub : σ ⊆ List.range n := fun x hx => List.mem_range.2 (hlt x hx)
        simpa using (List.subperm_of_subset hnd hsub).length_le
      set Bs : Str := (List.range (L * n)).map fun p => decide (sg (p / n) = p % n) with hBs
      have hB : ∀ i < L, ∀ v, (hv_B n Bs i).getD v false = decide (v = sg i) := by
        intro i hi v
        rw [hv_B_bit]
        by_cases hv : v < n
        · have hp' : i * n + v < L * n := by nlinarith
          simp only [Bs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
            Option.map_some, Option.getD_some]
          rw [show (i * n + v) / n = i by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
              show (i * n + v) % n = v by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
          simp [hv, eq_comm]
        · have := hsg i hi
          simp only [hv, decide_false, Bool.false_and]
          symm; simp only [decide_eq_false_iff_not]; omega
      have hs0 : sg 0 = sr.length := by
        rcases σ with _ | ⟨x, σ'⟩
        · simp at hhd
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          simp [sg, hhd]
      have hta : sg (L - 1) = tr.length := by
        rw [List.getLast?_eq_getElem?] at hlast
        show σ.getD (L - 1) 0 = _
        rw [List.getD_eq_getElem?_getD, hL, hlast]; rfl
      refine ⟨List.replicate (L - 1) true ++ false :: Bs, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_cons, Bs,
          List.length_map, List.length_range]
        have h1 : L * n ≤ n * n := Nat.mul_le_mul_right _ hLn
        have h2 : n + 3 ≤ w.length := hcl
        have h3 : L - 1 + (L * n + 1) = L + L * n := by omega
        rw [h3]
        nlinarith
      rw [lpv_lead_rep, lpv_rest_rep]
      refine ⟨by omega, ?_, fun i hi => ⟨?_, fun hi1 => ?_⟩, ?_⟩
      · rw [hB 0 hL1, hs0]; simp
      · rw [hv_permOk_iff]
        refine ⟨sg i, hB i (by omega), ?_⟩
        rcases h : (hv_Sacc n Bs i).getD (sg i) false
        · rfl
        · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n Bs i (sg i)).1 h
          rw [hB i' (by omega), decide_eq_true_iff] at h'
          have := hinj i (by omega) i' (by omega) h'
          omega
      · rw [hv_edgeB_iff]
        have ha := hadj i (by omega)
        rcases ha with ha | ha
        · exact ⟨sg i, sg (i + 1), ha, Or.inl ⟨by rw [hB i (by omega)]; simp,
            by rw [hB _ (by omega)]; simp⟩⟩
        · exact ⟨sg (i + 1), sg i, ha, Or.inr ⟨by rw [hB _ (by omega)]; simp,
            by rw [hB i (by omega)]; simp⟩⟩
      · rw [hB _ (by omega), hta]; simp
    · rintro ⟨y, -, hK, hs, H, ht⟩
      set a := lpv_lead y
      set R0 := lpv_rest y
      have hex : ∀ i, i ≤ a → ∃ u, (∀ v, (hv_B n R0 i).getD v false = decide (v = u)) ∧
          (hv_Sacc n R0 i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi).1
      choose! sg hsg1 hsg2 using hex
      have hlt : ∀ i ≤ a, sg i < n := by
        intro i hi
        have := hsg1 i hi (sg i)
        rw [hv_B_bit] at this
        simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
        exact this.1
      have hinj : ∀ i ≤ a, ∀ j ≤ a, sg i = sg j → i = j := by
        intro i hi j hj h
        by_contra hne
        wlog hij : j < i generalizing i j
        · exact this j hj i hi h.symm (Ne.symm hne) (by omega)
        have hb : (hv_B n R0 j).getD (sg i) false = true := by rw [hsg1 j hj, h]; simp
        have := (hv_Sacc_bit n R0 i (sg i)).2 ⟨j, hij, hb⟩
        rw [hsg2 i hi] at this
        exact absurd this (by simp)
      have hbit : ∀ i ≤ a, ∀ v, (hv_B n R0 i).getD v false = true ↔ v = sg i := by
        intro i hi v; rw [hsg1 i hi]; simp
      refine ⟨(List.range (a + 1)).map sg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.Nodup.map_on (fun x hx z hz h => hinj x (by simpa [Nat.lt_succ_iff] using hx)
          z (by simpa [Nat.lt_succ_iff] using hz) h) List.nodup_range
      · intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact hlt i (by omega)
      · rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.head?_cons, Option.some.injEq]
        exact ((hbit 0 (Nat.zero_le _) _).1 hs).symm
      · rw [List.getLast?_eq_getElem?]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        rw [List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        exact ((hbit a le_rfl _).1 ht).symm
      · simp only [List.length_map, List.length_range]; omega
      · intro i hi
        simp only [List.length_map, List.length_range] at hi ⊢
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getD_eq_getElem _ _ (by simpa using hi)]
        simp only [List.getElem_map, List.getElem_range]
        obtain ⟨u, v, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
          (hv_edgeB_iff _ _ _).1 ((H i (by omega)).2 (by omega))
        · rw [hbit i (by omega)] at h1; rw [hbit _ (by omega)] at h2
          subst h1 h2
          exact Or.inl he
        · rw [hbit _ (by omega)] at h1; rw [hbit i (by omega)] at h2
          subst h1 h2
          exact Or.inr he
  all_goals
    simp only [LPLang, hc, List.tail_nil, List.tail_cons, List.length_nil, false_iff,
      not_exists, not_and]
    intro y _ _ _ H
    have h0 := (H 0 (Nat.zero_le _)).1
    rw [hv_permOk_iff] at h0
    obtain ⟨u, hu, -⟩ := h0
    have := hu u
    simp [hv_B, hv_tk] at this

/-! ## Transfer to the official class -/

/-- **LONGEST PATH ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem lp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      LPLang := by
  classical
  have hrun := fun z => ((lpv_exec_ver z).mono (lpv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg lpv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg lpv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => lpv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => lpv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [lpLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.Longest
