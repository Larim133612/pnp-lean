import Pnp.Karp.MTspVerC

/-!
# TRAVELING SALESMAN with the triangle inequality (unary) ∈ NP (official definition)

The checking relation is `mtv_vres w y = true` (`Pnp/Karp/MTspVerC.lean`): with
`clauses w = Bd :: M` and `n = |M|`, the certificate `y` is read as `n` blocks of `n` bits (the
tour, as for TRAVELING SALESMAN, `Pnp/Karp/TspNP.lean`); the verifier checks `n ≥ 3`, the
triangle inequality deterministically (`mtv_triB`, `Pnp/Karp/MTspVerA.lean`), that the blocks
form a permutation, and that the sum of the lengths of the extracted chunks (the unary
distances `ud`) is at most `|Bd|`.

* `mtv_vres_iff`: this characterization of `mtv_vres`;
* `mtspLang_iff`: `MTSPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ mtv_vres w y`;
* `mtsp_in_np`: `MTSPLang ∈ NP`.
-/

namespace Pnp.Karp.MTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Tsp

/-! ## The main loop -/

/-- The length of the chunk extracted at step `i` (the last step `m` wraps to `Z`). -/
def mtv_stW (rows : List (List SatSym)) (n : ℕ) (y Z : Str) (m i : ℕ) : ℕ :=
  (tv_goE (if i = m then hv_tk n Z else hv_B n y (i + 1)) rows (hv_B n y i)).length

theorem mtv_mainF_iff (rows : List (List SatSym)) (n : ℕ) (y Z : Str) (B : ℕ) :
    ∀ (k j A : ℕ),
    mtv_mainF rows n Z B k (y.drop ((j + 1) * n)) (hv_B n y j) (hv_Sacc n y j) A = true ↔
      (∀ i, j ≤ i → i ≤ j + k → hv_permOk (hv_B n y i) (hv_Sacc n y i) = true) ∧
        A + 2 * ∑ t ∈ Finset.range (k + 1), mtv_stW rows n y Z (j + k) (j + t) ≤ 2 * B
  | 0, j, A => by
    rw [mtv_mainF, Bool.and_eq_true, decide_eq_true_iff]
    simp only [Nat.zero_add, Finset.sum_range_one, mtv_stW, add_zero, if_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi1 hi2 => ?_, h2⟩
      obtain rfl : i = j := by omega
      exact h1
    · rintro ⟨h1, h2⟩
      exact ⟨h1 j le_rfl (by omega), h2⟩
  | k + 1, j, A => by
    have ih := mtv_mainF_iff rows n y Z B k (j + 1)
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
    rw [mtv_mainF, e1, e2, e3, Bool.and_eq_true, ih]
    have es : ∑ t ∈ Finset.range (k + 1 + 1), mtv_stW rows n y Z (j + (k + 1)) (j + t) =
        (∑ t ∈ Finset.range (k + 1), mtv_stW rows n y Z (j + 1 + k) (j + 1 + t)) +
          (tv_goE (hv_B n y (j + 1)) rows (hv_B n y j)).length := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [show j + 1 + k = j + (k + 1) by omega, show j + 1 + t = j + (t + 1) by omega]
      · simp only [mtv_stW, add_zero, if_neg (show j ≠ j + (k + 1) by omega)]
    rw [es]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i hi1 hi2 => ?_, by omega⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact h1
      · exact h2 i (by omega) (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨h1 j le_rfl (by omega), fun i hi1 hi2 => h1 i (by omega) (by omega), by omega⟩

theorem mtv_vres_aux (M : List (List SatSym)) (B : ℕ) (y : Str) (hn : 3 ≤ M.length) :
    mtv_mainF M M.length (hv_tk M.length y) B (M.length - 1) (y.drop M.length)
      (hv_tk M.length y) (List.replicate M.length false) 0 = true ↔
    ((∀ i < M.length, hv_permOk (hv_B M.length y i) (hv_Sacc M.length y i) = true) ∧
      ∑ i ∈ Finset.range M.length,
        (tv_goE (hv_B M.length y ((i + 1) % M.length)) M (hv_B M.length y i)).length ≤ B) := by
  set n := M.length
  have h := mtv_mainF_iff M n y (hv_tk n y) B (n - 1) 0 0
  have e0 : hv_B n y 0 = hv_tk n y := by simp [hv_B]
  have eS : hv_Sacc n y 0 = List.replicate n false := rfl
  rw [e0, eS, show (0 + 1) * n = n by ring] at h
  rw [h, show n - 1 + 1 = n by omega]
  simp only [Nat.zero_add]
  have esum : ∑ t ∈ Finset.range n, mtv_stW M n y (hv_tk n y) (n - 1) t =
      ∑ i ∈ Finset.range n, (tv_goE (hv_B n y ((i + 1) % n)) M (hv_B n y i)).length := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht : t < n := Finset.mem_range.1 ht
    simp only [mtv_stW]
    by_cases hl : t = n - 1
    · rw [if_pos hl, hv_tk_tk, ← e0,
        show (t + 1) % n = 0 by rw [show t + 1 = n by omega, Nat.mod_self]]
    · rw [if_neg hl, Nat.mod_eq_of_lt (by omega)]
  rw [esum]
  constructor
  · rintro ⟨H, hs⟩; exact ⟨fun i hi => H i (by omega) (by omega), by omega⟩
  · rintro ⟨H, hs⟩; exact ⟨fun i _ hi => H i (by omega), by omega⟩

theorem mtv_vres_iff (w : List SatSym) (y : Str) :
    mtv_vres w y = true ↔ ∃ Bd M, clauses w = Bd :: M ∧ 3 ≤ M.length ∧
      mtv_triB M M.length = true ∧
      (∀ i < M.length, hv_permOk (hv_B M.length y i) (hv_Sacc M.length y i) = true) ∧
      ∑ i ∈ Finset.range M.length,
        (tv_goE (hv_B M.length y ((i + 1) % M.length)) M (hv_B M.length y i)).length ≤
          Bd.length := by
  unfold mtv_vres
  rcases hcw : clauses w with _ | ⟨Bd, M⟩
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_iff, List.cons.injEq, exists_and_left,
      exists_eq_left', and_assoc]
    constructor
    · rintro ⟨hn, ht, h⟩
      exact ⟨hn, ht, (mtv_vres_aux M Bd.length y hn).1 h⟩
    · rintro ⟨hn, ht, h⟩
      exact ⟨hn, ht, (mtv_vres_aux M Bd.length y hn).2 h⟩

theorem mtv_vres_cons (w : List SatSym) (y : Str) (Bd : List SatSym) (M : List (List SatSym))
    (hw : clauses w = Bd :: M) :
    mtv_vres w y = true ↔ 3 ≤ M.length ∧ mtv_triB M M.length = true ∧
      (∀ i < M.length, hv_permOk (hv_B M.length y i) (hv_Sacc M.length y i) = true) ∧
      ∑ i ∈ Finset.range M.length,
        (tv_goE (hv_B M.length y ((i + 1) % M.length)) M (hv_B M.length y i)).length ≤
          Bd.length := by
  rw [mtv_vres_iff]
  constructor
  · rintro ⟨Bd', M', he, h⟩
    rw [hw, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h; exact ⟨Bd, M, hw, h⟩

/-! ## Short certificates -/

theorem mtspLang_iff (w : List SatSym) :
    MTSPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ mtv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold MTSPLang
  rcases hw : clauses w with _ | ⟨Bd, M⟩
  · simp [mtv_vres, hw]
  simp only [mtv_vres_cons w _ Bd M hw]
  rw [hw] at hcl
  simp only [List.length_cons] at hcl
  simp only [mtv_triB_iff]
  set n := M.length
  constructor
  · rintro ⟨hn, htri, σ, hp, hcost⟩
    have hlen : σ.length = n := by simpa using hp.length_eq
    have hnd : σ.Nodup := hp.nodup_iff.mpr List.nodup_range
    set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
    have hsg : ∀ i < n, sg i < n := fun i hi => by
      have hm : σ.getD i 0 ∈ σ := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact List.mem_range.1 (hp.subset hm)
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
        List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
      exact (hnd.getElem_inj_iff).1 h
    set y : Str := (List.range (n * n)).map fun p => decide (sg (p / n) = p % n) with hy
    have hB : ∀ i < n, ∀ v, (hv_B n y i).getD v false = decide (v = sg i) := by
      intro i hi v
      rw [hv_B_bit]
      by_cases hv : v < n
      · have hp' : i * n + v < n * n := by nlinarith
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
          Option.map_some, Option.getD_some]
        have hn0 : 0 < n := by omega
        rw [show (i * n + v) / n = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
            show (i * n + v) % n = v by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
        simp [hv, eq_comm]
      · have := hsg i hi
        simp only [hv, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    refine ⟨y, ?_, hn, htri, fun i hi => ?_, ?_⟩
    · simp only [y, List.length_map, List.length_range]
      have : n * n ≤ w.length * w.length := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    · rw [hv_permOk_iff]
      refine ⟨sg i, hB i hi, ?_⟩
      rcases h : (hv_Sacc n y i).getD (sg i) false
      · rfl
      · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n y i (sg i)).1 h
        rw [hB i' (by omega), decide_eq_true_iff] at h'
        have := hinj i hi i' (by omega) h'
        omega
    · refine le_trans (le_of_eq ?_) hcost
      unfold mCost
      rw [hlen, tv_sum_range]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi : i < n := Finset.mem_range.1 hi
      have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      rw [tv_goE_hot _ (sg ((i + 1) % n)) (hB _ hj) M _ (sg i) (hB i hi)]
      rfl
  · rintro ⟨y, -, hn, htri, H, hsum⟩
    have hex : ∀ i, i < n → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
        (hv_Sacc n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi)
    choose! sg hsg1 hsg2 using hex
    have hlt : ∀ i < n, sg i < n := by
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
      have hb : (hv_B n y j).getD (sg i) false = true := by rw [hsg1 j hj, h]; simp
      have := (hv_Sacc_bit n y i (sg i)).2 ⟨j, hij, hb⟩
      rw [hsg2 i hi] at this
      exact absurd this (by simp)
    refine ⟨hn, htri, (List.range n).map sg, ?_, ?_⟩
    · have hnd : ((List.range n).map sg).Nodup :=
        List.Nodup.map_on (fun a ha b hb h => hinj a (List.mem_range.1 ha) b
          (List.mem_range.1 hb) h) List.nodup_range
      have hsub : (List.range n).map sg ⊆ List.range n := by
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simpa using hlt a ha
      exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)
    · refine le_trans (le_of_eq ?_) hsum
      unfold mCost
      rw [List.length_map, List.length_range, tv_sum_range]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi : i < n := Finset.mem_range.1 hi
      have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_map, List.getElem_range]
      rw [tv_goE_hot _ (sg ((i + 1) % n)) (hsg1 _ hj) M _ (sg i) (hsg1 i hi)]
      rfl

/-! ## Transfer to the official class -/

/-- **TRAVELING SALESMAN with the triangle inequality (unary) ∈ NP** for the official class
`NP` (`Millennium.InNondeterministicPolynomialTime`). -/
theorem mtsp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MTSPLang := by
  classical
  have hrun := fun z => ((mtv_exec_ver z).mono (mtv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg mtv_ver) (tb 14 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg mtv_ver, 14, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => mtv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => mtv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [mtspLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.MTsp
