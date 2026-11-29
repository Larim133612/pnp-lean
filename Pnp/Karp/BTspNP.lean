import Pnp.Karp.BTspVerB
import Pnp.Karp.TspNP

/-!
# BOTTLENECK TRAVELING SALESMAN ∈ NP (official definition)

The checking relation is `btv_vres w y = true` (`Pnp/Karp/BTspVerB.lean`): as for TSP
(`Pnp/Karp/TspNP.lean`) the certificate is read as `n` blocks of `n` bits, the verifier checks
`n ≥ 3` and that the blocks are one-hot at distinct positions, and checks for every step
`i → i + 1` (cyclically) that the value of the extracted chunk is at most `bv Bd`.

* `btv_vres_iff`: this characterization of `btv_vres`;
* `btspLang_iff`: `BTSPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ btv_vres w y`;
* `btsp_in_np`: `BTSPLang ∈ NP`.
-/

namespace Pnp.Karp.BTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp

theorem btv_le_iff (e : List SatSym) (B : Str) :
    kv_leF true (tv_acc [] e) B = true ↔ bv e ≤ sv_bval B := by
  rw [kv_le_iff, tv_bval_acc, show sv_bval [] = 0 from rfl, Nat.zero_add]

theorem btv_mainF_iff (rows : List (List SatSym)) (n : ℕ) (y Z B : Str) : ∀ (k j : ℕ),
    btv_mainF rows n Z B k (y.drop ((j + 1) * n)) (hv_B n y j) (hv_Sacc n y j) = true ↔
      (∀ i, j ≤ i → i ≤ j + k → hv_permOk (hv_B n y i) (hv_Sacc n y i) = true) ∧
        ∀ i, j ≤ i → i ≤ j + k → tv_stW rows n y Z (j + k) i ≤ sv_bval B
  | 0, j => by
    rw [btv_mainF, Bool.and_eq_true, btv_le_iff]
    simp only [Nat.add_zero, tv_stW]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
      · obtain rfl : i = j := by omega
        exact h1
      · obtain rfl : i = j := by omega
        rw [if_pos rfl]; exact h2
    · rintro ⟨h1, h2⟩
      have := h2 j le_rfl le_rfl
      rw [if_pos rfl] at this
      exact ⟨h1 j le_rfl le_rfl, this⟩
  | k + 1, j => by
    have ih := btv_mainF_iff rows n y Z B k (j + 1)
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
    rw [btv_mainF, e1, e2, e3, Bool.and_eq_true, Bool.and_eq_true, ih, btv_le_iff]
    rw [show j + 1 + k = j + (k + 1) by omega]
    have es : tv_stW rows n y Z (j + (k + 1)) j = bv (tv_goE (hv_B n y (j + 1)) rows (hv_B n y j)) := by
      simp only [tv_stW, if_neg (show j ≠ j + (k + 1) by omega)]
    constructor
    · rintro ⟨⟨h1, h1'⟩, h2, h3⟩
      refine ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
      · rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · exact h1
        · exact h2 i (by omega) (by omega)
      · rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · rw [es]; exact h1'
        · exact h3 i (by omega) (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1 j le_rfl (by omega), es ▸ h2 j le_rfl (by omega)⟩,
        fun i hi1 hi2 => h1 i (by omega) (by omega), fun i hi1 hi2 => h2 i (by omega) (by omega)⟩

theorem btv_vres_aux (M : List (List SatSym)) (Bd : List SatSym) (y : Str) (hn : 3 ≤ M.length) :
    btv_mainF M M.length (hv_tk M.length y) (sv_bits Bd) (M.length - 1) (y.drop M.length)
      (hv_tk M.length y) (List.replicate M.length false) = true ↔
    ((∀ i < M.length, hv_permOk (hv_B M.length y i) (hv_Sacc M.length y i) = true) ∧
      ∀ i < M.length,
        bv (tv_goE (hv_B M.length y ((i + 1) % M.length)) M (hv_B M.length y i)) ≤ bv Bd) := by
    set n := M.length
    have h := btv_mainF_iff M n y (hv_tk n y) (sv_bits Bd) (n - 1) 0
    have e0 : hv_B n y 0 = hv_tk n y := by simp [hv_B]
    have eS : hv_Sacc n y 0 = List.replicate n false := rfl
    rw [e0, eS, show (0 + 1) * n = n by ring] at h
    rw [h, sv_bval_bits]
    simp only [Nat.zero_add, Nat.zero_le, true_implies]
    have est : ∀ t < n, tv_stW M n y (hv_tk n y) (n - 1) t =
        bv (tv_goE (hv_B n y ((t + 1) % n)) M (hv_B n y t)) := by
      intro t ht
      simp only [tv_stW]
      by_cases hl : t = n - 1
      · rw [if_pos hl, hv_tk_tk, ← e0,
          show (t + 1) % n = 0 by rw [show t + 1 = n by omega, Nat.mod_self]]
      · rw [if_neg hl, Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 i (by omega), fun i hi => (est i hi) ▸ h2 i (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 i (by omega), fun i hi => (est i (by omega)).symm ▸ h2 i (by omega)⟩

theorem btv_vres_iff (w : List SatSym) (y : Str) :
    btv_vres w y = true ↔ ∃ Bd M, clauses w = Bd :: M ∧ 3 ≤ M.length ∧
      (∀ i < M.length, hv_permOk (hv_B M.length y i) (hv_Sacc M.length y i) = true) ∧
      ∀ i < M.length,
        bv (tv_goE (hv_B M.length y ((i + 1) % M.length)) M (hv_B M.length y i)) ≤ bv Bd := by
  unfold btv_vres
  rcases hcw : clauses w with _ | ⟨Bd, M⟩
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_iff]
    rw [and_congr_right fun hn => btv_vres_aux M Bd y hn]
    constructor
    · intro h; exact ⟨Bd, M, rfl, h⟩
    · rintro ⟨Bd', M', he, h⟩
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h

/-! ## Short certificates -/

theorem btspLang_iff (w : List SatSym) :
    BTSPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ btv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold BTSPLang
  simp only [btv_vres_iff]
  constructor
  · rintro ⟨Bd, M, hw, hn, σ, hp, hcost⟩
    rw [hw] at hcl
    simp only [List.length_cons] at hcl
    set n := M.length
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
    refine ⟨y, ?_, Bd, M, hw, hn, fun i hi => ?_, ?_⟩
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
    · intro i hi
      refine le_trans (le_of_eq ?_) (hcost i (by omega))
      have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      rw [tv_goE_hot _ (sg ((i + 1) % n)) (hB _ hj) M _ (sg i) (hB i hi), hlen]
      rfl
  · rintro ⟨y, -, Bd, M, hw, hn, H, hsum⟩
    set n := M.length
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
    refine ⟨Bd, M, hw, hn, (List.range n).map sg, ?_, ?_⟩
    · have hnd : ((List.range n).map sg).Nodup :=
        List.Nodup.map_on (fun a ha b hb h => hinj a (List.mem_range.1 ha) b
          (List.mem_range.1 hb) h) List.nodup_range
      have hsub : (List.range n).map sg ⊆ List.range n := by
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simpa using hlt a ha
      exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)
    · intro i hi
      rw [List.length_map, List.length_range] at hi ⊢
      refine le_trans (le_of_eq ?_) (hsum i hi)
      have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_map, List.getElem_range]
      rw [tv_goE_hot _ (sg ((i + 1) % n)) (hsg1 _ hj) M _ (sg i) (hsg1 i hi)]
      rfl

/-! ## Transfer to the official class -/

/-- **BOTTLENECK TRAVELING SALESMAN ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem btsp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BTSPLang := by
  classical
  have hrun := fun z => ((btv_exec_ver z).mono (btv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg btv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg btv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => btv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => btv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [btspLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BTsp
