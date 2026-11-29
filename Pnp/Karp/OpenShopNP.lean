import Pnp.Karp.OpenShopVerE

/-!
# OPEN-SHOP SCHEDULING ∈ NP (official definition)

The checking relation is `osv_res w y = true` (`Pnp/Karp/OpenShopVerA.lean`); the certificate
lists the start time of every task in binary (one `seg`-segment per task):

* `osv_exec_ver` (`Pnp/Karp/OpenShopVerD.lean`): the verifier program halts with `osv_res`
  within `osv_Tver |z| = 2000 (|z| + 2)^3 ≤ tb 14 |z|` steps;
* `osv_res_iff` (`Pnp/Karp/OpenShopVerE.lean`): the answer in numbers;
* `osv_rel_iff`: the pairs tested by the verifier (earlier tasks at distance `k + 1` with
  `k < t % m'` or `m' ∣ k + 1`) are exactly the pairs of the same job or processor;
* `osv_lang_iff`: `OSLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ osv_res w y` (start times are
  `≤ D < 2^|dr|`, so each has at most `|dr|` bits, `osv_nb`);
* `os_in_np`: `OSLang ∈ NP`, via `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.JobSeq

/-! ## Binary numbers -/

/-- The bits of `n`, least significant first. -/
def osv_nb : ℕ → Str
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: osv_nb ((n + 1) / 2)
decreasing_by omega

theorem osv_bval_nb (n : ℕ) : sv_bval (osv_nb n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [osv_nb, sv_bval]
    · rw [osv_nb, sv_bval, ih _ (by omega)]
      have := Nat.mod_add_div (n + 1) 2
      have h2 := Nat.mod_lt (n + 1) (show 0 < 2 by norm_num)
      by_cases h : (n + 1) % 2 = 1
      · simp only [h, decide_true, if_true]; omega
      · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

theorem osv_length_nb : ∀ (k n : ℕ), n < 2 ^ k → (osv_nb n).length ≤ k
  | 0, n, h => by
    rw [show n = 0 by simp at h; omega]; simp [osv_nb]
  | k + 1, 0, _ => by simp [osv_nb]
  | k + 1, n + 1, h => by
    rw [osv_nb, List.length_cons]
    have := osv_length_nb k ((n + 1) / 2) (by rw [pow_succ] at h; omega)
    omega

theorem osv_bv_lt : ∀ r : List SatSym, bv r < 2 ^ r.length
  | [] => by simp [bv]
  | s :: r => by
    have := osv_bv_lt r
    rw [bv, List.length_cons, pow_succ]
    split_ifs <;> omega

/-! ## The condition in numbers -/

theorem osv_bval_sE (J : List (List SatSym)) (y : Str) (t : ℕ) :
    sv_bval (osv_sE J y t) = jsv_r y t + tl J t := by
  unfold osv_sE osv_E
  rw [sv_bval_addL, sv_bval_bits]
  simp [tl, osv_sS, jsv_r]

theorem osv_dj_iff (S E su eu : Str) :
    osv_dj S E su eu = true ↔ sv_bval E ≤ sv_bval su ∨ sv_bval eu ≤ sv_bval S := by
  unfold osv_dj; rw [Bool.or_eq_true, kv_le_iff, kv_le_iff]

theorem osv_cond_iff (J : List (List SatSym)) (y D MM : Str) (t : ℕ) :
    osv_cond J y D MM t ↔ jsv_r y t + tl J t ≤ sv_bval D ∧ ∀ k < t,
      (k < t % MM.length ∨ (k + 1) % MM.length = 0) →
        jsv_r y t + tl J t ≤ jsv_r y (t - 1 - k) ∨
          jsv_r y (t - 1 - k) + tl J (t - 1 - k) ≤ jsv_r y t := by
  unfold osv_cond
  simp only [kv_le_iff, osv_dj_iff, osv_bval_sE]
  rfl

/-! ## The tested pairs -/

theorem osv_rel_iff (m M t u : ℕ) (hut : u < t) (hM : m = 0 → t < M) (hm : m ≠ 0 → M = m) :
    (t / m = u / m ∨ t % m = u % m) ↔ (t - 1 - u < t % M ∨ (t - 1 - u + 1) % M = 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have := hM rfl
    rw [Nat.mod_eq_of_lt this]
    simp only [Nat.div_zero, true_or, true_iff]
    left; omega
  · rw [hm (by omega), show t - 1 - u + 1 = t - u by omega]
    have hj : t / m = u / m ↔ t - 1 - u < t % m := by
      have h1 := Nat.mod_add_div t m
      constructor
      · intro h
        have h2 := Nat.mod_add_div u m
        rw [← h] at h2
        omega
      · intro h
        have hle : t / m ≤ u / m := by
          rw [Nat.le_div_iff_mul_le hpos]
          rw [mul_comm]; omega
        have hge : u / m ≤ t / m := Nat.div_le_div_right (by omega)
        omega
    have hp : t % m = u % m ↔ (t - u) % m = 0 := by
      rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' (by omega)]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hj, hp]

/-! ## Short certificates -/

theorem osv_lang_iff (w : List SatSym) :
    OSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ osv_res w y = true := by
  simp only [osv_res_iff]
  unfold OSLang
  rcases hcw : clauses w with _ | ⟨mr, _ | ⟨dr, J⟩⟩
  · simp
  · simp
  · have hex : ∀ y : Str, (∃ mr' dr' J', mr :: dr :: J = mr' :: dr' :: J' ∧
        ∀ t < J'.length, osv_cond J' y (sv_bits dr') (osv_MM mr' J') t) ↔
        ∀ t < J.length, osv_cond J y (sv_bits dr) (osv_MM mr J) t := fun y =>
      ⟨fun ⟨_, _, _, he, h⟩ => by
        simp only [List.cons.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact h,
        fun h => ⟨_, _, _, rfl, h⟩⟩
    simp only [hex]
    have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
      sum_length_le _
    have hw : (trunc w).length ≤ w.length := length_trunc_le w
    rw [hcw] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    -- the facts on `m'`
    set M := (osv_MM mr J).length with hMd
    have hen : (enc J).length = 2 * ((J.map List.length).sum + J.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    have hM0 : mr.length = 0 → J.length ≤ M := by
      intro h
      have : mr = [] := List.length_eq_zero_iff.1 h
      rw [hMd]; unfold osv_MM; rw [if_pos this]; omega
    have hMm : mr.length ≠ 0 → M = mr.length := by
      intro h
      have : mr ≠ [] := fun e => h (by rw [e]; rfl)
      rw [hMd]; unfold osv_MM; rw [if_neg this]; simp [sv_bits]
    have hrel : ∀ t u, u < t → t < J.length →
        ((t / mr.length = u / mr.length ∨ t % mr.length = u % mr.length) ↔
          (t - 1 - u < t % M ∨ (t - 1 - u + 1) % M = 0)) := fun t u hut ht =>
      osv_rel_iff mr.length M t u hut (fun h => by have := hM0 h; omega) hMm
    constructor
    · -- completeness: the certificate of the start times
      rintro ⟨s, hD, hdis⟩
      set bs := (List.range J.length).map fun t => (osv_nb (s t)).reverse with hbs
      have hr : ∀ t < J.length, jsv_r (jsv_cert bs) t = s t := by
        intro t ht
        rw [jsv_r_cert bs t (by simp [hbs, ht])]
        simp [hbs, osv_bval_nb]
      refine ⟨jsv_cert bs, ?_, fun t ht => ?_⟩
      · have hb : ∀ b ∈ bs, b.length ≤ dr.length := by
          intro b hb
          simp only [hbs, List.mem_map, List.mem_range] at hb
          obtain ⟨t, ht, rfl⟩ := hb
          rw [List.length_reverse]
          refine osv_length_nb _ _ (lt_of_le_of_lt ?_ (osv_bv_lt dr))
          have := hD t ht; omega
        have hl := jsv_length_cert dr.length bs hb
        simp only [hbs, List.length_map, List.length_range] at hl
        refine le_trans hl ?_
        have h1 : J.length + (dr.length + 1) ≤ w.length := by omega
        nlinarith
      · rw [osv_cond_iff, sv_bval_bits, hr t ht]
        refine ⟨hD t ht, fun k hk hc => ?_⟩
        have hu : t - 1 - k < t := by omega
        rw [hr _ (by omega)]
        refine hdis t ht (t - 1 - k) (by omega) (by omega) ((hrel t (t - 1 - k) hu ht).2 ?_)
        rwa [show t - 1 - (t - 1 - k) = k by omega]
    · -- soundness: the start times of the certificate
      rintro ⟨y, -, h⟩
      refine ⟨jsv_r y, fun t ht => ?_, fun t ht u hu htu hc => ?_⟩
      · have := ((osv_cond_iff _ _ _ _ _).1 (h t ht)).1
        rwa [sv_bval_bits] at this
      · rcases Nat.lt_or_gt_of_ne htu with hlt | hlt
        · -- `t < u`
          have hk := ((osv_cond_iff _ _ _ _ _).1 (h u hu)).2 (u - 1 - t) (by omega)
            ((hrel u t hlt hu).1 (by rcases hc with hc | hc <;> [left; right] <;> exact hc.symm))
          rw [show u - 1 - (u - 1 - t) = t by omega] at hk
          exact hk.symm
        · have hk := ((osv_cond_iff _ _ _ _ _).1 (h t ht)).2 (t - 1 - u) (by omega)
            ((hrel t u hlt ht).1 hc)
          rwa [show t - 1 - (t - 1 - u) = u by omega] at hk

/-! ## Transfer to the official class -/

/-- **OPEN-SHOP SCHEDULING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem os_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      OSLang := by
  classical
  have hrun := fun z => ((osv_exec_ver z).mono (osv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg osv_ver) (tb 14 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg osv_ver, 14, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => osv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => osv_res w y = true, 2, hR, fun w => ?_⟩
  rw [osv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.OpenShop
