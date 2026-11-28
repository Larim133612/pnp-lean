import Pnp.Karp.WTardVerA
import Pnp.Karp.WCTNP

/-!
# Unary WEIGHTED TARDINESS ∈ NP (official definition)

The checking relation is `wtv_vres w y = true` (`Pnp/Karp/WTardVer.lean`,
`Pnp/Karp/WTardVerA.lean`):

* `wtv_go_sound`: an accepted certificate gives start times satisfying `WTLang`;
* `wtv_go_cert`: the code `wtv_cert s k` of a schedule is accepted;
* `wtv_lang_iff`: `WTLang w ↔ ∃ y, |y| ≤ |w|² ∧ wtv_vres w y`.  For `→` a schedule is first
  normalised: the tasks of weight `0` are moved, one after the other, to the times from
  `H = K + Σ d` on; every task of positive weight ends by `K + d ≤ H` (its cost term is `≤ K`),
  so all start times are `≤ K + Σ (ℓ + d)` and the cost is unchanged;
* `wt_in_np`: `WTLang ∈ NP`, via `wtv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.WTard

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU Pnp.Karp.WCT

/-! ## Shifting the tasks -/

section Shift
variable (l wt d : List SatSym) (rs : List (List SatSym)) (i : ℕ)

theorem wtv_len0 : wtLen (l :: wt :: d :: rs) 0 = l.length := rfl
theorem wtv_wt0 : wtWt (l :: wt :: d :: rs) 0 = wt.length := rfl
theorem wtv_dl0 : wtDl (l :: wt :: d :: rs) 0 = d.length := rfl

theorem wtv_lenS : wtLen (l :: wt :: d :: rs) (i + 1) = wtLen rs i := by
  simp [wtLen, show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by ring]
theorem wtv_wtS : wtWt (l :: wt :: d :: rs) (i + 1) = wtWt rs i := by
  simp [wtWt, show 3 * (i + 1) + 1 = 3 * i + 1 + 1 + 1 + 1 by ring]
theorem wtv_dlS : wtDl (l :: wt :: d :: rs) (i + 1) = wtDl rs i := by
  simp [wtDl, show 3 * (i + 1) + 2 = 3 * i + 2 + 1 + 1 + 1 by ring]

theorem wtv_cost_succ (s : ℕ → ℕ) (k : ℕ) :
    wtCost (l :: wt :: d :: rs) s (k + 1) =
      wt.length * (s 0 + l.length - d.length) + wtCost rs (fun i => s (i + 1)) k := by
  simp only [wtCost, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
  congr 1

end Shift

/-! ## Certificate → schedule -/

theorem wtv_go_sound (K : ℕ) : ∀ (P : List (ℕ × ℕ)) (C : ℕ) (rs : List (List SatSym))
    (Y : Str), wtv_go K P C rs Y = true → rs.length % 3 = 0 ∧ ∃ s : ℕ → ℕ,
      (∀ i < rs.length / 3, ∀ j < rs.length / 3, i ≠ j →
        s i + wtLen rs i ≤ s j ∨ s j + wtLen rs j ≤ s i) ∧
      (∀ i < rs.length / 3, ∀ q ∈ P, q.2 ≤ s i ∨ s i + wtLen rs i ≤ q.1) ∧
      C + wtCost rs s (rs.length / 3) ≤ K
  | P, C, [], _, h => by
    refine ⟨rfl, fun _ => 0, by simp, by simp, ?_⟩
    simpa [wtv_go, wtCost] using h
  | _, _, [_], _, h => by simp [wtv_go] at h
  | _, _, [_, _], _, h => by simp [wtv_go] at h
  | P, C, l :: wt :: d :: rs, Y, h => by
    simp only [wtv_go, Bool.and_eq_true, srv_ok_iff] at h
    obtain ⟨hok, hg⟩ := h
    set s0 := (srv_rdU Y).1
    obtain ⟨hev, s', h2, h3, h4⟩ := wtv_go_sound K _ _ rs _ hg
    have hk : (l :: wt :: d :: rs).length / 3 = rs.length / 3 + 1 := by simp; omega
    refine ⟨by simp; omega, fun i => match i with | 0 => s0 | i + 1 => s' i, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      rw [hk] at hi hj
      rcases i with _ | i <;> rcases j with _ | j
      · exact absurd rfl hij
      · have := h3 j (by omega) _ (List.mem_cons_self ..)
        simp only [wtv_len0, wtv_lenS] at this ⊢
        omega
      · have := h3 i (by omega) _ (List.mem_cons_self ..)
        simp only [wtv_len0, wtv_lenS] at this ⊢
        omega
      · simp only [wtv_lenS]
        exact h2 i (by omega) j (by omega) (by omega)
    · intro i hi q hq
      rw [hk] at hi
      rcases i with _ | i
      · simp only [wtv_len0]; exact hok q hq
      · rw [wtv_lenS]; exact h3 i (by omega) q (List.mem_cons_of_mem _ hq)
    · rw [hk, wtv_cost_succ]
      change C + (wt.length * (s0 + l.length - d.length) + wtCost rs s' (rs.length / 3)) ≤ K
      omega

/-! ## Schedule → certificate -/

/-- The unary code of the start times of the first `k` tasks. -/
def wtv_cert (s : ℕ → ℕ) : ℕ → Str
  | 0 => []
  | k + 1 => tpuv_u (s 0) ++ false :: wtv_cert (fun i => s (i + 1)) k

theorem wtv_cert_length (M : ℕ) : ∀ (k : ℕ) (s : ℕ → ℕ), (∀ i < k, s i + 1 ≤ M) →
    (wtv_cert s k).length ≤ k * M
  | 0, _, _ => by simp [wtv_cert]
  | k + 1, s, h => by
    have ih := wtv_cert_length M k (fun i => s (i + 1)) (fun i hi => h (i + 1) (by omega))
    have := h 0 (by omega)
    simp only [wtv_cert, List.length_append, List.length_cons, tpuv_u_length]
    rw [Nat.succ_mul]; omega

theorem wtv_go_cert (K : ℕ) : ∀ (rs : List (List SatSym)) (P : List (ℕ × ℕ)) (C : ℕ)
    (s : ℕ → ℕ), rs.length % 3 = 0 →
    (∀ i < rs.length / 3, ∀ j < rs.length / 3, i ≠ j →
      s i + wtLen rs i ≤ s j ∨ s j + wtLen rs j ≤ s i) →
    (∀ i < rs.length / 3, ∀ q ∈ P, q.2 ≤ s i ∨ s i + wtLen rs i ≤ q.1) →
    C + wtCost rs s (rs.length / 3) ≤ K →
    wtv_go K P C rs (wtv_cert s (rs.length / 3)) = true
  | [], P, C, s, _, _, _, hc => by simpa [wtv_go, wtCost] using hc
  | [_], _, _, _, h, _, _, _ => by simp at h
  | [_, _], _, _, _, h, _, _, _ => by simp at h
  | l :: wt :: d :: rs, P, C, s, hm, h2, h3, hc => by
    have hk : (l :: wt :: d :: rs).length / 3 = rs.length / 3 + 1 := by simp; omega
    rw [hk] at h2 h3 hc ⊢
    rw [wtv_cost_succ] at hc
    simp only [wtv_cert, wtv_go, srv_rdU_u, Bool.and_eq_true, srv_ok_iff]
    refine ⟨fun q hq => ?_, wtv_go_cert K rs _ _ _ (by simp at hm; omega) ?_ ?_ (by omega)⟩
    · have := h3 0 (by omega) q hq
      rwa [wtv_len0] at this
    · intro i hi j hj hij
      have := h2 (i + 1) (by omega) (j + 1) (by omega) (by omega)
      rwa [wtv_lenS, wtv_lenS] at this
    · intro i hi q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · have := h2 0 (by omega) (i + 1) (by omega) (by omega)
        rw [wtv_len0, wtv_lenS] at this
        simp only
        omega
      · have := h3 (i + 1) (by omega) q hq
        rwa [wtv_lenS] at this

/-! ## Normalising a schedule -/

/-- The total length and the total deadline of the first `i` tasks. -/
def wtv_pre (rs : List (List SatSym)) (i : ℕ) : ℕ := ((List.range i).map (wtLen rs)).sum
def wtv_ds (rs : List (List SatSym)) (i : ℕ) : ℕ := ((List.range i).map (wtDl rs)).sum

theorem wtv_pre_succ (rs : List (List SatSym)) (i : ℕ) :
    wtv_pre rs (i + 1) = wtv_pre rs i + wtLen rs i := by
  simp [wtv_pre, List.range_succ]

theorem wtv_ds_succ (rs : List (List SatSym)) (i : ℕ) :
    wtv_ds rs (i + 1) = wtv_ds rs i + wtDl rs i := by
  simp [wtv_ds, List.range_succ]

theorem wtv_pre_mono (rs : List (List SatSym)) {a : ℕ} : ∀ {b : ℕ}, a ≤ b →
    wtv_pre rs a ≤ wtv_pre rs b
  | 0, h => by rw [Nat.le_zero.1 h]
  | b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [wtv_pre_succ]; have := wtv_pre_mono rs (a := a) (b := b) (by omega); omega
    · rw [show a = b + 1 by omega]

theorem wtv_ds_mono (rs : List (List SatSym)) {a : ℕ} : ∀ {b : ℕ}, a ≤ b →
    wtv_ds rs a ≤ wtv_ds rs b
  | 0, h => by rw [Nat.le_zero.1 h]
  | b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [wtv_ds_succ]; have := wtv_ds_mono rs (a := a) (b := b) (by omega); omega
    · rw [show a = b + 1 by omega]

theorem wtv_pre_le : ∀ (rs : List (List SatSym)), rs.length % 3 = 0 → ∀ k,
    wtv_pre rs k + wtv_ds rs k ≤ (rs.map List.length).sum
  | [], _, k => by
    have e : wtLen [] = fun _ => 0 := by funext i; simp [wtLen]
    have e' : wtDl [] = fun _ => 0 := by funext i; simp [wtDl]
    simp [wtv_pre, wtv_ds, e, e']
  | [_], h, _ => by simp at h
  | [_, _], h, _ => by simp at h
  | l :: wt :: d :: rs, h, 0 => by simp [wtv_pre, wtv_ds]
  | l :: wt :: d :: rs, h, k + 1 => by
    have ih := wtv_pre_le rs (by simp at h; omega) k
    have e : wtv_pre (l :: wt :: d :: rs) (k + 1) = l.length + wtv_pre rs k := by
      simp only [wtv_pre, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      rfl
    have e' : wtv_ds (l :: wt :: d :: rs) (k + 1) = d.length + wtv_ds rs k := by
      simp only [wtv_ds, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      rfl
    rw [e, e']; simp; omega

theorem wtv_term_le (rs : List (List SatSym)) (s : ℕ → ℕ) {k i : ℕ} (hi : i < k) :
    wtWt rs i * (s i + wtLen rs i - wtDl rs i) ≤ wtCost rs s k :=
  List.le_sum_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- A schedule with polynomially bounded start times. -/
theorem wtv_norm (items : List (List SatSym)) (K : ℕ) (s : ℕ → ℕ)
    (hd : ∀ i < items.length / 3, ∀ j < items.length / 3, i ≠ j →
      s i + wtLen items i ≤ s j ∨ s j + wtLen items j ≤ s i)
    (hc : wtCost items s (items.length / 3) ≤ K) :
    ∃ s' : ℕ → ℕ,
      (∀ i < items.length / 3,
        s' i ≤ K + wtv_ds items (items.length / 3) + wtv_pre items (items.length / 3)) ∧
      (∀ i < items.length / 3, ∀ j < items.length / 3, i ≠ j →
        s' i + wtLen items i ≤ s' j ∨ s' j + wtLen items j ≤ s' i) ∧
      wtCost items s' (items.length / 3) ≤ K := by
  set k := items.length / 3
  set H := K + wtv_ds items k
  let s' : ℕ → ℕ := fun i => if wtWt items i = 0 then H + wtv_pre items i else s i
  have F1 : ∀ i < k, wtWt items i ≠ 0 → s i + wtLen items i ≤ H := by
    intro i hi hw
    have h1 := wtv_term_le items s hi
    have h2 : s i + wtLen items i - wtDl items i ≤
        wtWt items i * (s i + wtLen items i - wtDl items i) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)
    have h3 := wtv_ds_mono items (show i + 1 ≤ k by omega)
    rw [wtv_ds_succ] at h3
    omega
  have F2 : ∀ i < k, s' i + wtLen items i ≤ H + wtv_pre items k := by
    intro i hi
    by_cases hw : wtWt items i = 0
    · simp only [s', hw, if_true]
      have := wtv_pre_mono items (show i + 1 ≤ k by omega)
      rw [wtv_pre_succ] at this
      omega
    · simp only [s', hw, if_false]
      have := F1 i hi hw
      omega
  refine ⟨s', fun i hi => ?_, fun i hi j hj hij => ?_, ?_⟩
  · have := F2 i hi; omega
  · by_cases hwi : wtWt items i = 0 <;> by_cases hwj : wtWt items j = 0
    · simp only [s', hwi, hwj, if_true]
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := wtv_pre_mono items (show i + 1 ≤ j by omega)
        rw [wtv_pre_succ] at this
        omega
      · have := wtv_pre_mono items (show j + 1 ≤ i by omega)
        rw [wtv_pre_succ] at this
        omega
    · simp only [s', hwi, hwj, if_true, if_false]
      have := F1 j hj hwj
      omega
    · simp only [s', hwi, hwj, if_true, if_false]
      have := F1 i hi hwi
      omega
    · simp only [s', hwi, hwj, if_false]
      exact hd i hi j hj hij
  · have e : wtCost items s' k = wtCost items s k := by
      unfold wtCost
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hw : wtWt items i = 0
      · simp [hw]
      · simp [s', hw]
    rw [e]; exact hc

/-! ## The language -/

theorem wtv_lang_iff (w : List SatSym) :
    WTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ wtv_vres w y = true := by
  constructor
  · rintro ⟨items, Kv, hcl, hev, s, hd, hc⟩
    obtain ⟨s', h1, h2, h3⟩ := wtv_norm items Kv.length s hd hc
    set k := items.length / 3
    refine ⟨wtv_cert s' k, ?_, ?_⟩
    · have hsum := sum_length_le (clauses w)
      have htr := length_trunc_le w
      unfold trunc at htr
      rw [hcl] at hsum htr
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_append, List.length_cons, List.length_nil] at hsum
      have hpre := wtv_pre_le items hev k
      have hL := wtv_cert_length w.length k s' (fun i hi => by have := h1 i hi; omega)
      have hk3 : 3 * k ≤ items.length := by omega
      have hk1 : k ≤ w.length := by omega
      have := Nat.mul_le_mul_right w.length hk1
      rw [pow_two]
      omega
    · have hrev : (clauses w).reverse = Kv :: items.reverse := by rw [hcl]; simp
      unfold wtv_vres
      rw [hrev]
      simp only [List.reverse_reverse]
      exact wtv_go_cert Kv.length items [] 0 s' hev h2 (by simp) (by rw [zero_add]; exact h3)
  · rintro ⟨y, -, hy⟩
    unfold wtv_vres at hy
    rcases hcw : (clauses w).reverse with _ | ⟨Kv, rr⟩ <;> rw [hcw] at hy
    · exact absurd hy (by simp)
    · obtain ⟨hev, s, h1, -, h3⟩ := wtv_go_sound _ [] 0 rr.reverse _ hy
      have hcl : clauses w = rr.reverse ++ [Kv] := by
        rw [← List.reverse_reverse (clauses w), hcw]; simp
      exact ⟨rr.reverse, Kv, hcl, hev, s, h1, by omega⟩

/-! ## Transfer to the official class -/

/-- **Unary SEQUENCING TO MINIMIZE WEIGHTED TARDINESS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem wt_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      WTLang := by
  classical
  have hrun := fun z => ((wtv_exec_ver z).mono (wtv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg wtv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg wtv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => wtv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => wtv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [wtv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.WTard
