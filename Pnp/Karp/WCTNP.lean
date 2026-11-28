import Pnp.Karp.WCTVerA
import Pnp.Karp.SeqRDNP

/-!
# Unary WEIGHTED COMPLETION TIME ∈ NP (official definition)

The checking relation is `wcv_vres w y = true` (`Pnp/Karp/WCTVerA.lean`):

* `wcn_go_sound`: an accepted certificate gives processors and start times satisfying
  `WCTLang` (disjoint global intervals `[p H + s, p H + s + ℓ)` give disjoint intervals on each
  processor);
* `wcn_go_cert`: the code `wcn_cert p s k` of a schedule whose global intervals are disjoint is
  accepted;
* `wcn_lang_iff`: `WCTLang w ↔ ∃ y, |y| ≤ |w|² ∧ wcv_vres w y`.  For the direction `→` a
  schedule is first normalised: the tasks of weight `0` are moved to processor `0`, one after
  the other from time `K` on (`s' i = K + Σ_{j < i} ℓ j`); every task of positive weight ends by
  `K` (its cost term is `≤ K`), so all tasks end by `H = K + Σ ℓ`, the cost is unchanged, and
  the processor windows `[p H, p H + H)` make the global intervals disjoint;
* `wct_in_np`: `WCTLang ∈ NP`, via `wcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.WCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU

/-! ## Shifting the tasks -/

section Shift
variable (l wt : List SatSym) (rs : List (List SatSym)) (i : ℕ)

theorem wcn_len0 : wLen (l :: wt :: rs) 0 = l.length := rfl
theorem wcn_wt0 : wWt (l :: wt :: rs) 0 = wt.length := rfl

theorem wcn_lenS : wLen (l :: wt :: rs) (i + 1) = wLen rs i := by
  simp [wLen, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
theorem wcn_wtS : wWt (l :: wt :: rs) (i + 1) = wWt rs i := by
  simp [wWt, show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring]

theorem wcn_cost_succ (s : ℕ → ℕ) (k : ℕ) :
    wCost (l :: wt :: rs) s (k + 1) =
      wt.length * (s 0 + l.length) + wCost rs (fun i => s (i + 1)) k := by
  simp only [wCost, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
  congr 1

end Shift

/-! ## Certificate → schedule -/

theorem wcn_go_sound (m K H : ℕ) : ∀ (P : List (ℕ × ℕ)) (C : ℕ) (rs : List (List SatSym))
    (Y : Str), wcv_go m K H P C rs Y = true → rs.length % 2 = 0 ∧ ∃ p s : ℕ → ℕ,
      (∀ i < rs.length / 2, p i < m) ∧
      (∀ i < rs.length / 2, ∀ j < rs.length / 2, i ≠ j → p i = p j →
        s i + wLen rs i ≤ s j ∨ s j + wLen rs j ≤ s i) ∧
      (∀ i < rs.length / 2, ∀ q ∈ P, q.2 ≤ p i * H + s i ∨ p i * H + s i + wLen rs i ≤ q.1) ∧
      C + wCost rs s (rs.length / 2) ≤ K
  | P, C, [], _, h => by
    refine ⟨rfl, fun _ => 0, fun _ => 0, by simp, by simp, by simp, ?_⟩
    simpa [wcv_go, wCost] using h
  | _, _, [_], _, h => by simp [wcv_go] at h
  | P, C, l :: wt :: rs, Y, h => by
    simp only [wcv_go, Bool.and_eq_true, decide_eq_true_eq, srv_ok_iff] at h
    obtain ⟨⟨hm, hok⟩, hg⟩ := h
    set p0 := (srv_rdU Y).1
    set s0 := (srv_rdU (srv_rdU Y).2).1
    obtain ⟨hev, p', s', h1, h2, h3, h4⟩ := wcn_go_sound m K H _ _ rs _ hg
    have hk : (l :: wt :: rs).length / 2 = rs.length / 2 + 1 := by simp; omega
    refine ⟨by simp; omega, fun i => match i with | 0 => p0 | i + 1 => p' i,
      fun i => match i with | 0 => s0 | i + 1 => s' i, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hk] at hi
      rcases i with _ | i
      · show p0 < m; omega
      · exact h1 i (by omega)
    · intro i hi j hj hij hp
      rw [hk] at hi hj
      rcases i with _ | i <;> rcases j with _ | j
      · exact absurd rfl hij
      · have := h3 j (by omega) _ (List.mem_cons_self ..)
        simp only [wcn_len0, wcn_lenS] at this ⊢
        change p0 = p' j at hp
        rw [hp] at this
        omega
      · have := h3 i (by omega) _ (List.mem_cons_self ..)
        simp only [wcn_len0, wcn_lenS] at this ⊢
        change p' i = p0 at hp
        rw [← hp] at this
        omega
      · simp only [wcn_lenS]
        exact h2 i (by omega) j (by omega) (by omega) hp
    · intro i hi q hq
      rw [hk] at hi
      rcases i with _ | i
      · simp only [wcn_len0]; exact hok q hq
      · rw [wcn_lenS]; exact h3 i (by omega) q (List.mem_cons_of_mem _ hq)
    · rw [hk, wcn_cost_succ]
      change C + (wt.length * (s0 + l.length) + wCost rs s' (rs.length / 2)) ≤ K
      omega

/-! ## Schedule → certificate -/

/-- The unary code of the processors and start times of the first `k` tasks. -/
def wcn_cert (p s : ℕ → ℕ) : ℕ → Str
  | 0 => []
  | k + 1 => tpuv_u (p 0) ++ false :: (tpuv_u (s 0) ++ false ::
      wcn_cert (fun i => p (i + 1)) (fun i => s (i + 1)) k)

theorem wcn_cert_length (M : ℕ) : ∀ (k : ℕ) (p s : ℕ → ℕ), (∀ i < k, p i + s i + 2 ≤ M) →
    (wcn_cert p s k).length ≤ k * M
  | 0, _, _, _ => by simp [wcn_cert]
  | k + 1, p, s, h => by
    have ih := wcn_cert_length M k (fun i => p (i + 1)) (fun i => s (i + 1))
      (fun i hi => h (i + 1) (by omega))
    have := h 0 (by omega)
    simp only [wcn_cert, List.length_append, List.length_cons, tpuv_u_length]
    rw [Nat.succ_mul]; omega

theorem wcn_go_cert (m K H : ℕ) : ∀ (rs : List (List SatSym)) (P : List (ℕ × ℕ)) (C : ℕ)
    (p s : ℕ → ℕ), rs.length % 2 = 0 →
    (∀ i < rs.length / 2, p i + 1 ≤ m) →
    (∀ i < rs.length / 2, ∀ j < rs.length / 2, i ≠ j →
      p i * H + s i + wLen rs i ≤ p j * H + s j ∨ p j * H + s j + wLen rs j ≤ p i * H + s i) →
    (∀ i < rs.length / 2, ∀ q ∈ P, q.2 ≤ p i * H + s i ∨ p i * H + s i + wLen rs i ≤ q.1) →
    C + wCost rs s (rs.length / 2) ≤ K →
    wcv_go m K H P C rs (wcn_cert p s (rs.length / 2)) = true
  | [], P, C, p, s, _, _, _, _, hc => by simpa [wcv_go, wCost] using hc
  | [_], _, _, _, _, h, _, _, _, _ => by simp at h
  | l :: wt :: rs, P, C, p, s, hm, h1, h2, h3, hc => by
    have hk : (l :: wt :: rs).length / 2 = rs.length / 2 + 1 := by simp; omega
    rw [hk] at h1 h2 h3 hc ⊢
    rw [wcn_cost_succ] at hc
    simp only [wcn_cert, wcv_go, srv_rdU_u, Bool.and_eq_true, decide_eq_true_eq, srv_ok_iff]
    refine ⟨⟨h1 0 (by omega), fun q hq => ?_⟩, wcn_go_cert m K H rs _ _ _ _ (by simp at hm; omega)
      (fun i hi => h1 (i + 1) (by omega)) ?_ ?_ (by omega)⟩
    · have := h3 0 (by omega) q hq
      rwa [wcn_len0] at this
    · intro i hi j hj hij
      have := h2 (i + 1) (by omega) (j + 1) (by omega) (by omega)
      rwa [wcn_lenS, wcn_lenS] at this
    · intro i hi q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · have := h2 0 (by omega) (i + 1) (by omega) (by omega)
        rw [wcn_len0, wcn_lenS] at this
        simp only
        omega
      · have := h3 (i + 1) (by omega) q hq
        rwa [wcn_lenS] at this

/-! ## Normalising a schedule -/

/-- The total length of the first `i` tasks. -/
def wcn_pre (rs : List (List SatSym)) (i : ℕ) : ℕ := ((List.range i).map (wLen rs)).sum

theorem wcn_pre_succ (rs : List (List SatSym)) (i : ℕ) :
    wcn_pre rs (i + 1) = wcn_pre rs i + wLen rs i := by
  simp [wcn_pre, List.range_succ]

theorem wcn_pre_mono (rs : List (List SatSym)) {a : ℕ} : ∀ {b : ℕ}, a ≤ b →
    wcn_pre rs a ≤ wcn_pre rs b
  | 0, h => by rw [Nat.le_zero.1 h]
  | b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [wcn_pre_succ]; have := wcn_pre_mono rs (a := a) (b := b) (by omega); omega
    · rw [show a = b + 1 by omega]

theorem wcn_pre_le : ∀ (rs : List (List SatSym)), rs.length % 2 = 0 → ∀ k,
    wcn_pre rs k ≤ (rs.map List.length).sum
  | [], _, k => by
    have e : wLen [] = fun _ => 0 := by funext i; simp [wLen]
    simp [wcn_pre, e]
  | [_], h, _ => by simp at h
  | l :: wt :: rs, h, 0 => by simp [wcn_pre]
  | l :: wt :: rs, h, k + 1 => by
    have ih := wcn_pre_le rs (by simp at h; omega) k
    have e : wcn_pre (l :: wt :: rs) (k + 1) = l.length + wcn_pre rs k := by
      simp only [wcn_pre, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      rfl
    rw [e]; simp; omega

theorem wcn_term_le (rs : List (List SatSym)) (s : ℕ → ℕ) {k i : ℕ} (hi : i < k) :
    wWt rs i * (s i + wLen rs i) ≤ wCost rs s k :=
  List.le_sum_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- A schedule in the form the verifier accepts: processors `p`, start times `s`, horizon `H`
(all global intervals disjoint, cost `≤ K`), with polynomially bounded numbers. -/
theorem wcn_norm (items : List (List SatSym)) (m K : ℕ) (p s : ℕ → ℕ)
    (hp : ∀ i < items.length / 2, p i < m)
    (hd : ∀ i < items.length / 2, ∀ j < items.length / 2, i ≠ j → p i = p j →
      s i + wLen items i ≤ s j ∨ s j + wLen items j ≤ s i)
    (hc : wCost items s (items.length / 2) ≤ K) :
    ∃ p' s' : ℕ → ℕ,
      (∀ i < items.length / 2, p' i + 1 ≤ m ∧ s' i ≤ K + wcn_pre items (items.length / 2)) ∧
      (∀ i < items.length / 2, ∀ j < items.length / 2, i ≠ j →
        p' i * (K + wcn_pre items (items.length / 2)) + s' i + wLen items i ≤
          p' j * (K + wcn_pre items (items.length / 2)) + s' j ∨
        p' j * (K + wcn_pre items (items.length / 2)) + s' j + wLen items j ≤
          p' i * (K + wcn_pre items (items.length / 2)) + s' i) ∧
      wCost items s' (items.length / 2) ≤ K := by
  set k := items.length / 2
  set H := K + wcn_pre items k
  let p' : ℕ → ℕ := fun i => if wWt items i = 0 then 0 else p i
  let s' : ℕ → ℕ := fun i => if wWt items i = 0 then K + wcn_pre items i else s i
  have F1 : ∀ i < k, wWt items i ≠ 0 → s i + wLen items i ≤ K := by
    intro i hi hw
    have h1 := wcn_term_le items s hi
    have h2 : s i + wLen items i ≤ wWt items i * (s i + wLen items i) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)
    omega
  have F2 : ∀ i < k, s' i + wLen items i ≤ H := by
    intro i hi
    by_cases hw : wWt items i = 0
    · simp only [s', hw, if_true]
      have := wcn_pre_mono items (show i + 1 ≤ k by omega)
      rw [wcn_pre_succ] at this
      omega
    · simp only [s', hw, if_false]
      have := F1 i hi hw
      omega
  have F4 : ∀ i < k, ∀ j < k, i ≠ j → p' i = p' j →
      s' i + wLen items i ≤ s' j ∨ s' j + wLen items j ≤ s' i := by
    intro i hi j hj hij hpp
    by_cases hwi : wWt items i = 0 <;> by_cases hwj : wWt items j = 0
    · simp only [s', hwi, hwj, if_true]
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := wcn_pre_mono items (show i + 1 ≤ j by omega)
        rw [wcn_pre_succ] at this
        omega
      · have := wcn_pre_mono items (show j + 1 ≤ i by omega)
        rw [wcn_pre_succ] at this
        omega
    · simp only [s', hwi, hwj, if_true, if_false]
      have := F1 j hj hwj
      omega
    · simp only [s', hwi, hwj, if_true, if_false]
      have := F1 i hi hwi
      omega
    · simp only [p', hwi, hwj, if_false] at hpp
      simp only [s', hwi, hwj, if_false]
      exact hd i hi j hj hij hpp
  refine ⟨p', s', fun i hi => ⟨?_, ?_⟩, fun i hi j hj hij => ?_, ?_⟩
  · have := hp i hi
    simp only [p']; split_ifs <;> omega
  · have := F2 i hi; omega
  · rcases Nat.lt_trichotomy (p' i) (p' j) with h | h | h
    · left
      have a1 := Nat.mul_le_mul_right H (show p' i + 1 ≤ p' j by omega)
      have a2 := F2 i hi
      rw [Nat.succ_mul] at a1
      omega
    · rw [h]
      have := F4 i hi j hj hij h
      omega
    · right
      have a1 := Nat.mul_le_mul_right H (show p' j + 1 ≤ p' i by omega)
      have a2 := F2 j hj
      rw [Nat.succ_mul] at a1
      omega
  · have e : wCost items s' k = wCost items s k := by
      unfold wCost
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hw : wWt items i = 0
      · simp [hw]
      · simp [s', hw]
    rw [e]; exact hc

/-! ## The language -/

theorem wcn_lang_iff (w : List SatSym) :
    WCTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ wcv_vres w y = true := by
  constructor
  · rintro ⟨items, mv, Kv, hcl, hev, p, s, hp, hd, hc⟩
    obtain ⟨p', s', h1, h2, h3⟩ := wcn_norm items mv.length Kv.length p s hp hd hc
    set k := items.length / 2
    set H := Kv.length + wcn_pre items k
    refine ⟨tpuv_u H ++ false :: wcn_cert p' s' k, ?_, ?_⟩
    · have hL := wcn_cert_length (mv.length + H + 1) k p' s' (fun i hi => by
        have := h1 i hi; omega)
      have hsum := sum_length_le (clauses w)
      have htr := length_trunc_le w
      unfold trunc at htr
      rw [hcl] at hsum htr
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_append, List.length_cons, List.length_nil] at hsum
      have hpre := wcn_pre_le items hev k
      have hk2 : 2 * k ≤ items.length := by omega
      simp only [List.length_append, List.length_cons, tpuv_u_length]
      have hA : mv.length + H + 1 ≤ w.length := by omega
      have hk1 : k + 1 ≤ w.length := by omega
      have := Nat.mul_le_mul hk1 hA
      rw [pow_two]
      have e : (k + 1) * (mv.length + H + 1) = mv.length + H + 1 + k * (mv.length + H + 1) := by
        ring
      omega
    · have hrev : (clauses w).reverse = Kv :: mv :: items.reverse := by rw [hcl]; simp
      unfold wcv_vres
      rw [hrev]
      simp only [List.reverse_reverse, srv_rdU_u]
      exact wcn_go_cert mv.length Kv.length H items [] 0 p' s' hev (fun i hi => (h1 i hi).1)
        h2 (by simp) (by rw [zero_add]; exact h3)
  · rintro ⟨y, -, hy⟩
    unfold wcv_vres at hy
    rcases hcw : (clauses w).reverse with _ | ⟨Kv, _ | ⟨mv, rr⟩⟩ <;> rw [hcw] at hy
    · exact absurd hy (by simp)
    · exact absurd hy (by simp)
    · obtain ⟨hev, p, s, h1, h2, -, h3⟩ := wcn_go_sound _ _ _ [] 0 rr.reverse _ hy
      have hcl : clauses w = rr.reverse ++ [mv, Kv] := by
        rw [← List.reverse_reverse (clauses w), hcw]; simp
      exact ⟨rr.reverse, mv, Kv, hcl, hev, p, s, h1, h2, by omega⟩

/-! ## Transfer to the official class -/

/-- **Unary SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME ∈ NP** for the official class
`NP` (`Millennium.InNondeterministicPolynomialTime`). -/
theorem wct_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      WCTLang := by
  classical
  have hrun := fun z => ((wcv_exec_ver z).mono (wcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg wcv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg wcv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => wcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => wcv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [wcn_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.WCT
