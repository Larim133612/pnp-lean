import Pnp.Karp.OpenShopVerD

/-!
# OPEN-SHOP SCHEDULING ∈ NP: what the verifier checks

With `clauses w = mr :: dr :: J`, `n = |J|`, `M = |osv_MM mr J|` (the `m'` of the verifier) and
the start times `jsv_r y t` (the values of the certificate segments, `Pnp/Karp/JobSeqNP.lean`):

* `osv_walk_iff`: the walk tests exactly the history entries at the distances `k + 1` with
  `k < |A|` (same job) or `M ∣ k + 1 + M - |C|` (same processor);
* `osv_go_iff`: the main loop accepts iff every task `t` satisfies `osv_cond` (its deadline,
  and disjointness from the earlier tasks `t - 1 - k` of the same job, `k < t % M`, or of the
  same processor, `M ∣ k + 1`);
* `osv_res_iff`: the answer in numbers.
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.JobSeq

/-! ## The walk -/

theorem osv_modA (M c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ M) : (1 + M - c) % M = 0 ↔ c = 1 := by
  constructor
  · intro h
    by_contra hc
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rintro rfl
    rw [show 1 + M - 1 = M by omega, Nat.mod_self]

theorem osv_modB (M c k : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ M) :
    (k + 1 + 1 + M - c) % M = (k + 1 + M - (if c = 1 then M else c - 1)) % M := by
  split_ifs with hc
  · subst hc
    rw [show k + 1 + 1 + M - 1 = k + 1 + M by omega, show k + 1 + M - M = k + 1 by omega,
      Nat.add_mod_right]
  · congr 1; omega

/-- The history entry at index `k`. -/
def osv_ent (H : List (Str × Str)) (k : ℕ) : Str × Str := H.getD k ([], [])

theorem osv_walk_iff (S E MM : Str) : ∀ (H : List (Str × Str)) (A C : Str), 1 ≤ C.length →
    C.length ≤ MM.length →
    (osv_walk S E MM A C H = true ↔ ∀ k < H.length,
      (k < A.length ∨ (k + 1 + MM.length - C.length) % MM.length = 0) →
        osv_dj S E (osv_ent H k).1 (osv_ent H k).2 = true)
  | [], A, C, _, _ => by simp [osv_walk]
  | p :: H, A, C, h1, h2 => by
    have hCt : C.tail.length = C.length - 1 := by simp
    have hC'l : (if C.tail = [] then MM else C.tail).length =
        if C.length = 1 then MM.length else C.length - 1 := by
      by_cases hc : C.tail = []
      · rw [if_pos hc, if_pos (by rw [hc] at hCt; simp at hCt; omega)]
      · rw [if_neg hc, if_neg (fun e => hc (by
          rw [← List.length_eq_zero_iff]; omega)), hCt]
    have hb1 : 1 ≤ (if C.tail = [] then MM else C.tail).length := by
      rw [hC'l]; split_ifs with h
      · omega
      · omega
    have hb2 : (if C.tail = [] then MM else C.tail).length ≤ MM.length := by
      rw [hC'l]; split_ifs <;> omega
    rw [osv_walk, Bool.and_eq_true, osv_walk_iff S E MM H A.tail _ hb1 hb2, hC'l]
    have hc0 : (A = [] ∧ C.tail ≠ []) ↔
        ¬ (0 < A.length ∨ (0 + 1 + MM.length - C.length) % MM.length = 0) := by
      have hAe : A = [] ↔ A.length = 0 := List.length_eq_zero_iff.symm
      have hCe : C.tail = [] ↔ C.length = 1 := by rw [← List.length_eq_zero_iff, hCt]; omega
      rw [zero_add, osv_modA _ _ h1 h2, ne_eq, hAe, hCe]
      omega
    have hA : A.tail.length = A.length - 1 := by simp
    constructor
    · rintro ⟨h0, hr⟩ k hk hcond
      cases k with
      | zero =>
        have : ¬ (A = [] ∧ C.tail ≠ []) := by rw [hc0]; exact not_not.mpr hcond
        rw [if_neg this] at h0
        simpa [osv_ent] using h0
      | succ k' =>
        have := hr k' (by simp at hk; omega) (by
          rcases hcond with h | h
          · left; omega
          · right; rwa [osv_modB _ _ _ h1 h2] at h)
        simpa [osv_ent] using this
    · intro hall
      refine ⟨?_, fun k hk hcond => ?_⟩
      · split_ifs with hc
        · rfl
        · have := hall 0 (by simp) (by rw [hc0] at hc; exact not_not.mp hc)
          simpa [osv_ent] using this
      · have := hall (k + 1) (by simp; omega) (by
          rcases hcond with h | h
          · left; omega
          · right; rwa [osv_modB _ _ _ h1 h2])
        simpa [osv_ent] using this

/-! ## The main loop -/

/-- The start of task `t` (bits). -/
def osv_sS (y : Str) (t : ℕ) : Str := (seg (jsv_yd t y)).1.reverse

/-- The end of task `t` (bits). -/
def osv_sE (J : List (List SatSym)) (y : Str) (t : ℕ) : Str := osv_E (osv_sS y t) (J.getD t [])

/-- The history after `t` tasks. -/
def osv_hist (J : List (List SatSym)) (y : Str) : ℕ → List (Str × Str)
  | 0 => []
  | t + 1 => (osv_sS y t, osv_sE J y t) :: osv_hist J y t

theorem osv_hist_length (J : List (List SatSym)) (y : Str) (t : ℕ) :
    (osv_hist J y t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [osv_hist, ih]

theorem osv_ent_hist (J : List (List SatSym)) (y : Str) : ∀ (t k : ℕ), k < t →
    osv_ent (osv_hist J y t) k = (osv_sS y (t - 1 - k), osv_sE J y (t - 1 - k))
  | 0, k, h => absurd h (Nat.not_lt_zero _)
  | t + 1, 0, _ => by simp [osv_ent, osv_hist]
  | t + 1, k + 1, h => by
    have := osv_ent_hist J y t k (by omega)
    simp only [osv_ent, osv_hist, List.getD_cons_succ] at this ⊢
    rw [this, show t + 1 - 1 - (k + 1) = t - 1 - k by omega]

theorem osv_yd_succ : ∀ (t : ℕ) (y : Str), jsv_yd (t + 1) y = (seg (jsv_yd t y)).2
  | 0, _ => rfl
  | t + 1, y => by
    show jsv_yd (t + 1) (seg y).2 = _
    rw [osv_yd_succ t (seg y).2]; rfl

/-- The condition on task `t` (`M = |MM|`). -/
def osv_cond (J : List (List SatSym)) (y D MM : Str) (t : ℕ) : Prop :=
  kv_leF true (osv_sE J y t) D = true ∧ ∀ k < t,
    (k < t % MM.length ∨ (k + 1) % MM.length = 0) →
      osv_dj (osv_sS y t) (osv_sE J y t) (osv_sS y (t - 1 - k)) (osv_sE J y (t - 1 - k)) = true

theorem osv_mod_succ (t M : ℕ) (hM : 0 < M) :
    (t + 1) % M = if t % M + 1 = M then 0 else t % M + 1 := by
  have h1 := Nat.mod_add_div t M
  have h2 := Nat.mod_lt t hM
  conv_lhs => rw [← h1]
  rw [show t % M + M * (t / M) + 1 = (t % M + 1) + M * (t / M) by ring, Nat.add_mul_mod_self_left]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem osv_go_iff (J : List (List SatSym)) (y D MM : Str)
    (hM : 0 < J.length → 1 ≤ MM.length) : ∀ (d t : ℕ) (P B : Str), t + d = J.length →
    P.length = t % MM.length → B.length = MM.length - t % MM.length →
    (osv_go D MM (osv_hist J y t) P B (J.drop t) (jsv_yd t y) = true ↔
      ∀ t', t ≤ t' → t' < J.length → osv_cond J y D MM t')
  | 0, t, P, B, ht, _, _ => by
    rw [show J.drop t = [] by simp; omega, osv_go]
    simp only [true_iff]; intro t' h1 h2; omega
  | d + 1, t, P, B, ht, hP, hB => by
    have htn : t < J.length := by omega
    have hM1 := hM (by omega)
    have hmod := Nat.mod_lt t (show 0 < MM.length by omega)
    rw [List.drop_eq_getElem_cons htn, osv_go]
    have hE : osv_E (seg (jsv_yd t y)).1.reverse J[t] = osv_sE J y t := by
      unfold osv_sE osv_sS; rw [List.getD_eq_getElem _ _ htn]
    rw [hE]
    have hH : ((seg (jsv_yd t y)).1.reverse, osv_sE J y t) :: osv_hist J y t =
        osv_hist J y (t + 1) := rfl
    rw [hH, ← osv_yd_succ]
    have hPB : (if B.tail = [] then ([] : Str) else true :: P).length = (t + 1) % MM.length ∧
        (if B.tail = [] then MM else B.tail).length = MM.length - (t + 1) % MM.length := by
      rw [osv_mod_succ t _ (by omega)]
      have hBt : B.tail.length = B.length - 1 := by simp
      by_cases hb : B.tail = []
      · rw [if_pos hb, if_pos hb, if_pos (by rw [hb] at hBt; simp at hBt; omega)]
        simp
      · have : B.tail.length ≠ 0 := fun e => hb (List.length_eq_zero_iff.1 e)
        rw [if_neg hb, if_neg hb, if_neg (by omega)]
        simp only [List.length_cons]; omega
    rw [Bool.and_eq_true, Bool.and_eq_true,
      osv_go_iff J y D MM hM d (t + 1) _ _ (by omega) hPB.1 hPB.2,
      osv_walk_iff _ _ MM (osv_hist J y t) P MM (by omega) le_rfl, osv_hist_length]
    simp only [Nat.add_sub_cancel, hP]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ t' ht1 ht2
      by_cases heq : t' = t
      · rw [heq]
        refine ⟨h1, fun k hk hc => ?_⟩
        have := h2 k hk hc
        rwa [osv_ent_hist J y t k hk] at this
      · exact h3 t' (by omega) ht2
    · intro h
      obtain ⟨h1, h2⟩ := h t le_rfl htn
      refine ⟨⟨h1, fun k hk hc => ?_⟩, fun t' ht1 ht2 => h t' (by omega) ht2⟩
      rw [osv_ent_hist J y t k hk]
      exact h2 k hk hc

theorem osv_res_iff (w : List SatSym) (y : Str) :
    osv_res w y = true ↔ ∃ mr dr J, clauses w = mr :: dr :: J ∧
      ∀ t < J.length, osv_cond J y (sv_bits dr) (osv_MM mr J) t := by
  unfold osv_res
  rcases hcw : clauses w with _ | ⟨mr, _ | ⟨dr, J⟩⟩
  · simp
  · simp
  · have hM : 0 < J.length → 1 ≤ (osv_MM mr J).length := by
      intro hJ
      unfold osv_MM; split_ifs with h
      · obtain ⟨r, J', rfl⟩ := List.exists_cons_of_length_pos hJ
        rw [enc_cons]; simp; omega
      · simp [sv_bits]; exact List.length_pos_of_ne_nil h
    have := osv_go_iff J y (sv_bits dr) (osv_MM mr J) hM J.length 0 [] (osv_MM mr J)
      (by omega) (by simp) (by simp)
    simp only [osv_hist, List.drop_zero, jsv_yd] at this
    rw [this]
    constructor
    · intro h; exact ⟨mr, dr, J, rfl, fun t ht => h t (Nat.zero_le _) ht⟩
    · rintro ⟨mr', dr', J', he, h⟩
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact fun t _ ht => h t ht

end Pnp.Karp.OpenShop
