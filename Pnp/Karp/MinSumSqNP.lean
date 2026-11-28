import Pnp.Karp.MinSumSqVer
import Pnp.Karp.BinPackUNP

/-!
# Unary MINIMUM SUM OF SQUARES ∈ NP (official definition)

The checking relation is `msv_vres w y = true` (`Pnp/Karp/MinSumSqVer.lean`).  As for unary
BIN PACKING (`Pnp/Karp/BinPackUNP.lean`), groupings are labelled item lists with the unary
group sums `tpuv_ls`:

* `msv_fwd`: the certificate `bpv_cert` of a grouping is accepted when its sum of squares is
  within the budget;
* `msv_bwd`: an accepted certificate yields such a grouping (`bpv_lab`);
* `msv_lang_iff`: `MSSLang w ↔ ∃ y, |y| ≤ |w|² ∧ msv_vres w y`;
* `mss_in_np`: `MSSLang ∈ NP`.
-/

namespace Pnp.Karp.MinSumSq

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU Pnp.Karp.BinPackU

/-- The sum of the squared group totals of the groups `b₀ + g`, `g < k`. -/
def msv_sq2 (L : List (List SatSym × ℕ)) (b₀ k : ℕ) : ℕ :=
  ((List.range k).map fun g => tpuv_ls L (b₀ + g) ^ 2).sum

theorem msv_sq2_succ (L : List (List SatSym × ℕ)) (b₀ k : ℕ) :
    msv_sq2 L b₀ (k + 1) = tpuv_ls L b₀ ^ 2 + msv_sq2 L (b₀ + 1) k := by
  unfold msv_sq2
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
  congr 2
  refine List.map_congr_left fun g _ => ?_
  simp only [comp_apply]; congr 2; omega

theorem msv_sq2_congr (L L' : List (List SatSym × ℕ)) (b₀ k : ℕ)
    (h : ∀ g < k, tpuv_ls L (b₀ + g) = tpuv_ls L' (b₀ + g)) : msv_sq2 L b₀ k = msv_sq2 L' b₀ k := by
  unfold msv_sq2
  congr 1
  refine List.map_congr_left fun g hg => ?_
  rw [h g (List.mem_range.1 hg)]

/-! ## Grouping → certificate -/

theorem msv_fwd : ∀ (k b₀ c : ℕ) (L : List (List SatSym × ℕ)),
    (∀ p ∈ L, b₀ ≤ p.2 ∧ p.2 < b₀ + k) → msv_sq2 L b₀ k ≤ c →
    msv_go c k (L.map Prod.fst) (bpv_cert b₀ k L) = true
  | 0, b₀, c, L, h1, _ => by
    rcases L with _ | ⟨p, L⟩
    · simp [msv_go]
    · have := h1 p (by simp); omega
  | k + 1, b₀, c, L, h1, h2 => by
    simp only [msv_go, bpv_cert, Bool.and_eq_true]
    rw [bpv_U_cert, bpv_rest_cert]
    simp only [tpuv_sel_cert]
    rw [msv_sq2_succ] at h2
    have e : msv_sq2 (L.filter (fun p => !decide (p.2 = b₀))) (b₀ + 1) k =
        msv_sq2 L (b₀ + 1) k :=
      msv_sq2_congr _ _ _ _ fun g _ => tpuv_ls_filter b₀ L _ (by omega)
    refine ⟨?_, msv_fwd k (b₀ + 1) _ _ ?_ ?_⟩
    · rw [decide_eq_true_eq, ← pow_two]; omega
    · intro p hp
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      have := h1 p hp.1
      omega
    · rw [e, ← pow_two]; omega

/-! ## Certificate → grouping -/

theorem msv_bwd : ∀ (k c : ℕ) (rows : List (List SatSym)) (R : Str),
    msv_go c k rows R = true →
    ∃ L : List (List SatSym × ℕ), L.map Prod.fst = rows ∧ (∀ p ∈ L, p.2 < k) ∧
      msv_sq2 L 0 k ≤ c
  | 0, c, rows, R, h => by
    have : rows = [] := by simpa [msv_go] using h
    subst this
    exact ⟨[], rfl, by simp, by simp [msv_sq2]⟩
  | k + 1, c, rows, R, h => by
    simp only [msv_go, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨L', h1, h2, h3⟩ := msv_bwd k _ _ _ h.2
    obtain ⟨g1, g2, -, -⟩ := bpv_lab_spec k rows R L' h1 h2
    obtain ⟨g3, g4⟩ := tpuv_lab_ls rows R L' h1
    refine ⟨_, g1, g2, ?_⟩
    rw [msv_sq2_succ, g3]
    have e : msv_sq2 (bpv_lab rows R L') (0 + 1) k = msv_sq2 L' 0 k := by
      unfold msv_sq2; congr 1
      refine List.map_congr_left fun g _ => ?_
      rw [show 0 + 1 + g = g + 1 by omega, g4, Nat.zero_add]
    rw [e, pow_two]
    omega

/-! ## The language -/

theorem msv_vres_iff (w : List SatSym) (y : Str) :
    msv_vres w y = true ↔ ∃ items Kv Jv, clauses w = items ++ [Kv, Jv] ∧
      msv_go Jv.length Kv.length items y = true := by
  unfold msv_vres
  have key : ∀ items Kv Jv, clauses w = items ++ [Kv, Jv] →
      (clauses w).reverse = Jv :: Kv :: items.reverse := by
    intro items Kv Jv h; rw [h]; simp
  rcases h : (clauses w).reverse with _ | ⟨Jv, _ | ⟨Kv, rr⟩⟩
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro items Kv Jv hc; rw [key items Kv Jv hc] at h; simp at h
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro items Kv Jv hc; rw [key items Kv Jv hc] at h; simp at h
  · constructor
    · intro hg
      exact ⟨rr.reverse, Kv, Jv, by rw [← List.reverse_reverse (clauses w), h]; simp, hg⟩
    · rintro ⟨items, Kv', Jv', hc, hg⟩
      rw [key items Kv' Jv' hc] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa using hg

theorem msv_sqSum_labF (items : List (List SatSym)) (f : ℕ → ℕ) (K : ℕ) :
    sqSum items f K = msv_sq2 (bpv_labF items f) 0 K := by
  unfold sqSum msv_sq2
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [tpuv_unSum_labF, Nat.zero_add]

theorem msv_lang_iff (w : List SatSym) :
    MSSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ msv_vres w y = true := by
  constructor
  · rintro ⟨items, Kv, Jv, hc, f, hf, hb⟩
    set L := bpv_labF items f
    refine ⟨bpv_cert 0 Kv.length L, ?_, (msv_vres_iff w _).2 ⟨items, Kv, Jv, hc, ?_⟩⟩
    · have h1 := bpv_cert_length Kv.length 0 L
      have hL : L.length = items.length := by
        rw [← List.length_map (f := Prod.fst), bpv_labF_fst]
      have h2 := length_clauses_le w
      have h3 := sum_length_le (clauses w)
      have h4 := length_trunc_le w
      have hkr : Kv.length ≤ ((clauses w).map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (by rw [hc]; simp))
      rw [hc] at h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h2
      unfold trunc at h4
      have : Kv.length * L.length ≤ w.length * w.length :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two]; omega
    · have := msv_fwd Kv.length 0 Jv.length L
        (fun p hp => ⟨Nat.zero_le _, by simpa using bpv_labF_lt _ items f hf p hp⟩)
        (by rw [← msv_sqSum_labF]; exact hb)
      rwa [bpv_labF_fst] at this
  · rintro ⟨y, -, hy⟩
    obtain ⟨items, Kv, Jv, hc, hg⟩ := (msv_vres_iff w y).1 hy
    obtain ⟨L, h1, h2, h3⟩ := msv_bwd Kv.length Jv.length items y hg
    subst h1
    refine ⟨L.map Prod.fst, Kv, Jv, hc, fun i => (L.getD i ([], 0)).2, ?_, ?_⟩
    · intro i hi
      rw [List.length_map] at hi
      show (L.getD i ([], 0)).2 < _
      rw [List.getD_eq_getElem _ _ hi]
      exact h2 _ (List.getElem_mem hi)
    · rw [msv_sqSum_labF, bpv_labF_getD]
      exact h3

/-! ## Transfer to the official class -/

/-- **Unary MINIMUM SUM OF SQUARES ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem mss_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MSSLang := by
  classical
  have hrun := fun z => ((msv_exec_ver z).mono (msv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg msv_ver) (tb 8 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg msv_ver, 8, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => msv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => msv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [msv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.MinSumSq
