import Pnp.Karp.RCSVer
import Pnp.Karp.BinPackUNP

/-!
# Unary RESOURCE CONSTRAINED SCHEDULING ∈ NP (official definition)

The checking relation is `rcv_vres w y = true` (`Pnp/Karp/RCSVer.lean`).  As for unary BIN
PACKING (`Pnp/Karp/BinPackUNP.lean`), schedules are handled as labelled task lists, with the
unary slot sums `tpuv_ls` and the slot counts `rcv_lc`:

* `rcv_fwd`: the certificate `bpv_cert` of a schedule is accepted;
* `rcv_bwd`: an accepted certificate yields a schedule (`bpv_lab`);
* `rcv_lang_iff`: `RCSLang w ↔ ∃ y, |y| ≤ |w|² ∧ rcv_vres w y`;
* `rcs_in_np`: `RCSLang ∈ NP`.
-/

namespace Pnp.Karp.RCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU Pnp.Karp.BinPackU

/-! ## Counts of labelled lists -/

/-- The number of items with label `b`. -/
def rcv_lc : List (List SatSym × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: L, b => (if p.2 = b then 1 else 0) + rcv_lc L b

theorem rcv_sel_cert (b₀ : ℕ) (R' : Str) : ∀ L : List (List SatSym × ℕ),
    rcv_c (L.map Prod.fst) (L.map (fun p => decide (p.2 = b₀)) ++ R') = rcv_lc L b₀
  | [] => by simp [rcv_c, rcv_lc]
  | p :: L => by
    have ih := rcv_sel_cert b₀ R' L
    by_cases h : p.2 = b₀ <;> simp [rcv_c, rcv_lc, h, ih]

theorem rcv_lc_filter (b₀ : ℕ) : ∀ (L : List (List SatSym × ℕ)) (b : ℕ), b ≠ b₀ →
    rcv_lc (L.filter (fun p => !decide (p.2 = b₀))) b = rcv_lc L b
  | [], _, _ => by simp [rcv_lc]
  | p :: L, b, hb => by
    have ih := rcv_lc_filter b₀ L b hb
    by_cases h : p.2 = b₀
    · have : p.2 ≠ b := by omega
      simp [rcv_lc, h, ih]
      intro e; exfalso; omega
    · simp [rcv_lc, h, ih]

theorem rcv_lab_lc : ∀ (rows : List (List SatSym)) (R : Str)
    (L' : List (List SatSym × ℕ)), L'.map Prod.fst = bpv_U rows R →
    rcv_lc (bpv_lab rows R L') 0 = rcv_c rows R ∧
      ∀ b, rcv_lc (bpv_lab rows R L') (b + 1) = rcv_lc L' b
  | [], R, L', hL => by
    have : L' = [] := by simpa [bpv_U] using hL
    subst this
    simp [bpv_lab, rcv_lc, rcv_c]
  | r :: rs, R, L', hL => by
    by_cases h : R.headD false = true
    · have h' : R.head?.getD false = true := by simpa using h
      simp only [bpv_U, h, if_true] at hL
      obtain ⟨h3, h4⟩ := rcv_lab_lc rs R.tail L' hL
      refine ⟨by simp [bpv_lab, h', rcv_lc, rcv_c, h3], ?_⟩
      intro b
      simp [bpv_lab, h', rcv_lc, h4]
    · have h' : R.head?.getD false = false := by simpa using h
      simp only [bpv_U, h, Bool.false_eq_true, if_false] at hL
      rcases L' with _ | ⟨q, L''⟩
      · simp at hL
      · simp only [List.map_cons, List.cons.injEq] at hL
        obtain ⟨hq, hL⟩ := hL
        obtain ⟨h3, h4⟩ := rcv_lab_lc rs R.tail L'' hL
        refine ⟨by simp [bpv_lab, h', rcv_lc, rcv_c, h3], ?_⟩
        intro b
        simp [bpv_lab, h', rcv_lc, h4]

theorem rcv_slotCnt_labF : ∀ (rows : List (List SatSym)) (f : ℕ → ℕ) (b : ℕ),
    slotCnt rows f b = rcv_lc (bpv_labF rows f) b
  | [], f, b => rfl
  | r :: rs, f, b => by simp [slotCnt, bpv_labF, rcv_lc, rcv_slotCnt_labF rs]

/-! ## Schedule → certificate -/

theorem rcv_fwd (p c : ℕ) : ∀ (k b₀ : ℕ) (L : List (List SatSym × ℕ)),
    (∀ q ∈ L, b₀ ≤ q.2 ∧ q.2 < b₀ + k) →
    (∀ b, b₀ ≤ b → b < b₀ + k → rcv_lc L b ≤ p ∧ tpuv_ls L b ≤ c) →
    rcv_go p c k (L.map Prod.fst) (bpv_cert b₀ k L) = true
  | 0, b₀, L, h1, _ => by
    rcases L with _ | ⟨q, L⟩
    · simp [rcv_go]
    · have := h1 q (by simp); omega
  | k + 1, b₀, L, h1, h2 => by
    simp only [rcv_go, bpv_cert, Bool.and_eq_true]
    rw [bpv_U_cert, bpv_rest_cert]
    refine ⟨⟨?_, ?_⟩, rcv_fwd p c k (b₀ + 1) _ ?_ ?_⟩
    · rw [decide_eq_true_eq, rcv_sel_cert]
      exact (h2 b₀ le_rfl (by omega)).1
    · rw [decide_eq_true_eq, tpuv_sel_cert]
      exact (h2 b₀ le_rfl (by omega)).2
    · intro q hq
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hq
      have := h1 q hq.1
      omega
    · intro b hb1 hb2
      rw [rcv_lc_filter b₀ L b (by omega), tpuv_ls_filter b₀ L b (by omega)]
      exact h2 b (by omega) (by omega)

/-! ## Certificate → schedule -/

theorem rcv_bwd (p c : ℕ) : ∀ (k : ℕ) (rows : List (List SatSym)) (R : Str),
    rcv_go p c k rows R = true →
    ∃ L : List (List SatSym × ℕ), L.map Prod.fst = rows ∧ (∀ q ∈ L, q.2 < k) ∧
      ∀ b < k, rcv_lc L b ≤ p ∧ tpuv_ls L b ≤ c
  | 0, rows, R, h => by
    have : rows = [] := by simpa [rcv_go] using h
    subst this
    exact ⟨[], rfl, by simp, fun b hb => by omega⟩
  | k + 1, rows, R, h => by
    simp only [rcv_go, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨L', h1, h2, h3⟩ := rcv_bwd p c k _ _ h.2
    obtain ⟨g1, g2, -, -⟩ := bpv_lab_spec k rows R L' h1 h2
    obtain ⟨g3, g4⟩ := tpuv_lab_ls rows R L' h1
    obtain ⟨g5, g6⟩ := rcv_lab_lc rows R L' h1
    refine ⟨_, g1, g2, fun b hb => ?_⟩
    rcases b with _ | b
    · rw [g3, g5]; exact h.1
    · rw [g4, g6]; exact h3 b (by omega)

/-! ## The language -/

theorem rcv_vres_iff (w : List SatSym) (y : Str) :
    rcv_vres w y = true ↔ ∃ items Pv Bv Dv, clauses w = items ++ [Pv, Bv, Dv] ∧
      rcv_go Pv.length Bv.length Dv.length items y = true := by
  unfold rcv_vres
  have key : ∀ items Pv Bv Dv, clauses w = items ++ [Pv, Bv, Dv] →
      (clauses w).reverse = Dv :: Bv :: Pv :: items.reverse := by
    intro items Pv Bv Dv h; rw [h]; simp
  rcases h : (clauses w).reverse with _ | ⟨Dv, _ | ⟨Bv, _ | ⟨Pv, rr⟩⟩⟩
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro items Pv Bv Dv hc; rw [key items Pv Bv Dv hc] at h; simp at h
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro items Pv Bv Dv hc; rw [key items Pv Bv Dv hc] at h; simp at h
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro items Pv Bv Dv hc; rw [key items Pv Bv Dv hc] at h; simp at h
  · constructor
    · intro hg
      exact ⟨rr.reverse, Pv, Bv, Dv, by rw [← List.reverse_reverse (clauses w), h]; simp, hg⟩
    · rintro ⟨items, Pv', Bv', Dv', hc, hg⟩
      rw [key items Pv' Bv' Dv' hc] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simpa using hg

theorem rcv_lang_iff (w : List SatSym) :
    RCSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ rcv_vres w y = true := by
  constructor
  · rintro ⟨items, Pv, Bv, Dv, hc, f, hf, hb⟩
    set L := bpv_labF items f
    refine ⟨bpv_cert 0 Dv.length L, ?_, (rcv_vres_iff w _).2 ⟨items, Pv, Bv, Dv, hc, ?_⟩⟩
    · have h1 := bpv_cert_length Dv.length 0 L
      have hL : L.length = items.length := by
        rw [← List.length_map (f := Prod.fst), bpv_labF_fst]
      have h2 := length_clauses_le w
      have h3 := sum_length_le (clauses w)
      have h4 := length_trunc_le w
      have hD : Dv.length ≤ ((clauses w).map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (by rw [hc]; simp))
      rw [hc] at h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h2
      unfold trunc at h4
      have : Dv.length * L.length ≤ w.length * w.length :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two]; omega
    · have := rcv_fwd Pv.length Bv.length Dv.length 0 L
        (fun q hq => ⟨Nat.zero_le _, by simpa using bpv_labF_lt _ items f hf q hq⟩)
        (fun b _ hb' => by
          rw [← tpuv_unSum_labF, ← rcv_slotCnt_labF]; exact hb b (by omega))
      rwa [bpv_labF_fst] at this
  · rintro ⟨y, -, hy⟩
    obtain ⟨items, Pv, Bv, Dv, hc, hg⟩ := (rcv_vres_iff w y).1 hy
    obtain ⟨L, h1, h2, h3⟩ := rcv_bwd Pv.length Bv.length Dv.length items y hg
    subst h1
    refine ⟨L.map Prod.fst, Pv, Bv, Dv, hc, fun i => (L.getD i ([], 0)).2, ?_, ?_⟩
    · intro i hi
      rw [List.length_map] at hi
      show (L.getD i ([], 0)).2 < _
      rw [List.getD_eq_getElem _ _ hi]
      exact h2 _ (List.getElem_mem hi)
    · intro b hb
      rw [tpuv_unSum_labF, rcv_slotCnt_labF, bpv_labF_getD]
      exact h3 b hb

/-! ## Transfer to the official class -/

/-- **Unary RESOURCE CONSTRAINED SCHEDULING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem rcs_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      RCSLang := by
  classical
  have hrun := fun z => ((rcv_exec_ver z).mono (rcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg rcv_ver) (tb 8 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg rcv_ver, 8, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => rcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => rcv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [rcv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.RCS
