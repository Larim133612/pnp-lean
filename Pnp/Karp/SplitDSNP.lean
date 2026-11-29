import Pnp.Karp.SplitDSVerB
import Pnp.Karp.HamNP

/-!
# Split DOMINATING SET ∈ NP (official definition)

The checking relation is `sdv_vres w y = true` (`Pnp/Karp/SplitDSVerB.lean`): with
`clauses w = kr :: rows`, `n = |rows|`, the first `n` bits of `y` (padded, `C = hv_tk n y`) are
the colours (`true`: the clique part), checked for all pairs by `sdv_cres`, and the rest
`y.drop n` is a DOMINATING SET certificate (`dsv_vres`, `Pnp/Karp/DomSetNP.lean`).

* `sdv_adj_iff`: the two scans with one-hot vectors compute `dAdj`;
* `sdv_cres_iff`: the characterization of the split check;
* `sdv_vres_pad`: `dsv_vres` only reads the first `n` certificate bits;
* `sdsLang_iff`: `SDSLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ sdv_vres w y`;
* `sds_in_np`: `SDSLang ∈ NP`.
-/

namespace Pnp.Karp.SplitDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## One-hot vectors and adjacency -/

theorem sdv_e_getD : ∀ (u i : ℕ), (sdv_e u).getD i false = decide (i = u)
  | 0, 0 => rfl
  | 0, i + 1 => by simp [sdv_e]
  | u + 1, 0 => by rw [sdv_e_succ]; simp
  | u + 1, i + 1 => by rw [sdv_e_succ, hv_getD_cons_succ, sdv_e_getD u i]; simp

theorem sdv_goS_iff (L : List (List SatSym)) (u v : ℕ) :
    hv_goS (sdv_e v) L (false :: sdv_e u) = true ↔
      (L.tail.getD u []).getD v zero = pos := by
  rw [hv_goS_iff]
  constructor
  · rintro ⟨i, j, h1, h2, h3⟩
    rcases i with _ | i
    · simp at h1
    · rw [hv_getD_cons_succ, sdv_e_getD, decide_eq_true_eq] at h1
      rw [sdv_e_getD, decide_eq_true_eq] at h2
      subst h1 h2
      cases L with
      | nil => simp at h3
      | cons r L => simpa using h3
  · intro h
    refine ⟨u + 1, v, by rw [hv_getD_cons_succ, sdv_e_getD]; simp, by rw [sdv_e_getD]; simp, ?_⟩
    cases L with
    | nil => simp at h
    | cons r L => simpa using h

theorem sdv_adj_iff (L : List (List SatSym)) (u v : ℕ) :
    sdv_adj L (sdv_e u) (sdv_e v) = true ↔ dAdj L.tail u v := by
  rw [sdv_adj, Bool.or_eq_true, sdv_goS_iff, sdv_goS_iff, dAdj]

/-! ## The loops -/

theorem sdv_bad_false (cu cv d h : Bool) :
    sdv_bad cu cv d h = false ↔ ((cu = true ∧ cv = true ∧ d = false) → h = true) ∧
      ((cu = false ∧ cv = false) → h = false) := by
  cases cu <;> cases cv <;> cases d <;> cases h <;> simp [sdv_bad]

theorem sdv_inOk_iff (L : List (List SatSym)) (X : Str) (cu : Bool) : ∀ (k v : ℕ) (XC P : Str),
    sdv_inOk L X cu k v XC P = true ↔ ∀ i < k,
      sdv_bad cu (P.getD i false) (XC.getD i false) (sdv_adj L X (sdv_e (v + i))) = false
  | 0, v, XC, P => by simp [sdv_inOk]
  | k + 1, v, XC, P => by
    rw [sdv_inOk, Bool.and_eq_true, sdv_inOk_iff L X cu k (v + 1) XC.tail P.tail,
      Bool.not_eq_true']
    have h0 : ∀ Z : Str, Z.headD false = Z.getD 0 false := fun Z => by cases Z <;> rfl
    rw [h0, h0]
    simp only [hv_getD_tail]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with _ | i
      · simpa using h1
      · have := h2 i (by omega)
        rwa [show v + 1 + i = v + (i + 1) by omega] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      rw [show v + 1 + i = v + (i + 1) by omega]
      exact h (i + 1) (by omega)

theorem sdv_outOk_iff (L : List (List SatSym)) (C : Str) (n : ℕ) : ∀ (k u : ℕ) (F : Str),
    sdv_outOk L C n k u F = true ↔ ∀ i < k,
      sdv_inOk L (sdv_e (u + i)) (F.getD i false) n 0 (sdv_e (u + i)) C = true
  | 0, u, F => by simp [sdv_outOk]
  | k + 1, u, F => by
    rw [sdv_outOk, Bool.and_eq_true, sdv_outOk_iff L C n k (u + 1) F.tail]
    have h0 : F.headD false = F.getD 0 false := by cases F <;> rfl
    rw [h0]
    simp only [hv_getD_tail]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with _ | i
      · simpa using h1
      · have := h2 i (by omega)
        rwa [show u + 1 + i = u + (i + 1) by omega] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      rw [show u + 1 + i = u + (i + 1) by omega]
      exact h (i + 1) (by omega)

theorem sdv_cres_iff (L : List (List SatSym)) (y : Str) :
    sdv_cres L y = true ↔ ∀ u < L.length - 1, ∀ v < L.length - 1,
      ((hv_tk (L.length - 1) y).getD u false = true →
        (hv_tk (L.length - 1) y).getD v false = true → u ≠ v → dAdj L.tail u v) ∧
      ((hv_tk (L.length - 1) y).getD u false = false →
        (hv_tk (L.length - 1) y).getD v false = false → ¬ dAdj L.tail u v) := by
  unfold sdv_cres sdv_col
  set n := L.length - 1
  set C := hv_tk n y
  rw [sdv_outOk_iff]
  simp only [Nat.zero_add, sdv_inOk_iff, sdv_bad_false, sdv_e_getD]
  constructor
  · intro h u hu v hv
    obtain ⟨h1, h2⟩ := h u hu v hv
    refine ⟨fun a b c => (sdv_adj_iff L u v).1 (h1 ⟨a, b, by simpa [eq_comm] using c⟩),
      fun a b c => ?_⟩
    have := h2 ⟨a, b⟩
    rw [(sdv_adj_iff L u v).2 c] at this
    exact Bool.noConfusion this
  · intro h u hu v hv
    obtain ⟨h1, h2⟩ := h u hu v hv
    refine ⟨fun ⟨a, b, c⟩ => (sdv_adj_iff L u v).2 (h1 a b (by simpa [eq_comm] using c)),
      fun ⟨a, b⟩ => ?_⟩
    cases hx : sdv_adj L (sdv_e u) (sdv_e v)
    · rfl
    · exact absurd ((sdv_adj_iff L u v).1 hx) (h2 a b)

/-! ## The DOMINATING SET part reads `n` bits -/

theorem sdv_pad_pad : ∀ (n : ℕ) (R : Str), hsv_pad (hsv_pad R n) n = hsv_pad R n
  | 0, _ => rfl
  | n + 1, R => by
    show (hsv_pad R (n + 1)).headD false :: hsv_pad (hsv_pad R (n + 1)).tail n = _
    rw [show (hsv_pad R (n + 1)).tail = hsv_pad R.tail n from rfl, sdv_pad_pad n R.tail]
    rfl

theorem sdv_dm_pad : ∀ (rows : List (List SatSym)) (R D : Str),
    dsv_dm rows (hsv_pad R rows.length) D = dsv_dm rows R D
  | [], _, _ => rfl
  | r :: rows, R, D => by
    show dsv_dm rows (hsv_pad R.tail rows.length) _ = dsv_dm rows R.tail _
    rw [sdv_dm_pad rows R.tail]
    rfl

theorem sdv_vres_pad (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hc : clauses w = kr :: rows) (y : Str) :
    dsv_vres w (hsv_pad y rows.length) = dsv_vres w y := by
  unfold dsv_vres
  rw [hc]
  simp only [sdv_pad_pad, sdv_dm_pad]

/-! ## Short certificates -/

theorem sdsLang_iff (w : List SatSym) :
    SDSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ sdv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold SDSLang sdv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [DSLang, hc, dsv_vres]
  · rw [hc] at hcl
    simp only [List.length_cons] at hcl
    simp only [Bool.and_eq_true, sdv_cres_iff, List.length_cons, Nat.add_sub_cancel,
      List.tail_cons]
    set n := rows.length
    constructor
    · rintro ⟨⟨c, hcl1, hcl2⟩, hds⟩
      obtain ⟨y0, hy0l, hy0⟩ := (dsv_dsLang_iff w).1 hds
      let y : Str := (List.range n).map c ++ y0
      have hl1 : ((List.range n).map c).length = n := by simp
      have hC : ∀ u < n, (hv_tk n y).getD u false = c u := by
        intro u hu
        rw [hv_getD_tk, List.getD_append _ _ _ _ (by rw [hl1]; exact hu)]
        simp [hu, List.getD_eq_getElem?_getD]
      refine ⟨y, ?_, fun u hu v hv => ?_, ?_⟩
      · simp only [y, List.length_append, hl1]
        have : 2 * w.length ≤ w.length * w.length + 1 := by nlinarith
        rw [sq]; omega
      · rw [hC u hu, hC v hv]
        exact ⟨fun a b d => hcl1 u hu v hv d a b, fun a b => hcl2 u hu v hv a b⟩
      · rw [show y.drop n = y0 from List.drop_left' hl1]
        exact hy0
    · rintro ⟨y, -, hok, hds⟩
      refine ⟨⟨fun u => (hv_tk n y).getD u false, fun u hu v hv d a b => (hok u hu v hv).1 a b d,
        fun u hu v hv a b => (hok u hu v hv).2 a b⟩, ?_⟩
      refine (dsv_dsLang_iff w).2 ⟨hsv_pad (y.drop n) n, ?_, ?_⟩
      · rw [hsv_pad_length]; omega
      · rw [sdv_vres_pad w kr rows hc]; exact hds

/-! ## Transfer to the official class -/

/-- **Split DOMINATING SET ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem sds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      SDSLang := by
  classical
  have hrun := fun z => ((sdv_exec_ver z).mono (sdv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg sdv_ver) (tb 15 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg sdv_ver, 15, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => sdv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => sdv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [sdsLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.SplitDS
