import Pnp.Karp.BipDSVerB

/-!
# Bipartite DOMINATING SET ∈ NP (official definition)

The checking relation is `bdv_vres w y = true` (`Pnp/Karp/BipDSVerB.lean`): with `n` the
number of graph rows (`clauses w = kr :: rows`), the first `n` bits of `y` (padded,
`C = hsv_pad y n`) are a colouring, proper iff `bdv_ok C rows C`, and the rest `y.drop n` is a
DOMINATING SET certificate (`dsv_vres`, `Pnp/Karp/DomSetNP.lean`).

* `bdv_ok_iff`: the characterization of the colouring check;
* `bdv_vres_pad`: `dsv_vres` only reads the first `n` certificate bits;
* `bdsLang_iff`: `BDSLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ bdv_vres w y`;
* `bds_in_np`: `BDSLang ∈ NP`.
-/

namespace Pnp.Karp.BipDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## The DOMINATING SET part reads `n` bits -/

theorem bdv_pad_pad : ∀ (n : ℕ) (R : Str), hsv_pad (hsv_pad R n) n = hsv_pad R n
  | 0, _ => rfl
  | n + 1, R => by
    show (hsv_pad R (n + 1)).headD false :: hsv_pad (hsv_pad R (n + 1)).tail n = _
    rw [show (hsv_pad R (n + 1)).tail = hsv_pad R.tail n from rfl, bdv_pad_pad n R.tail]
    rfl

theorem bdv_dm_pad : ∀ (rows : List (List SatSym)) (R D : Str),
    dsv_dm rows (hsv_pad R rows.length) D = dsv_dm rows R D
  | [], _, _ => rfl
  | r :: rows, R, D => by
    show dsv_dm rows (hsv_pad R.tail rows.length) _ = dsv_dm rows R.tail _
    rw [bdv_dm_pad rows R.tail]
    rfl

theorem bdv_vres_pad (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hc : clauses w = kr :: rows) (y : Str) :
    dsv_vres w (hsv_pad y rows.length) = dsv_vres w y := by
  unfold dsv_vres
  rw [hc]
  simp only [bdv_pad_pad, bdv_dm_pad]

/-! ## The colouring check -/

theorem bdv_map_getD (C : Str) (c : Bool) (p : ℕ) :
    (C.map (· == c)).getD p false = true ↔ p < C.length ∧ C.getD p false = c := by
  rcases Nat.lt_or_ge p C.length with h | h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, show ¬ p < C.length by omega]

theorem bdv_ok_iff (C : Str) : ∀ (rows : List (List SatSym)) (S : Str),
    bdv_ok C rows S = true ↔ ∀ u < rows.length, ∀ v < C.length,
      (rows.getD u []).getD v zero = pos → C.getD v false ≠ S.getD u false
  | [], S => by simp [bdv_ok]
  | r :: rows, S => by
    rw [bdv_ok, Bool.and_eq_true, bdv_ok_iff C rows S.tail, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, hsv_hit_iff]
    have hS0 : S.headD false = S.getD 0 false := by cases S <;> rfl
    have hS : ∀ u, S.tail.getD u false = S.getD (u + 1) false := by
      intro u; cases S <;> simp
    simp only [bdv_map_getD, hS, hS0]
    constructor
    · rintro ⟨h0, h1⟩ u hu v hv he
      rcases u with _ | u
      · exact fun hc => h0 ⟨v, ⟨hv, hc⟩, he⟩
      · exact h1 u (by simpa using hu) v hv he
    · intro h
      refine ⟨fun ⟨v, ⟨hv, hc⟩, he⟩ => h 0 (by simp) v hv he hc,
        fun u hu v hv he => h (u + 1) (by simpa using hu) v hv he⟩

/-! ## Short certificates -/

theorem bdsLang_iff (w : List SatSym) :
    BDSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ bdv_vres w y = true := by
  have hcl := length_clauses_le w
  unfold BDSLang bdv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [DSLang, hc]
  · rw [hc] at hcl
    simp only [List.length_cons] at hcl
    set n := rows.length
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨c, hcol⟩, hds⟩
      obtain ⟨y0, hy0l, hy0⟩ := (dsv_dsLang_iff w).1 hds
      let y : Str := (List.range n).map c ++ y0
      have hl1 : ((List.range n).map c).length = n := by simp
      have hC : ∀ u < n, (hsv_pad y n).getD u false = c u := by
        intro u hu
        rw [hsv_pad_getD, List.getD_append _ _ _ _ (by rw [hl1]; exact hu)]
        simp [hu, List.getD_eq_getElem?_getD]
      refine ⟨y, ?_, ?_, ?_⟩
      · simp only [y, List.length_append, hl1]
        have : 2 * w.length ≤ w.length * w.length + 1 := by nlinarith
        rw [sq]; omega
      · rw [bdv_ok_iff]
        intro u hu v hv he
        rw [hsv_pad_length] at hv
        rw [hC u hu, hC v hv]
        exact hcol v hv u hu (Or.inr he)
      · rw [show y.drop n = y0 from List.drop_left' hl1]
        exact hy0
    · rintro ⟨y, -, hok, hds⟩
      rw [bdv_ok_iff] at hok
      refine ⟨⟨fun u => (hsv_pad y n).getD u false, fun u hu v hv hadj => ?_⟩, ?_⟩
      · have hn : (hsv_pad y rows.length).length = rows.length := hsv_pad_length _ _
        have hn' : (hsv_pad y n).length = n := hsv_pad_length _ _
        rcases hadj with h | h
        · exact Ne.symm (hok u hu v (by omega) h)
        · exact hok v hv u (by omega) h
      · refine (dsv_dsLang_iff w).2 ⟨hsv_pad (y.drop n) n, ?_, ?_⟩
        · rw [hsv_pad_length]; omega
        · rw [bdv_vres_pad w kr rows hc]; exact hds

/-! ## Transfer to the official class -/

/-- **Bipartite DOMINATING SET ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem bds_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BDSLang := by
  classical
  have hrun := fun z => ((bdv_exec_ver z).mono (bdv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg bdv_ver) (tb 7 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg bdv_ver, 7, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => bdv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => bdv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [bdsLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BipDS
