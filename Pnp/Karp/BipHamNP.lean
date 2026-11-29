import Pnp.Karp.BipHamVerB
import Pnp.Karp.HamNP

/-!
# Bipartite HAMILTONIAN CYCLE ∈ NP (official definition)

The checking relation is `bhv_vres w y = true` (`Pnp/Karp/BipHamVerB.lean`): with
`n = |clauses w|`, the first `n²` bits of `y` are a HAMILTONIAN CYCLE certificate (`hv_vres`,
`Pnp/Karp/HamNP.lean`), and the colour vector `C = bhv_col n y` (the next `n` bits) is proper:
no `pos` entry joins two vertices `< n` of the same colour (`bhv_cres`).

* `bhv_vres_congr`: `hv_vres w y` depends only on the first `n²` bits of `y`;
* `bhv_cres_iff`: the characterization of the colouring check;
* `bhamLang_iff`: `BHamLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ bhv_vres w y`;
* `bham_in_np`: `BHamLang ∈ NP`.
-/

namespace Pnp.Karp.BipHam

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Bits -/

theorem bhv_tk_congr : ∀ (n : ℕ) (L L' : Str), (∀ u < n, L.getD u false = L'.getD u false) →
    hv_tk n L = hv_tk n L'
  | 0, _, _, _ => rfl
  | n + 1, L, L', h => by
    have h0 : L.headD false = L'.headD false := by
      have := h 0 (by omega); cases L <;> cases L' <;> simp_all
    rw [hv_tk, hv_tk, h0, bhv_tk_congr n L.tail L'.tail (fun u hu => by
      rw [hv_getD_tail, hv_getD_tail]; exact h (u + 1) (by omega))]

theorem bhv_getD_drop (y : Str) (k u : ℕ) : (y.drop k).getD u false = y.getD (k + u) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem bhv_getD_not (L : Str) (u : ℕ) :
    (L.map not).getD u false = (decide (u < L.length) && !L.getD u false) := by
  rcases Nat.lt_or_ge u L.length with h | h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, show ¬ u < L.length by omega]

theorem bhv_lt_of_getD (L : Str) (u : ℕ) (h : L.getD u false = true) : u < L.length := by
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact absurd h (by simp)

theorem bhv_length_col (n : ℕ) (y : Str) : (bhv_col n y).length = n := hv_length_tk _ _

/-! ## The Hamiltonian part only reads `n²` bits -/

theorem bhv_vres_congr (w : List SatSym) (y y' : Str)
    (h : ∀ p < (clauses w).length * (clauses w).length, y.getD p false = y'.getD p false) :
    hv_vres w y = hv_vres w y' := by
  set n := (clauses w).length
  have hB : ∀ i < n, hv_B n y i = hv_B n y' i := by
    intro i hi
    unfold hv_B
    refine bhv_tk_congr n _ _ fun u hu => ?_
    rw [bhv_getD_drop, bhv_getD_drop]
    exact h _ (by nlinarith)
  have hS : ∀ i ≤ n, hv_Sacc n y i = hv_Sacc n y' i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [hv_Sacc, hv_Sacc, hB i (by omega), ih (by omega)]
  rw [Bool.eq_iff_iff, hv_vres_iff, hv_vres_iff]
  refine and_congr_right fun hn => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [hB i hi, hS i hi.le, hB _ (Nat.mod_lt _ (by omega))]

/-! ## The colouring check -/

theorem bhv_cres_iff (rows : List (List SatSym)) (y : Str) :
    bhv_cres rows y = true ↔ ∀ u < rows.length, ∀ v < rows.length,
      (rows.getD u []).getD v zero = pos →
        (bhv_col rows.length y).getD u false ≠ (bhv_col rows.length y).getD v false := by
  set n := rows.length
  set C := bhv_col n y
  have hCl : C.length = n := bhv_length_col n y
  unfold bhv_cres
  rw [show bhv_col rows.length y = C from rfl]
  simp only [Bool.not_eq_true']
  rw [Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff, ne_eq, hv_goS_iff, bhv_getD_not]
  constructor
  · rintro ⟨hD, hC⟩ u hu v hv he heq
    cases hcu : C.getD u false
    · exact hD ⟨u, v, by rw [hcu]; simp [hCl, hu], by rw [← heq, hcu]; simp [hCl, hv], he⟩
    · exact hC ⟨u, v, hcu, by rw [← heq, hcu], he⟩
  · intro H
    refine ⟨fun ⟨u, v, h1, h2, h3⟩ => ?_, fun ⟨u, v, h1, h2, h3⟩ => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
      exact H u (by omega) v (by omega) h3 (by rw [h1.2, h2.2])
    · have hu := bhv_lt_of_getD _ _ h1
      have hv := bhv_lt_of_getD _ _ h2
      exact H u (by omega) v (by omega) h3 (by rw [h1, h2])

/-! ## Short certificates -/

theorem bhamLang_iff (w : List SatSym) :
    BHamLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ bhv_vres w y = true := by
  have hcl := length_clauses_le w
  set n := (clauses w).length with hn
  unfold BHamLang bhv_vres
  simp only [Bool.and_eq_true, bhv_cres_iff]
  constructor
  · rintro ⟨⟨c, hc⟩, hU⟩
    have h3 : 3 ≤ n := hU.1
    obtain ⟨y0, -, hy0⟩ := (uhamLang_iff w).1 hU
    let y : Str := hv_tk (n * n) y0 ++ (List.range n).map c
    have hl1 : (hv_tk (n * n) y0).length = n * n := hv_length_tk _ _
    have hcol : ∀ u < n, (bhv_col n y).getD u false = c u := by
      intro u hu
      rw [bhv_col, List.drop_left' hl1, hv_getD_tk]
      simp [hu, List.getD_eq_getElem?_getD]
    refine ⟨y, ?_, ⟨fun u hu v hv he => ?_, ?_⟩⟩
    · simp only [y, List.length_append, hl1, List.length_map, List.length_range]
      have hL : 3 ≤ w.length := by omega
      have : n * n ≤ w.length * w.length := Nat.mul_le_mul hcl hcl
      have : w.length ^ 3 = w.length * w.length * w.length := by ring
      nlinarith
    · rw [hcol u hu, hcol v hv]
      exact hc u hu v hv (Or.inl he)
    · rw [bhv_vres_congr w y y0 fun p hp => ?_]
      · exact hy0
      · have hp' : p < n * n := hp
        rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hp'), hv_getD_tk]
        simp [hp']
  · rintro ⟨y, -, hC, hH⟩
    refine ⟨⟨fun u => (bhv_col n y).getD u false, fun u hu v hv hadj => ?_⟩, ?_⟩
    · rcases hadj with h | h
      · exact hC u hu v hv h
      · exact Ne.symm (hC v hv u hu h)
    · refine (uhamLang_iff w).2 ⟨hv_tk (n * n) y, ?_, ?_⟩
      · rw [hv_length_tk, sq]; exact Nat.mul_le_mul hcl hcl
      · rw [bhv_vres_congr w _ y fun p hp => ?_]
        · exact hH
        · have hp' : p < n * n := hp
          rw [hv_getD_tk]; simp [hp']

/-! ## Transfer to the official class -/

/-- **Bipartite HAMILTONIAN CYCLE ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem bham_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BHamLang := by
  classical
  have hrun := fun z => ((bhv_exec_ver z).mono (bhv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg bhv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg bhv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => bhv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => bhv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [bhamLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BipHam
