import Pnp.Karp.PCSVerC
import Pnp.Karp.POKnapNP

/-!
# PRECEDENCE CONSTRAINED SCHEDULING ∈ NP (official definition)

The checking relation is `pv_vres w y = true` (`Pnp/Karp/PCSVerA.lean`): for
`clauses w = mv :: dv :: tasks`, `N = |tasks|`, `D = |dv|`, the certificate is read as `D`
blocks of `N` bits, bit `j` of block `s` (`pv_sel`) meaning "task `j` is in slot `s`".  The
verifier accepts iff every task is selected in some block `s < D`, at most `m = |mv|` tasks
are selected in every block, and every `pos` predecessor `i < N` of a task selected in block
`s` was selected in an earlier block (`pv_main_iff`).  A schedule `σ` gives the certificate
`[σ j = s]`; conversely `σ j` = the first block selecting `j` is a schedule.

* `pv_main_iff`: the main loop in terms of the blocks;
* `pv_lang_iff`: `PCSLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ pv_vres w y`;
* `pcs_in_np`: `PCSLang ∈ NP`.
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## Blocks of the certificate -/

/-- Bit `j` of block `s` (blocks of `N` bits). -/
def pv_sel (y : Str) (N s j : ℕ) : Bool := y.getD (s * N + j) false

/-- The done vector at the start of pass `s`. -/
def pv_As (y : Str) (rows : List (List SatSym)) (s : ℕ) : Str :=
  (List.range rows.length).map (fun j => decide (∃ s' < s, pv_sel y rows.length s' j = true)) ++
    List.replicate (rows.map List.length).sum true

theorem pv_getD_eq (l : Str) (i : ℕ) : l.getD i false = (l[i]?).getD false := by
  rw [List.getD_eq_getElem?_getD]

theorem pv_As_getD (y : Str) (rows : List (List SatSym)) (s i : ℕ) :
    (pv_As y rows s).getD i false = true ↔
      (i < rows.length → ∃ s' < s, pv_sel y rows.length s' i = true) ∧
        i < rows.length + (rows.map List.length).sum := by
  unfold pv_As
  rw [pv_getD_eq]
  by_cases hi : i < rows.length
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
    omega
  · rw [List.getElem?_append_right (by simpa using hi)]
    simp only [List.length_map, List.length_range, List.getElem?_replicate]
    constructor
    · intro h
      split_ifs at h with h'
      · exact ⟨fun h'' => absurd h'' hi, by omega⟩
      · simp at h
    · rintro ⟨-, h⟩
      rw [if_pos (by omega)]; rfl

theorem pv_allT_iff : ∀ A : Str, pv_allT A = true ↔ ∀ b ∈ A, b = true
  | [] => by simp [pv_allT]
  | b :: A => by simp [pv_allT, pv_allT_iff A]

theorem pv_dd (y : Str) (N s : ℕ) : (y.drop (s * N)).drop N = y.drop ((s + 1) * N) := by
  rw [List.drop_drop]; congr 1; ring

theorem pv_getD_drop (y : Str) (N s j : ℕ) :
    (y.drop (s * N)).getD j false = pv_sel y N s j := by
  unfold pv_sel
  rw [pv_getD_eq, pv_getD_eq, List.getElem?_drop]

theorem pv_As_drop (y : Str) (rows : List (List SatSym)) (s : ℕ) :
    (pv_As y rows s).drop rows.length = List.replicate (rows.map List.length).sum true := by
  unfold pv_As
  rw [List.drop_append_of_le_length (by simp)]
  simp

theorem pv_nb_As (y : Str) (rows : List (List SatSym)) (s : ℕ) :
    pv_nb (y.drop (s * rows.length)) (pv_As y rows s) rows.length ++
      (pv_As y rows s).drop rows.length = pv_As y rows (s + 1) := by
  rw [pv_As_drop]
  unfold pv_nb
  conv_rhs => unfold pv_As
  congr 1
  refine List.map_congr_left (fun j hj => ?_)
  have hj' : j < rows.length := by simpa using hj
  rw [pv_getD_drop]
  have hA : (pv_As y rows s).getD j false =
      decide (∃ s' < s, pv_sel y rows.length s' j = true) := by
    unfold pv_As
    rw [pv_getD_eq, List.getElem?_append_left (by simpa using hj')]
    simp [hj']
  rw [hA]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s', hs', h⟩)
    · exact ⟨s, by omega, h⟩
    · exact ⟨s', by omega, h⟩
  · rintro ⟨s', hs', h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with h' | rfl
    · exact Or.inr ⟨s', h', h⟩
    · exact Or.inl h

/-! ## The main loop in terms of the blocks -/

theorem pv_main_iff (y : Str) (rows : List (List SatSym)) (m : ℕ) : ∀ (e s : ℕ),
    pv_main m rows e (y.drop (s * rows.length)) (pv_As y rows s) = true ↔
      (∀ t, s ≤ t → t < s + e → pv_ok (pv_As y rows t) rows (y.drop (t * rows.length)) ∧
        pv_cnt (y.drop (t * rows.length)) rows.length ≤ m) ∧
      ∀ j < rows.length, ∃ s' < s + e, pv_sel y rows.length s' j = true
  | 0, s => by
    simp only [pv_main, pv_allT_iff, Nat.add_zero]
    constructor
    · intro h
      refine ⟨fun t h1 h2 => absurd h2 (by omega), fun j hj => ?_⟩
      have := h ((pv_As y rows s).getD j false) (by
        rw [pv_getD_eq]
        unfold pv_As
        rw [List.getElem?_append_left (by simpa using hj)]
        simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩))
      rw [pv_As_getD] at this
      exact this.1 hj
    · rintro ⟨-, h⟩ b hb
      unfold pv_As at hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        simpa using h j (by simpa using hj)
      · exact (List.eq_of_mem_replicate hb)
  | e + 1, s => by
    by_cases hok : pv_ok (pv_As y rows s) rows (y.drop (s * rows.length))
    · have hp := pv_pass_some (pv_As y rows s) rows (y.drop (s * rows.length)) (pv_As y rows s)
        [] 0 hok
      have ih := pv_main_iff y rows m e (s + 1)
      rw [pv_main, hp]
      simp only [List.append_nil, List.reverse_reverse, Nat.zero_add]
      rw [pv_dd, pv_nb_As, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hc, h1, h2⟩
        refine ⟨fun t ht1 ht2 => ?_, fun j hj => ?_⟩
        · rcases Nat.eq_or_lt_of_le ht1 with rfl | ht
          · exact ⟨hok, hc⟩
          · exact h1 t (by omega) (by omega)
        · obtain ⟨s', hs', h⟩ := h2 j hj
          exact ⟨s', by omega, h⟩
      · rintro ⟨h1, h2⟩
        refine ⟨(h1 s le_rfl (by omega)).2, fun t ht1 ht2 => h1 t (by omega) (by omega),
          fun j hj => ?_⟩
        obtain ⟨s', hs', h⟩ := h2 j hj
        exact ⟨s', by omega, h⟩
    · have hp := pv_pass_none (pv_As y rows s) rows (y.drop (s * rows.length)) (pv_As y rows s)
        [] 0 hok
      rw [pv_main, hp]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h1
      exact absurd (h1 s le_rfl (by omega)).1 hok

theorem pv_As_zero (y : Str) (rows : List (List SatSym)) : pv_As y rows 0 = pv_A0 rows := by
  unfold pv_As pv_A0
  congr 1
  simp

/-! ## The honest certificate -/

theorem pv_flat_length (N : ℕ) (f : ℕ → Str) (hf : ∀ s, (f s).length = N) :
    ∀ D, ((List.range D).flatMap f).length = D * N
  | 0 => by simp
  | D + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pv_flat_length N f hf D]
    simp [hf, Nat.succ_mul]

theorem pv_flat_getD (N : ℕ) (f : ℕ → Str) (hf : ∀ s, (f s).length = N) :
    ∀ D s j, s < D → j < N → ((List.range D).flatMap f).getD (s * N + j) false = (f s).getD j false
  | 0, s, j, hs, _ => absurd hs (by omega)
  | D + 1, s, j, hs, hj => by
    rw [List.range_succ, List.flatMap_append, pv_getD_eq, pv_getD_eq]
    have hl := pv_flat_length N f hf D
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
    · have hlt : s * N + j < ((List.range D).flatMap f).length := by
        rw [hl]
        have : (s + 1) * N ≤ D * N := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this; omega
      rw [List.getElem?_append_left hlt, ← pv_getD_eq, ← pv_getD_eq]
      exact pv_flat_getD N f hf D s j h hj
    · rw [List.getElem?_append_right (by omega), hl]
      simp

theorem pv_row_le (rows : List (List SatSym)) (j : ℕ) :
    (rows.getD j []).length ≤ (rows.map List.length).sum := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : rows[j]? with _ | r
  · simp
  · simp only [Option.getD_some]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem pv_pos_lt (r : List SatSym) (i : ℕ) (h : r.getD i zero = pos) : i < r.length := by
  by_contra hn
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact absurd h (by decide)

theorem pv_cnt_eq (R : Str) (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ j < n, R.getD j false = true ↔ p j) :
    pv_cnt R n = ((List.range n).filter fun j => decide (p j)).length := by
  unfold pv_cnt
  congr 1
  refine List.filter_congr (fun j hj => ?_)
  have hj' : j < n := by simpa using hj
  apply Bool.eq_iff_iff.mpr
  simpa using h j hj'

/-! ## The language -/

theorem pv_lang_iff (w : List SatSym) :
    PCSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ pv_vres w y = true := by
  classical
  have hcl := length_clauses_le w
  unfold PCSLang pv_vres
  rcases hc : clauses w with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · simp
  · simp
  · rw [hc] at hcl
    simp only [List.length_cons] at hcl
    have hsum := sum_length_le (mv :: dv :: tasks)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hw : ((mv :: dv :: tasks).flatMap (· ++ [sep])).length ≤ w.length := by
      have := length_trunc_le w; unfold trunc at this; rwa [hc] at this
    have hdw : dv.length ≤ w.length := by omega
    set N := tasks.length with hN
    set S := (tasks.map List.length).sum with hS
    set D := dv.length
    have key : ∀ y : Str, pv_main mv.length tasks D y (pv_A0 tasks) = true ↔
        (∀ t < D, pv_ok (pv_As y tasks t) tasks (y.drop (t * N)) ∧
          pv_cnt (y.drop (t * N)) N ≤ mv.length) ∧
        ∀ j < N, ∃ s' < D, pv_sel y N s' j = true := by
      intro y
      have := pv_main_iff y tasks mv.length D 0
      simp only [Nat.zero_mul, List.drop_zero, pv_As_zero, Nat.zero_add] at this
      rw [this]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun t ht => h1 t (by omega) ht, h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun t _ ht => h1 t ht, h2⟩⟩
    have hok : ∀ (y : Str) (t : ℕ), pv_ok (pv_As y tasks t) tasks (y.drop (t * N)) ↔
        ∀ j < N, pv_sel y N t j = true → ∀ i, ent tasks j i = pos →
          (i < N → ∃ s' < t, pv_sel y N s' i = true) := by
      intro y t
      unfold pv_ok
      constructor
      · intro h j hj hs i hi hiN
        have := (pkv_cl_iff _ _).1 (h j hj (by rw [pv_getD_drop]; exact hs)) i hi
        exact ((pv_As_getD y tasks t i).1 this).1 hiN
      · intro h j hj hs
        rw [pv_getD_drop] at hs
        refine (pkv_cl_iff _ _).2 (fun i hi => (pv_As_getD y tasks t i).2 ⟨h j hj hs i hi, ?_⟩)
        have := pv_pos_lt _ i hi
        have := pv_row_le tasks j
        omega
    constructor
    · rintro ⟨σ, hσD, hσc, hσp⟩
      let f : ℕ → Str := fun s => (List.range N).map fun j => decide (σ j = s)
      have hf : ∀ s, (f s).length = N := by simp [f]
      let y := (List.range D).flatMap f
      have hsel : ∀ s < D, ∀ j < N, pv_sel y N s j = decide (σ j = s) := by
        intro s hs j hj
        unfold pv_sel
        rw [pv_flat_getD N f hf D s j hs hj, pv_getD_eq]
        simp [f, hj]
      refine ⟨y, ?_, (key y).2 ⟨fun t ht => ⟨(hok y t).2 ?_, ?_⟩, fun j hj => ?_⟩⟩
      · rw [pv_flat_length N f hf D, pow_two]
        exact Nat.mul_le_mul hdw (by omega)
      · intro j hj hs i hi hiN
        rw [hsel t ht j hj] at hs
        have hst : σ j = t := by simpa using hs
        have hlt := hσp j hj i hiN hi
        exact ⟨σ i, by omega, by rw [hsel (σ i) (by omega) i hiN]; simp⟩
      · rw [pv_cnt_eq _ N (fun j => σ j = t) (fun j hj => by
          rw [pv_getD_drop, hsel t ht j hj]; simp)]
        exact hσc t
      · exact ⟨σ j, hσD j hj, by rw [hsel (σ j) (hσD j hj) j hj]; simp⟩
    · rintro ⟨y, -, hy⟩
      obtain ⟨h1, h2⟩ := (key y).1 hy
      have hex : ∀ j < N, ∃ s, s < D ∧ pv_sel y N s j = true := by
        intro j hj; obtain ⟨s, hs, h⟩ := h2 j hj; exact ⟨s, hs, h⟩
      let σ : ℕ → ℕ := fun j => if h : ∃ s, s < D ∧ pv_sel y N s j = true then Nat.find h else 0
      have hσ : ∀ j < N, σ j < D ∧ pv_sel y N (σ j) j = true ∧
          ∀ s < D, pv_sel y N s j = true → σ j ≤ s := by
        intro j hj
        have h := hex j hj
        simp only [σ, dif_pos h]
        exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun s hs hsel =>
          Nat.find_min' h ⟨hs, hsel⟩⟩
      refine ⟨σ, fun j hj => (hσ j hj).1, fun s => ?_, fun j hj i hi hp => ?_⟩
      · by_cases hs : s < D
        · have hc := (h1 s hs).2
          rw [pv_cnt_eq _ N (fun j => pv_sel y N s j = true) (fun j _ => by
            rw [pv_getD_drop])] at hc
          have he : (List.range N).filter (fun j => decide (σ j = s)) =
              (List.range N).filter (fun j => decide (σ j = s) && pv_sel y N s j) := by
            refine List.filter_congr (fun j hj => ?_)
            have hj' : j < N := by simpa using hj
            by_cases e : σ j = s
            · have := (hσ j hj').2.1
              rw [e] at this
              simp [e, this]
            · simp [e]
          rw [he]
          refine le_trans (List.Sublist.length_le (List.monotone_filter_right _ ?_)) (by simpa using hc)
          intro j h
          simp only [Bool.and_eq_true] at h
          simpa using h.2
        · have : (List.range N).filter (fun j => decide (σ j = s)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro j hj
            have := (hσ j (by simpa using hj)).1
            simp only [decide_eq_true_eq]
            omega
          rw [this]; simp
      · obtain ⟨hjD, hjs, -⟩ := hσ j hj
        obtain ⟨s', hs', h⟩ := (hok y (σ j)).1 (h1 (σ j) hjD).1 j hj hjs i hp hi
        have := (hσ i hi).2.2 s' (by omega) h
        omega

/-! ## Transfer to the official class -/

/-- **PRECEDENCE CONSTRAINED SCHEDULING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem pcs_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      PCSLang := by
  classical
  have hrun := fun z => ((pv_exec_ver z).mono (pv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg pv_ver) (tb 9 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg pv_ver, 9, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => pv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => pv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [pv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.PCS
