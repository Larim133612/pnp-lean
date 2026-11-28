import Pnp.Karp.CommonSubVerB
import Pnp.Karp.SubIsoVerA

/-!
# LARGEST COMMON SUBGRAPH ∈ NP: what the verifier checks

* `cs_runOK G n Y P`: the `n` blocks of `Y` (`hv_B n Y i`) are one-hot codes of an injective map
  (`hv_permOk` against the earlier blocks), and every `pos` entry `(i, j)`, `j ≠ i`, of the
  pattern `P` is sent to a pair of `pos` host entries `(B_i, B_j)` and `(B_j, B_i)`;
* `cs_cnt n P`: the number of `pos` entries `(i, j)`, `i, j < n`, `j ≠ i`, of `P`;
* `cs_res_iff`: the verifier accepts iff `clauses w = kr :: nr :: rest`, `|rest.drop n| = n`,
  both runs succeed, and `4 |kr| < 2 cs_cnt + 1`.
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem cs_inF_iff (G : List (List SatSym)) (n : ℕ) (X Dg : Str) (o : Option (List SatSym))
    (y : Str) : ∀ k j : ℕ,
    cs_inF G n X k (y.drop (j * n)) (Dg.drop j) (o.map (List.drop j)) = true ↔
      ∀ t < k, cs_okE (!(Dg.getD (j + t) false)) G (o.map (List.drop (j + t))) X
        (hv_B n y (j + t)) = true
  | 0, j => by simp [cs_inF]
  | k + 1, j => by
    have e3 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
    rw [cs_inF, Bool.and_eq_true, e3, siv_drop_succ, siv_headD_drop, List.tail_drop, siv_map_drop',
      cs_inF_iff G n X Dg o y k (j + 1)]
    constructor
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · simpa using h0
      · have := h t (by omega)
        rwa [show j + 1 + t = j + (t + 1) by ring] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show j + 1 + t = j + (t + 1) by ring]

theorem cs_inC_eq (Dg : Str) (o : Option (List SatSym)) : ∀ k j : ℕ,
    cs_inC k (Dg.drop j) (o.map (List.drop j)) =
      ∑ t ∈ Finset.range k, cs_cE (!(Dg.getD (j + t) false)) (o.map (List.drop (j + t)))
  | 0, j => by simp [cs_inC]
  | k + 1, j => by
    rw [cs_inC, siv_headD_drop, List.tail_drop, siv_map_drop', cs_inC_eq Dg o k (j + 1),
      Finset.sum_range_succ']
    simp only [Nat.add_zero, show ∀ t, j + 1 + t = j + (t + 1) from fun t => by ring]
    ring

theorem cs_outF_iff (G : List (List SatSym)) (n h : ℕ) (y : Str) (rest : List (List SatSym)) :
    ∀ m i : ℕ,
    cs_outF G n h y m (y.drop (i * n)) (hv_Sacc n y i) (List.replicate i false ++ [true])
        (rest.drop i) = true ↔
      ∀ t < m, hv_permOk (hv_B n y (i + t)) (hv_Sacc n y (i + t)) = true ∧
        cs_inF G n (hv_B n y (i + t)) h y (List.replicate (i + t) false ++ [true])
          (rest.drop (i + t)).head? = true
  | 0, i => by simp [cs_outF]
  | m + 1, i => by
    have e1 : hv_orV (hv_tk n (y.drop (i * n))) (hv_Sacc n y i) = hv_Sacc n y (i + 1) := rfl
    have e2 : false :: (List.replicate i false ++ [true]) = List.replicate (i + 1) false ++ [true] :=
      by simp [List.replicate_succ]
    have e3 : hv_tk n (y.drop (i * n)) = hv_B n y i := rfl
    rw [cs_outF, Bool.and_eq_true, Bool.and_eq_true, siv_drop_succ, e1, e2, List.tail_drop, e3,
      cs_outF_iff G n h y rest m (i + 1)]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩ t ht
      rcases t with _ | t
      · exact ⟨by simpa using h0, by simpa using h1⟩
      · have := h t (by omega)
        rwa [show i + 1 + t = i + (t + 1) by ring] at this
    · intro h
      refine ⟨⟨by simpa using (h 0 (by omega)).1, by simpa using (h 0 (by omega)).2⟩,
        fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show i + 1 + t = i + (t + 1) by ring]

theorem cs_outC_eq (h : ℕ) (rest : List (List SatSym)) : ∀ m i : ℕ,
    cs_outC h m (List.replicate i false ++ [true]) (rest.drop i) =
      ∑ t ∈ Finset.range m, cs_inC h (List.replicate (i + t) false ++ [true])
        (rest.drop (i + t)).head?
  | 0, i => by simp [cs_outC]
  | m + 1, i => by
    have e2 : false :: (List.replicate i false ++ [true]) = List.replicate (i + 1) false ++ [true] :=
      by simp [List.replicate_succ]
    rw [cs_outC, e2, List.tail_drop, cs_outC_eq h rest m (i + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero, show ∀ t, i + 1 + t = i + (t + 1) from fun t => by ring]
    ring

/-- The entry `(i, j)` of a pattern as the verifier reads it. -/
theorem cs_entry (rest : List (List SatSym)) (i j : ℕ) :
    siv_hd (((rest.drop i).head?).map (List.drop j)) = ent rest i j := by
  rw [siv_hd_entry]; rfl

/-- One run succeeds. -/
def cs_runOK (G : List (List SatSym)) (n : ℕ) (Y : Str) (P : List (List SatSym)) : Prop :=
  ∀ i < n, hv_permOk (hv_B n Y i) (hv_Sacc n Y i) = true ∧
    ∀ j < n, j ≠ i → ent P i j = pos →
      hv_goS (hv_B n Y j) G (hv_B n Y i) = true ∧ hv_goS (hv_B n Y i) G (hv_B n Y j) = true

/-- The number of counted pattern entries. -/
def cs_cnt (n : ℕ) (P : List (List SatSym)) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j ≠ i ∧ ent P i j = pos then 1 else 0

theorem cs_run_iff (G : List (List SatSym)) (n : ℕ) (Y : Str) (P : List (List SatSym)) :
    cs_outF G n n Y n Y (List.replicate n false) [true] P = true ↔ cs_runOK G n Y P := by
  have := cs_outF_iff G n n Y P n 0
  simp only [Nat.zero_mul, List.drop_zero, List.replicate_zero, List.nil_append,
    Nat.zero_add] at this
  have e0 : hv_Sacc n Y 0 = List.replicate n false := rfl
  rw [e0] at this
  rw [this]
  refine forall_congr' fun i => forall_congr' fun hi => and_congr Iff.rfl ?_
  have hin := cs_inF_iff G n (hv_B n Y i) (List.replicate i false ++ [true])
    (P.drop i).head? Y n 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hin
  have e1 : ((P.drop i).head?).map (List.drop 0) = (P.drop i).head? := by
    rcases (P.drop i).head? <;> rfl
  rw [e1] at hin
  rw [hin]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [cs_okE, siv_getD_diag, cs_entry, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_iff, Bool.eq_false_iff,
    ne_eq, siv_isPos_iff, Bool.and_eq_true]
  constructor
  · rintro (h1 | h1) hne hp
    · exact absurd (h1.elim (fun e => (hne e).elim) (fun e => (e hp).elim)) id
    · exact h1
  · intro H
    by_cases hij : j = i
    · left; left; exact hij
    · by_cases hp : ent P i j = pos
      · right; exact H hij hp
      · left; right; exact hp

theorem cs_count_eq (n : ℕ) (P : List (List SatSym)) :
    cs_outC n n [true] P = cs_cnt n P := by
  have := cs_outC_eq n P n 0
  simp only [List.replicate_zero, List.nil_append, List.drop_zero, Nat.zero_add] at this
  rw [this, cs_cnt]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin := cs_inC_eq (List.replicate i false ++ [true]) (P.drop i).head? n 0
  simp only [List.drop_zero, Nat.zero_add] at hin
  have e1 : ((P.drop i).head?).map (List.drop 0) = (P.drop i).head? := by
    rcases (P.drop i).head? <;> rfl
  rw [e1] at hin
  rw [hin]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [cs_cE, siv_getD_diag, cs_entry]
  by_cases hij : j = i <;> by_cases hp : ent P i j = pos <;> simp [hij, hp, isPos]

theorem cs_res_iff (w : List SatSym) (y : Str) :
    cs_res w y = true ↔ ∃ kr nr rest, clauses w = kr :: nr :: rest ∧
      (rest.drop nr.length).length = nr.length ∧
      cs_runOK rest nr.length (dec y).2 (clauses (dec y).1) ∧
      cs_runOK (rest.drop nr.length) nr.length ((dec y).2.drop (nr.length * nr.length))
        (clauses (dec y).1) ∧
      4 * kr.length < 2 * cs_cnt nr.length (clauses (dec y).1) + 1 := by
  unfold cs_res
  rcases hc : clauses w with _ | ⟨kr, _ | ⟨nr, rest⟩⟩
  · simp [cs_resR]
  · simp [cs_resR]
  · simp only [cs_resR, Bool.and_eq_true, decide_eq_true_eq, cs_run_iff, cs_count_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨kr, nr, rest, rfl, h2, h1, h3, by omega⟩
    · rintro ⟨a, b, c, e, h2, h1, h3, h4⟩
      injection e with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
      exact ⟨h1, h2, h3, by omega⟩

end Pnp.Karp.CommonSub
