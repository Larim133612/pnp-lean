import Pnp.Karp.DisjPathsVerC
import Pnp.Karp.HamNP

/-!
# DISJOINT CONNECTING PATHS ∈ NP: what the verifier checks

* `dpv_par_eq`: the parse of a pair row in terms of `posIdx`;
* `dpv_pathF_iff`: the characterization of the check of one path (blocks `hv_B n y i` of the
  certificate rest `y`, unions `dpv_Sa`);
* `dpv_path_sound`, `dpv_path_comp`: one checked path is a path in the graph, and conversely;
* `dpv_outF_sound`, `dpv_outF_comp`: the same for all pair rows;
* `dpv_dpLang_iff`: `DPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ dpv_res w y`.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-! ## The pair rows -/

theorem dpv_posIdx_nil : posIdx [] = [] := rfl

theorem dpv_posIdx_cons (x : SatSym) (r : List SatSym) :
    posIdx (x :: r) = (if x = pos then [0] else []) ++ (posIdx r).map (· + 1) := by
  unfold posIdx
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.getD_cons_zero]
  have e : ((fun p => decide ((x :: r).getD p zero = pos)) ∘ fun p => p + 1) =
      fun p => decide (r.getD p zero = pos) := by
    funext p; simp
  rw [e]
  split_ifs with h <;> simp_all

theorem dpv_posIdx_eq_nil (r : List SatSym) : posIdx r = [] ↔ pos ∉ r := by
  induction r with
  | nil => simp [dpv_posIdx_nil]
  | cons x r ih =>
    rw [dpv_posIdx_cons]
    by_cases hx : x = pos
    · subst hx; simp
    · simp [hx, ih, Ne.symm hx]

theorem dpv_f1_none : ∀ r : List SatSym, dpv_f1 r = none → posIdx r = []
  | [], _ => rfl
  | x :: r, h => by
    simp only [dpv_f1] at h
    split_ifs at h with hx
    rw [Option.map_eq_none_iff] at h
    rw [dpv_posIdx_cons, if_neg hx, dpv_f1_none r h]; rfl

theorem dpv_f1_some : ∀ (r : List SatSym) (a : ℕ) (r1 : List SatSym), dpv_f1 r = some (a, r1) →
    posIdx r = a :: (posIdx r1).map (· + (a + 1))
  | [], _, _, h => by simp [dpv_f1] at h
  | x :: r, a, r1, h => by
    simp only [dpv_f1] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [dpv_posIdx_cons, if_pos hx]; rfl
    · rcases h1 : dpv_f1 r with _ | ⟨a', r1'⟩
      · rw [h1] at h; simp at h
      rw [h1] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [dpv_posIdx_cons, if_neg hx, dpv_f1_some r a' r1' h1]
      simp only [List.nil_append, List.map_cons, List.map_map]
      congr 1

/-- The parse of a pair row: its two `pos` positions, if it has exactly two. -/
theorem dpv_par_eq (r : List SatSym) :
    dpv_par r = match posIdx r with
      | [a, b] => some (a, b)
      | _ => none := by
  unfold dpv_par
  rcases hf1 : dpv_f1 r with _ | ⟨a, r1⟩
  · rw [dpv_f1_none r hf1]
  rw [dpv_f1_some r a r1 hf1]
  dsimp only
  rcases hf2 : dpv_f1 r1 with _ | ⟨c, r2⟩
  · rw [dpv_f1_none r1 hf2]; rfl
  rw [dpv_f1_some r1 c r2 hf2]
  dsimp only
  by_cases hp : pos ∈ r2
  · rw [if_pos hp]
    obtain ⟨x, xs, hx⟩ : ∃ x xs, posIdx r2 = x :: xs := by
      rcases h : posIdx r2 with _ | ⟨x, xs⟩
      · exact absurd ((dpv_posIdx_eq_nil r2).1 h) (not_not.2 hp)
      · exact ⟨x, xs, rfl⟩
    rw [hx]; rfl
  · rw [if_neg hp, (dpv_posIdx_eq_nil r2).2 hp]
    simp only [List.map_nil, List.map_cons]
    rw [show a + 1 + c = c + (a + 1) by omega]

theorem dpv_par_some (r : List SatSym) (h : (posIdx r).length = 2) :
    ∃ a b, posIdx r = [a, b] ∧ dpv_par r = some (a, b) := by
  rcases hp : posIdx r with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rw [hp] at h <;> simp at h
  exact ⟨a, b, rfl, by rw [dpv_par_eq, hp]⟩

theorem dpv_par_posIdx (r : List SatSym) (a b : ℕ) (h : dpv_par r = some (a, b)) :
    posIdx r = [a, b] := by
  rw [dpv_par_eq] at h
  rcases hp : posIdx r with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h; rfl

/-! ## One path -/

/-- The union of `S` and the first `i` blocks of `y`. -/
def dpv_Sa (n : ℕ) (y S : Str) : ℕ → Str
  | 0 => S
  | i + 1 => hv_orV (hv_B n y i) (dpv_Sa n y S i)

theorem dpv_inF_iff (rows : List (List SatSym)) (n : ℕ) (y S : Str) : ∀ (k j : ℕ) (R2 X2 S2 : Str),
    dpv_inF rows n k (y.drop ((j + 1) * n)) (hv_B n y j) (dpv_Sa n y S j) = some (R2, X2, S2) ↔
      (∀ i, j ≤ i → i < j + k → hv_permOk (hv_B n y i) (dpv_Sa n y S i) = true ∧
        hv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true) ∧
      R2 = y.drop ((j + k + 1) * n) ∧ X2 = hv_B n y (j + k) ∧ S2 = dpv_Sa n y S (j + k)
  | 0, j, R2, X2, S2 => by
    simp only [dpv_inF, Option.some.injEq, Prod.mk.injEq, Nat.add_zero]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨fun i h1 h2 => by omega, rfl, rfl, rfl⟩
    · rintro ⟨-, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | k + 1, j, R2, X2, S2 => by
    have ih := dpv_inF_iff rows n y S k (j + 1) R2 X2 S2
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (dpv_Sa n y S j) = dpv_Sa n y S (j + 1) := rfl
    simp only [dpv_inF]
    rw [e1, e2, e3, show j + 1 + k = j + (k + 1) by omega] at *
    by_cases hc : (hv_permOk (hv_B n y j) (dpv_Sa n y S j) &&
        hv_edgeB rows (hv_B n y j) (hv_B n y (j + 1))) = true
    · rw [if_pos hc, ih]
      rw [Bool.and_eq_true] at hc
      constructor
      · rintro ⟨h, h2⟩
        refine ⟨fun i hi1 hi2 => ?_, h2⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · exact hc
        · exact h i (by omega) (by omega)
      · rintro ⟨h, h2⟩
        exact ⟨fun i hi1 hi2 => h i (by omega) (by omega), h2⟩
    · rw [if_neg hc]
      simp only [reduceCtorEq, false_iff, not_and]
      intro h
      exact absurd (by rw [Bool.and_eq_true]; exact h j le_rfl (by omega)) hc

theorem dpv_pathF_iff (rows : List (List SatSym)) (n a b : ℕ) (R S R' S' : Str) :
    dpv_pathF rows n a b R S = some (R', S') ↔
      (hv_B n (lpv_rest R) 0).getD a false = true ∧
      (∀ i ≤ lpv_lead R, hv_permOk (hv_B n (lpv_rest R) i) (dpv_Sa n (lpv_rest R) S i) = true ∧
        hv_edgeB rows (hv_B n (lpv_rest R) i) (hv_B n (lpv_rest R) (i + 1)) = true) ∧
      hv_permOk (hv_B n (lpv_rest R) (lpv_lead R + 1))
        (dpv_Sa n (lpv_rest R) S (lpv_lead R + 1)) = true ∧
      (hv_B n (lpv_rest R) (lpv_lead R + 1)).getD b false = true ∧
      R' = (lpv_rest R).drop ((lpv_lead R + 2) * n) ∧
      S' = dpv_Sa n (lpv_rest R) S (lpv_lead R + 2) := by
  set y := lpv_rest R
  set m := lpv_lead R
  have e0 : hv_tk n y = hv_B n y 0 := by simp [hv_B]
  have eR : y.drop n = y.drop ((0 + 1) * n) := by simp
  have eS : S = dpv_Sa n y S 0 := rfl
  unfold dpv_pathF
  rw [e0, eR]
  conv_lhs => rw [eS]
  by_cases ha : (hv_B n y 0).getD a false = true
  swap
  · rw [if_neg ha]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; exact absurd h ha
  rw [if_pos ha]
  rcases hF : dpv_inF rows n (m + 1) (y.drop ((0 + 1) * n)) (hv_B n y 0) (dpv_Sa n y S 0) with
    _ | ⟨R2, X2, S2⟩
  · simp only [reduceCtorEq, false_iff, not_and]
    intro _ h
    have := (dpv_inF_iff rows n y S (m + 1) 0 _ _ _).2
      ⟨fun i _ hi => h i (by omega), rfl, rfl, rfl⟩
    rw [hF] at this; simp at this
  obtain ⟨h1, rfl, rfl, rfl⟩ := (dpv_inF_iff rows n y S (m + 1) 0 R2 X2 S2).1 hF
  dsimp only
  rw [Nat.zero_add]
  have hcl : ∀ i ≤ m, hv_permOk (hv_B n y i) (dpv_Sa n y S i) = true ∧
      hv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true := fun i hi => h1 i (Nat.zero_le _)
        (by omega)
  by_cases hc : (hv_permOk (hv_B n y (m + 1)) (dpv_Sa n y S (m + 1)) &&
      (hv_B n y (m + 1)).getD b false) = true
  · rw [if_pos hc]
    rw [Bool.and_eq_true] at hc
    simp only [Option.some.injEq, Prod.mk.injEq]
    have e4 : hv_orV (hv_B n y (m + 1)) (dpv_Sa n y S (m + 1)) = dpv_Sa n y S (m + 2) := rfl
    rw [e4, show m + 1 + 1 = m + 2 by omega]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨ha, hcl, hc.1, hc.2, rfl, rfl⟩
    · rintro ⟨-, -, -, -, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rw [if_neg hc]
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ _ h3 h4
    exact absurd (by rw [Bool.and_eq_true]; exact ⟨h3, h4⟩) hc

theorem dpv_Sa_len (n : ℕ) (y S : Str) (hS : S.length = n) : ∀ i, (dpv_Sa n y S i).length = n
  | 0 => hS
  | i + 1 => by simp only [dpv_Sa]; rw [hv_length_orV, hv_length_B]

theorem dpv_Sa_bit (n : ℕ) (y S : Str) (hS : S.length = n) : ∀ (i u : ℕ),
    (dpv_Sa n y S i).getD u false = true ↔
      S.getD u false = true ∨ ∃ i' < i, (hv_B n y i').getD u false = true
  | 0, u => by simp [dpv_Sa]
  | i + 1, u => by
    rw [dpv_Sa, hv_getD_orV, hv_length_B, Bool.and_eq_true, Bool.or_eq_true, dpv_Sa_bit n y S hS i u]
    constructor
    · rintro ⟨-, h | h | ⟨i', hi', h⟩⟩
      · exact Or.inr ⟨i, by omega, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i', by omega, h⟩
    · intro h
      have hu : u < n := by
        rcases h with h | ⟨i', -, h⟩
        · by_contra hn
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
          simp at h
        · rw [hv_B_bit, Bool.and_eq_true, decide_eq_true_iff] at h; exact h.1
      refine ⟨by simpa using hu, ?_⟩
      rcases h with h | ⟨i', hi', h⟩
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | rfl
        · exact Or.inr (Or.inr ⟨i', h', h⟩)
        · exact Or.inl h

theorem dpv_take_getD (rows : List (List SatSym)) (n u : ℕ) (hu : u < n) :
    (rows.take n).getD u [] = rows.getD u [] := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem dpv_edge_iff (rows : List (List SatSym)) (n : ℕ) (X Y : Str) (u v : ℕ)
    (hX : ∀ w, X.getD w false = decide (w = u)) (hY : ∀ w, Y.getD w false = decide (w = v))
    (hu : u < n) (hv : v < n) : hv_edgeB rows X Y = true ↔ adjR (rows.take n) u v := by
  rw [hv_edgeB_iff]
  unfold adjR entR
  rw [dpv_take_getD rows n u hu, dpv_take_getD rows n v hv]
  constructor
  · rintro ⟨u', v', he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [hX, decide_eq_true_iff] at h1; rw [hY, decide_eq_true_iff] at h2
      subst h1 h2; exact Or.inl he
    · rw [hY, decide_eq_true_iff] at h1; rw [hX, decide_eq_true_iff] at h2
      subst h1 h2; exact Or.inr he
  · rintro (h | h)
    · exact ⟨u, v, h, Or.inl ⟨by rw [hX]; simp, by rw [hY]; simp⟩⟩
    · exact ⟨v, u, h, Or.inr ⟨by rw [hY]; simp, by rw [hX]; simp⟩⟩

theorem dpv_path_sound (rows : List (List SatSym)) (n a b : ℕ) (R S R' S' : Str)
    (hS : S.length = n) (h : dpv_pathF rows n a b R S = some (R', S')) :
    ∃ σ : List ℕ, σ.length = lpv_lead R + 2 ∧ σ.head? = some a ∧ σ.getLast? = some b ∧
      (∀ v ∈ σ, v < n) ∧ σ.Nodup ∧ (∀ v ∈ σ, S.getD v false = false) ∧
      (∀ i, i + 1 < σ.length → adjR (rows.take n) (σ.getD i 0) (σ.getD (i + 1) 0)) ∧
      S'.length = n ∧ ∀ v, S'.getD v false = true ↔ S.getD v false = true ∨ v ∈ σ := by
  obtain ⟨ha, hcl, hp, hb, rfl, rfl⟩ := (dpv_pathF_iff rows n a b R S R' S').1 h
  set y := lpv_rest R
  set m := lpv_lead R
  have hP : ∀ i ≤ m + 1, hv_permOk (hv_B n y i) (dpv_Sa n y S i) = true := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h' | rfl
    · exact (hcl i (by omega)).1
    · exact hp
  have hex : ∀ i, i ≤ m + 1 → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
      (dpv_Sa n y S i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (hP i hi)
  choose! sg hsg1 hsg2 using hex
  have hlt : ∀ i ≤ m + 1, sg i < n := by
    intro i hi
    have := hsg1 i hi (sg i)
    rw [hv_B_bit] at this
    simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
    exact this.1
  have hbit : ∀ i ≤ m + 1, ∀ v, (hv_B n y i).getD v false = true ↔ v = sg i := by
    intro i hi v; rw [hsg1 i hi]; simp
  have hinj : ∀ i ≤ m + 1, ∀ j ≤ m + 1, sg i = sg j → i = j := by
    intro i hi j hj h
    by_contra hne
    wlog hij : j < i generalizing i j
    · exact this j hj i hi h.symm (Ne.symm hne) (by omega)
    have := (dpv_Sa_bit n y S hS i (sg i)).2 (Or.inr ⟨j, hij, (hbit j hj _).2 h⟩)
    rw [hsg2 i hi] at this
    exact absurd this (by simp)
  have hget : ∀ i ≤ m + 1, ((List.range (m + 2)).map sg).getD i 0 = sg i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
  have hmem : ∀ v, v ∈ (List.range (m + 2)).map sg ↔ ∃ i ≤ m + 1, v = sg i := by
    intro v
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  refine ⟨(List.range (m + 2)).map sg, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.head?_cons, Option.some.injEq]
    exact ((hbit 0 (Nat.zero_le _) _).1 ha).symm
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_map, List.length_range, show m + 2 - 1 = m + 1 by omega]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    exact ((hbit (m + 1) le_rfl _).1 hb).symm
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := (hmem v).1 hv
    exact hlt i hi
  · exact List.Nodup.map_on (fun x hx z hz h => hinj x (by simp at hx; omega)
      z (by simp at hz; omega) h) List.nodup_range
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := (hmem v).1 hv
    have := hsg2 i hi
    rcases hc : S.getD (sg i) false
    · rfl
    · have := (dpv_Sa_bit n y S hS i (sg i)).2 (Or.inl hc)
      rw [hsg2 i hi] at this; exact absurd this (by simp)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hget i (by omega), hget (i + 1) (by omega)]
    exact (dpv_edge_iff rows n _ _ (sg i) (sg (i + 1)) (hsg1 i (by omega))
      (hsg1 (i + 1) (by omega)) (hlt i (by omega)) (hlt (i + 1) (by omega))).1
      (hcl i (by omega)).2
  · exact dpv_Sa_len n y S hS _
  · intro v
    rw [dpv_Sa_bit n y S hS, hmem]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, (hbit i (by omega) v).1 h⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, (hbit i hi _).2 rfl⟩

/-- The blocks of a path `σ`: block `i` is one-hot at `σᵢ`. -/
def dpv_blocks (n : ℕ) (σ : List ℕ) : Str :=
  (List.range (σ.length * n)).map fun p => decide (σ.getD (p / n) 0 = p % n)

/-- The certificate part of a path `σ` (at least two vertices). -/
def dpv_cert (n : ℕ) (σ : List ℕ) : Str :=
  List.replicate (σ.length - 2) true ++ false :: dpv_blocks n σ

theorem dpv_length_cert (n : ℕ) (σ : List ℕ) :
    (dpv_cert n σ).length = σ.length - 2 + 1 + σ.length * n := by
  simp [dpv_cert, dpv_blocks]; omega

theorem dpv_path_comp (rows : List (List SatSym)) (n a b : ℕ) (σ : List ℕ) (Rr S : Str)
    (hS : S.length = n) (hL : 2 ≤ σ.length) (hhd : σ.head? = some a)
    (hlast : σ.getLast? = some b) (hlt : ∀ v ∈ σ, v < n) (hnd : σ.Nodup)
    (hdis : ∀ v ∈ σ, S.getD v false = false)
    (hadj : ∀ i, i + 1 < σ.length → adjR (rows.take n) (σ.getD i 0) (σ.getD (i + 1) 0)) :
    ∃ S', dpv_pathF rows n a b (dpv_cert n σ ++ Rr) S = some (Rr, S') ∧ S'.length = n ∧
      ∀ v, S'.getD v false = true ↔ S.getD v false = true ∨ v ∈ σ := by
  set L := σ.length with hLdef
  set m := L - 2
  set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
  have hsg : ∀ i < L, sg i < n := fun i hi => by
    have hm : σ.getD i 0 ∈ σ := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact hlt _ hm
  have hinj : ∀ i < L, ∀ j < L, sg i = sg j → i = j := by
    intro i hi j hj h
    simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
      List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
    exact (hnd.getElem_inj_iff).1 h
  have hn0 : 0 < n := by have := hsg 0 (by omega); omega
  set Bs := dpv_blocks n σ with hBs
  have hBl : Bs.length = L * n := by simp [Bs, dpv_blocks, L]
  have hcert : dpv_cert n σ ++ Rr = List.replicate m true ++ false :: (Bs ++ Rr) := by
    simp [dpv_cert, Bs, m, L]
  have hB : ∀ i < L, ∀ v, (hv_B n (Bs ++ Rr) i).getD v false = decide (v = sg i) := by
    intro i hi v
    rw [hv_B_bit]
    by_cases hv : v < n
    · have hp' : i * n + v < σ.length * n := by rw [← hLdef]; nlinarith
      rw [List.getD_append _ _ _ _ (by rw [hBl, hLdef]; exact hp')]
      simp only [Bs, dpv_blocks, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hp', Option.map_some, Option.getD_some]
      rw [show (i * n + v) / n = i by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
          show (i * n + v) % n = v by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
      simp [hv, eq_comm, sg]
    · have := hsg i hi
      simp only [hv, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hSa : ∀ i < L, ∀ u, (dpv_Sa n (Bs ++ Rr) S i).getD u false = true ↔
      S.getD u false = true ∨ ∃ i' < i, u = sg i' := by
    intro i hi u
    rw [dpv_Sa_bit n _ S hS]
    constructor
    · rintro (h | ⟨i', hi', h⟩)
      · exact Or.inl h
      · rw [hB i' (by omega), decide_eq_true_iff] at h; exact Or.inr ⟨i', hi', h⟩
    · rintro (h | ⟨i', hi', rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i', hi', by rw [hB i' (by omega)]; simp⟩
  have hperm : ∀ i < L, hv_permOk (hv_B n (Bs ++ Rr) i) (dpv_Sa n (Bs ++ Rr) S i) = true := by
    intro i hi
    rw [hv_permOk_iff]
    refine ⟨sg i, hB i hi, ?_⟩
    rcases h : (dpv_Sa n (Bs ++ Rr) S i).getD (sg i) false
    · rfl
    · rcases (hSa i hi (sg i)).1 h with h' | ⟨i', hi', h'⟩
      · have hm : sg i ∈ σ := by
          simp only [sg]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [hdis _ hm] at h'; exact absurd h' (by simp)
      · have := hinj i hi i' (by omega) h'; omega
  have hs0 : sg 0 = a := by
    rcases σ with _ | ⟨x, σ'⟩
    · simp at hhd
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      simp [sg, hhd]
  have hta : sg (m + 1) = b := by
    rw [List.getLast?_eq_getElem?] at hlast
    show σ.getD (m + 1) 0 = _
    rw [List.getD_eq_getElem?_getD, show m + 1 = σ.length - 1 by omega, hlast]; rfl
  refine ⟨dpv_Sa n (Bs ++ Rr) S (m + 2), ?_, dpv_Sa_len n _ S hS _, fun v => ?_⟩
  · rw [dpv_pathF_iff, hcert, lpv_lead_rep, lpv_rest_rep]
    refine ⟨?_, fun i hi => ⟨hperm i (by omega), ?_⟩, hperm (m + 1) (by omega), ?_, ?_, rfl⟩
    · rw [hB 0 (by omega), hs0]; simp
    · exact (dpv_edge_iff rows n _ _ (sg i) (sg (i + 1)) (hB i (by omega)) (hB (i + 1) (by omega))
        (hsg i (by omega)) (hsg (i + 1) (by omega))).2 (hadj i (by omega))
    · rw [hB (m + 1) (by omega), hta]; simp
    · rw [List.drop_append_of_le_length (by rw [hBl]; exact le_of_eq (by congr 1; omega))]
      rw [List.drop_eq_nil_of_le (by rw [hBl]; exact le_of_eq (by congr 1; omega)),
        List.nil_append]
  · rw [dpv_Sa_bit n _ S hS]
    constructor
    · rintro (h | ⟨i', hi', h⟩)
      · exact Or.inl h
      · rw [hB i' (by omega), decide_eq_true_iff] at h
        subst h
        refine Or.inr ?_
        simp only [sg]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
        refine Or.inr ⟨i, by omega, ?_⟩
        rw [hB i hi]; simp [sg, List.getElem?_eq_getElem hi]

/-! ## All pair rows -/

/-- The conditions of `DPLang` on the path `σ` of the pair row `r`. -/
def dpv_good (rows : List (List SatSym)) (n : ℕ) (r : List SatSym) (σ : List ℕ) : Prop :=
  σ.head? = (posIdx r).head? ∧ σ.getLast? = (posIdx r).getLast? ∧ (∀ v ∈ σ, v < n) ∧
    ∀ m, m + 1 < σ.length → adjR (rows.take n) (σ.getD m 0) (σ.getD (m + 1) 0)

theorem dpv_outF_sound (rows : List (List SatSym)) (n : ℕ) : ∀ (P : List (List SatSym)) (R S : Str),
    S.length = n → dpv_outF rows n P R S = true →
    (∀ r ∈ P, (posIdx r).length = 2) ∧ ∃ σs : List (List ℕ), σs.length = P.length ∧
      σs.flatten.Nodup ∧ (∀ v ∈ σs.flatten, S.getD v false = false) ∧
      ∀ i < σs.length, dpv_good rows n (P.getD i []) (σs.getD i [])
  | [], _, _, _, _ => ⟨by simp, [], rfl, by simp, by simp, by simp⟩
  | r :: P, R, S, hS, h => by
    simp only [dpv_outF] at h
    rcases hpar : dpv_par r with _ | ⟨a, b⟩
    · rw [hpar] at h; simp at h
    rw [hpar] at h
    dsimp only at h
    rcases hpf : dpv_pathF rows n a b R S with _ | ⟨R', S'⟩
    · rw [hpf] at h; simp at h
    rw [hpf] at h
    dsimp only at h
    have hpi := dpv_par_posIdx r a b hpar
    obtain ⟨σ, -, hhd, hlast, hlt, hnd, hdis, hadj, hS', hbit⟩ :=
      dpv_path_sound rows n a b R S R' S' hS hpf
    obtain ⟨hP2, σs, hlen, hnd', hdis', hgood⟩ := dpv_outF_sound rows n P R' S' hS' h
    refine ⟨?_, σ :: σs, by simp [hlen], ?_, ?_, ?_⟩
    · intro r' hr'
      rcases List.mem_cons.1 hr' with rfl | hr'
      · rw [hpi]; rfl
      · exact hP2 r' hr'
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hnd, hnd', fun x hx y hy hxy => ?_⟩
      subst hxy
      have h1 := hdis' x hy
      have h2 := (hbit x).2 (Or.inr hx)
      rw [h1] at h2; exact absurd h2 (by simp)
    · intro v hv
      rw [List.flatten_cons, List.mem_append] at hv
      rcases hv with hv | hv
      · exact hdis v hv
      · have h1 := hdis' v hv
        rcases hc : S.getD v false
        · rfl
        · have := (hbit v).2 (Or.inl hc); rw [h1] at this; exact absurd this (by simp)
    · intro i hi
      rcases i with _ | i
      · simp only [List.getD_cons_zero]
        exact ⟨by rw [hhd, hpi]; rfl, by rw [hlast, hpi]; rfl, hlt, hadj⟩
      · simp only [List.getD_cons_succ]
        exact hgood i (by simpa using hi)

theorem dpv_two_le (σ : List ℕ) (a b : ℕ) (hab : a < b) (hhd : σ.head? = some a)
    (hlast : σ.getLast? = some b) : 2 ≤ σ.length := by
  rcases σ with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at hhd
  · simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    omega
  · simp

theorem dpv_outF_comp (rows : List (List SatSym)) (n : ℕ) : ∀ (P : List (List SatSym))
    (σs : List (List ℕ)) (S Rr : Str), S.length = n → (∀ r ∈ P, (posIdx r).length = 2) →
    σs.length = P.length → σs.flatten.Nodup → (∀ v ∈ σs.flatten, S.getD v false = false) →
    (∀ i < σs.length, dpv_good rows n (P.getD i []) (σs.getD i [])) →
    dpv_outF rows n P (σs.flatMap (dpv_cert n) ++ Rr) S = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | r :: P, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | r :: P, σ :: σs, S, Rr, hS, hP2, hl, hnd, hdis, hgood => by
    obtain ⟨a, b, hpi, hpar⟩ := dpv_par_some r (hP2 r (by simp))
    obtain ⟨hab, -⟩ := dpv_par_lt r a b hpar
    obtain ⟨hhd, hlast, hlt, hadj⟩ := hgood 0 (by simp)
    simp only [List.getD_cons_zero, hpi] at hhd hlast hlt hadj
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hdisσ : ∀ v ∈ σ, S.getD v false = false := fun v hv =>
      hdis v (by rw [List.flatten_cons]; exact List.mem_append_left _ hv)
    obtain ⟨S', hpf, hS', hbit⟩ := dpv_path_comp rows n a b σ (σs.flatMap (dpv_cert n) ++ Rr) S hS
      (dpv_two_le σ a b hab hhd (by simpa using hlast)) hhd (by simpa using hlast) hlt hnd.1
      hdisσ hadj
    have ih := dpv_outF_comp rows n P σs S' Rr hS' (fun r' h => hP2 r' (by simp [h]))
      (by simpa using hl) hnd.2.1 (fun v hv => ?_) (fun i hi => ?_)
    · simp only [List.flatMap_cons, List.append_assoc, dpv_outF, hpar, hpf]
      exact ih
    · rcases hc : S'.getD v false
      · rfl
      · rcases (hbit v).1 hc with h | h
        · rw [hdis v (by rw [List.flatten_cons]; exact List.mem_append_right _ hv)] at h
          exact absurd h (by simp)
        · exact absurd rfl (hnd.2.2 v h v hv)
    · have := hgood (i + 1) (by simpa using hi)
      simpa using this

/-! ## Short certificates -/

theorem dpv_certs_len (n : ℕ) : ∀ σs : List (List ℕ), (∀ σ ∈ σs, σ ≠ []) →
    (σs.flatMap (dpv_cert n)).length ≤ (n + 1) * σs.flatten.length
  | [], _ => by simp
  | σ :: σs, h => by
    have ih := dpv_certs_len n σs (fun σ' h' => h σ' (by simp [h']))
    have h1 : σ.length ≥ 1 := by
      have := h σ (by simp); rcases σ with _ | _ <;> simp_all
    rw [List.flatMap_cons, List.length_append, dpv_length_cert, List.flatten_cons,
      List.length_append]
    have e : (n + 1) * (σ.length + σs.flatten.length) =
        σ.length * n + σ.length + (n + 1) * σs.flatten.length := by ring
    omega

theorem dpv_dpLang_iff (w : List SatSym) :
    DPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ dpv_res w y = true := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hcl : ((clauses w).map List.length).sum + (clauses w).length ≤ w.length := by
    have := length_trunc_le w; omega
  unfold DPLang dpv_res
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp [dpv_resR]
  rw [hc] at hcl
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hcl
  set n := hr.length
  set P := rest.drop n
  have hD : (∃ hr' rest', hr :: rest = hr' :: rest' ∧
      (∀ r ∈ rest'.drop hr'.length, (posIdx r).length = 2) ∧
      ∃ σs : List (List ℕ), σs.length = (rest'.drop hr'.length).length ∧ σs.flatten.Nodup ∧
        ∀ i < σs.length, dpv_good rest' hr'.length ((rest'.drop hr'.length).getD i [])
          (σs.getD i [])) ↔
      (∀ r ∈ P, (posIdx r).length = 2) ∧ ∃ σs : List (List ℕ), σs.length = P.length ∧
        σs.flatten.Nodup ∧ ∀ i < σs.length, dpv_good rest n (P.getD i []) (σs.getD i []) := by
    constructor
    · rintro ⟨_, _, he, h⟩
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h
    · intro h; exact ⟨_, _, rfl, h⟩
  refine hD.trans ?_
  have hS0 : (List.replicate n false).length = n := by simp
  have hz : ∀ v, (List.replicate n false).getD v false = false := by
    intro v; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  constructor
  · rintro ⟨hP2, σs, hl, hnd, hgood⟩
    refine ⟨σs.flatMap (dpv_cert n), ?_, ?_⟩
    · have hne : ∀ σ ∈ σs, σ ≠ [] := by
        intro σ hσ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
        have hg := (hgood i hi).1
        rw [List.getD_eq_getElem _ _ hi] at hg
        obtain ⟨a, b, hpi, -⟩ := dpv_par_some (P.getD i []) (hP2 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
        rw [hpi] at hg
        intro he; rw [he] at hg; simp at hg
      have hfl : σs.flatten.length ≤ n := by
        have hsub : σs.flatten ⊆ List.range n := by
          intro v hv
          obtain ⟨l, hl', hv⟩ := List.mem_flatten.1 hv
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl'
          have := (hgood i hi).2.2.1
          rw [List.getD_eq_getElem _ _ hi] at this
          exact List.mem_range.2 (this v hv)
        simpa using (List.subperm_of_subset hnd hsub).length_le
      have h1 := dpv_certs_len n σs hne
      have h2 : (n + 1) * σs.flatten.length ≤ (n + 1) * n := Nat.mul_le_mul_left _ hfl
      have h3 : n + 1 ≤ w.length := by omega
      have h4 : (n + 1) * n ≤ w.length * w.length := Nat.mul_le_mul h3 (by omega)
      rw [pow_two]; omega
    · have := dpv_outF_comp rest n P σs (List.replicate n false) [] hS0 hP2 hl hnd
        (fun v _ => hz v) hgood
      rw [List.append_nil] at this
      exact this
  · rintro ⟨y, -, hy⟩
    obtain ⟨hP2, σs, hl, hnd, -, hgood⟩ := dpv_outF_sound rest n P y _ hS0 hy
    exact ⟨hP2, σs, hl, hnd, hgood⟩

end Pnp.Karp.DisjPaths
