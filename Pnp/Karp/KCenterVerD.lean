import Pnp.Karp.KCenterVerC

/-!
# K-CENTER ∈ NP: what the rounds mean

* `kcv_step_getD`: `kcv_step rows V` is the closed neighbourhood of `V` (`dAdj`);
* `kcv_walk0`, `kcv_walkS`: walks with at most `0` / `t + 1` edges;
* `kcv_it_getD`: the `t`-th layer from `V` is the set of vertices within `t` steps of `V`;
* `kcv_kcLang_iff`: `KCLang w ↔ ∃ y, |y| ≤ |w| ∧ kcv_vres false w y`.
-/

namespace Pnp.Karp.KCenter

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

theorem kcv_lt_of_getD {X : Str} {u : ℕ} (h : X.getD u false = true) : u < X.length := by
  by_contra hu
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact Bool.false_ne_true h

theorem kcv_lay_getD (V : Str) : ∀ (rows : List (List SatSym)) (D E : Str) (v : ℕ),
    (kcv_lay V rows D E).getD v false = true ↔ v < rows.length ∧
      (D.getD v false = true ∨ E.getD v false = true ∨ hsv_hit (rows.getD v []) V = true)
  | [], _, _, _ => by simp [kcv_lay]
  | r :: rows, D, E, 0 => by
    rcases D with _ | ⟨d, D⟩ <;> rcases E with _ | ⟨e, E⟩ <;> simp [kcv_lay, or_assoc]
  | r :: rows, D, E, v + 1 => by
    have ih := kcv_lay_getD V rows D.tail E.tail v
    rcases D with _ | ⟨d, D⟩ <;> rcases E with _ | ⟨e, E⟩ <;> simp_all [kcv_lay]

theorem kcv_step_getD (rows : List (List SatSym)) (V : Str) (hV : V.length = rows.length)
    (v : ℕ) : (kcv_step rows V).getD v false = true ↔ v < rows.length ∧
      (V.getD v false = true ∨ ∃ u, V.getD u false = true ∧ dAdj rows u v) := by
  rw [kcv_step, kcv_lay_getD, dsv_dm_getD, hsv_hit_iff]
  simp only [List.getD_nil, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨hv, ⟨u, -, h1, h2⟩ | h | ⟨p, h1, h2⟩⟩
    · exact ⟨hv, Or.inr ⟨u, h1, Or.inl h2⟩⟩
    · exact ⟨hv, Or.inl h⟩
    · exact ⟨hv, Or.inr ⟨p, h1, Or.inr h2⟩⟩
  · rintro ⟨hv, h | ⟨u, h1, h2 | h2⟩⟩
    · exact ⟨hv, Or.inr (Or.inl h)⟩
    · exact ⟨hv, Or.inl ⟨u, hV ▸ kcv_lt_of_getD h1, h1, h2⟩⟩
    · exact ⟨hv, Or.inr (Or.inr ⟨u, h1, h2⟩)⟩

/-! ## Walks -/

theorem kcv_walk0 (rows : List (List SatSym)) (u v : ℕ) :
    WalkLe rows 0 u v ↔ u = v ∧ u < rows.length := by
  constructor
  · rintro ⟨p, h1, h2, h3, h4, -⟩
    match p, h1, h2, h3, h4 with
    | [a], h1, h2, _, h4 =>
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
      subst h1; subst h2
      exact ⟨rfl, h4 _ (by simp)⟩
    | _ :: _ :: _, _, _, h3, _ => simp at h3
  · rintro ⟨rfl, hu⟩
    exact ⟨[u], by simp, by simp, le_rfl, by simpa using hu, List.isChain_singleton u⟩

theorem kcv_walk_mono {rows : List (List SatSym)} {t u v : ℕ} (h : WalkLe rows t u v) :
    WalkLe rows (t + 1) u v := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := h
  exact ⟨p, h1, h2, by omega, h4, h5⟩

theorem kcv_walkS (rows : List (List SatSym)) (t u v : ℕ) :
    WalkLe rows (t + 1) u v ↔ WalkLe rows t u v ∨
      ∃ x, WalkLe rows t u x ∧ dAdj rows x v ∧ v < rows.length := by
  constructor
  · rintro ⟨p, h1, h2, h3, h4, h5⟩
    by_cases hl : p.length ≤ t + 1
    · exact Or.inl ⟨p, h1, h2, hl, h4, h5⟩
    · right
      rcases List.eq_nil_or_concat p with rfl | ⟨q, a, rfl⟩
      · simp at h1
      · rw [List.concat_eq_append] at h1 h2 h3 h4 h5 hl
        have hq : q ≠ [] := by rintro rfl; simp at hl
        simp at h2
        subst h2
        obtain ⟨hc1, -, hc3⟩ := List.isChain_append.1 h5
        refine ⟨q.getLast hq, ⟨q, ?_, List.getLast?_eq_some_getLast hq, ?_, fun x hx => h4 x (by simp [hx]),
          hc1⟩, hc3 _ (by simp [List.getLast?_eq_some_getLast hq]) _ (by simp), h4 _ (by simp)⟩
        · rwa [List.head?_append_of_ne_nil _ hq] at h1
        · simp at h3; omega
  · rintro (h | ⟨x, ⟨q, h1, h2, h3, h4, h5⟩, hx, hv⟩)
    · exact kcv_walk_mono h
    · have hq : q ≠ [] := by rintro rfl; simp at h1
      refine ⟨q ++ [v], by rw [List.head?_append_of_ne_nil _ hq]; exact h1, by simp, by simp; omega,
        fun y hy => ?_, List.IsChain.append h5 (List.isChain_singleton v) ?_⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact h4 y hy
        · simp at hy; subst hy; exact hv
      · intro a ha b hb
        rw [h2] at ha
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
        subst ha; subst hb; exact hx

/-! ## The layers -/

theorem kcv_it_succ (rows : List (List SatSym)) : ∀ (t : ℕ) (V : Str),
    kcv_it rows (t + 1) V = kcv_step rows (kcv_it rows t V)
  | 0, _ => rfl
  | t + 1, V => kcv_it_succ rows t (kcv_step rows V)

theorem kcv_it_getD (rows : List (List SatSym)) (V : Str) (hV : V.length = rows.length) :
    ∀ (t v : ℕ), (kcv_it rows t V).getD v false = true ↔
      v < rows.length ∧ ∃ u, V.getD u false = true ∧ WalkLe rows t u v
  | 0, v => by
    simp only [kcv_it, kcv_walk0]
    constructor
    · intro h
      have := hV ▸ kcv_lt_of_getD h
      exact ⟨this, v, h, rfl, this⟩
    · rintro ⟨-, u, h, rfl, -⟩; exact h
  | t + 1, v => by
    rw [kcv_it_succ, kcv_step_getD _ _ (kcv_it_length rows t V hV)]
    simp only [kcv_it_getD rows V hV t, kcv_walkS]
    constructor
    · rintro ⟨hv, ⟨-, u, hu, hw⟩ | ⟨x, ⟨-, u, hu, hw⟩, hx⟩⟩
      · exact ⟨hv, u, hu, Or.inl hw⟩
      · exact ⟨hv, u, hu, Or.inr ⟨x, hw, hx, hv⟩⟩
    · rintro ⟨hv, u, hu, hw | ⟨x, hw, hx, -⟩⟩
      · exact ⟨hv, Or.inl ⟨hv, u, hu, hw⟩⟩
      · refine ⟨hv, Or.inr ⟨x, ⟨?_, u, hu, hw⟩, hx⟩⟩
        obtain ⟨p, -, h2, -, h4, -⟩ := hw
        exact h4 x (List.mem_of_getLast? h2)

theorem kcv_all_iff (X : Str) : X.all id = true ↔ ∀ v < X.length, X.getD v false = true := by
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    rw [List.getD_eq_getElem _ _ hv]
    exact h _ (List.getElem_mem hv)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i hi
    rwa [List.getD_eq_getElem _ _ hi] at this

/-! ## The certificate -/

/-- The indicator certificate of a set of vertices `< n`. -/
def kcv_cert (n : ℕ) (D : Finset ℕ) : Str := (List.range n).map fun p => decide (p ∈ D)

theorem kcv_cert_pad (n : ℕ) (D : Finset ℕ) (hD : ∀ u ∈ D, u < n) (p : ℕ) :
    (hsv_pad (kcv_cert n D) n).getD p false = decide (p ∈ D) := by
  rw [hsv_pad_getD]
  by_cases hp : p < n
  · rw [List.getD_eq_getElem _ _ (by simpa [kcv_cert] using hp)]
    simp [kcv_cert, hp]
  · have : p ∉ D := fun h => hp (hD p h)
    simp [hp, this]

theorem kcv_cert_count (n : ℕ) (D : Finset ℕ) (hD : ∀ u ∈ D, u < n) :
    (hsv_pad (kcv_cert n D) n).count true = D.card := by
  rw [hsv_count_pad]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    rw [List.getD_eq_getElem _ _ (by simpa [kcv_cert] using hp)] at h
    simpa [kcv_cert] using h
  · intro h
    refine ⟨hD p h, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa [kcv_cert] using hD p h)]
    simpa [kcv_cert] using h

/-- The set of vertices of a certificate. -/
def kcv_set (n : ℕ) (y : Str) : Finset ℕ := (Finset.range n).filter fun p => y.getD p false = true

theorem kcv_set_mem (n : ℕ) (y : Str) (u : ℕ) :
    u ∈ kcv_set n y ↔ (hsv_pad y n).getD u false = true := by
  rw [hsv_pad_getD]; simp [kcv_set]

theorem kcv_rows_le (w : List SatSym) (kr br : List SatSym) (rows : List (List SatSym))
    (hc : clauses w = kr :: br :: rows) :
    kr.length + br.length + (rows.map List.length).sum + rows.length + 2 ≤ w.length := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  rw [hc] at hsum
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  omega

/-! ## Correctness -/

theorem kcv_kcLang_iff (w : List SatSym) :
    KCLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ kcv_vres false w y = true := by
  unfold KCLang kcv_vres
  rcases hc : clauses w with _ | ⟨kr, _ | ⟨br, rows⟩⟩
  · simp [kcv_lres]
  · simp [kcv_lres]
  · have hle := kcv_rows_le w kr br rows hc
    simp only [kcv_lres, kcv_fres, Bool.false_eq_true, if_false, Bool.and_eq_true,
      decide_eq_true_eq, List.cons.injEq]
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, D, hcard, hD, hcov⟩
      refine ⟨kcv_cert rows.length D, by simp [kcv_cert]; omega, ?_, ?_⟩
      · rw [kcv_cert_count _ _ hD]; exact hcard
      · have hPl := hsv_pad_length (kcv_cert rows.length D) rows.length
        rw [kcv_all_iff, kcv_it_length _ _ _ hPl]
        intro v hv
        rw [kcv_it_getD _ _ hPl]
        obtain ⟨u, hu, hw⟩ := hcov v hv
        exact ⟨hv, u, by rw [kcv_cert_pad _ _ hD]; simpa using hu, hw⟩
    · rintro ⟨y, -, hcnt, hall⟩
      have hPl := hsv_pad_length y rows.length
      refine ⟨kr, br, rows, ⟨rfl, rfl, rfl⟩, kcv_set rows.length y, ?_, ?_, ?_⟩
      · rw [kcv_set, ← hsv_count_pad]; exact hcnt
      · intro u hu; exact Finset.mem_range.1 (Finset.mem_filter.1 hu).1
      · intro v hv
        rw [kcv_all_iff, kcv_it_length _ _ _ hPl] at hall
        obtain ⟨-, u, hu, hw⟩ := (kcv_it_getD _ _ hPl _ v).1 (hall v hv)
        exact ⟨u, (kcv_set_mem _ _ _).2 hu, hw⟩

end Pnp.Karp.KCenter
