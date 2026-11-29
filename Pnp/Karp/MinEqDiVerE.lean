import Pnp.Karp.MinEqDiVerD

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP: the outer loop and the matrix of `B`

* `mdv_oF_sound`, `mdv_oF_comp`: the outer loop accepts iff every arc `(u, v)` of `M` (with
  `v < n`) has a path along the arcs of `B`;
* `mdv_bl_getD`, `mdv_rowsB_mask`: the entries of the matrix of `B` built from the certificate;
* `mdv_pp`: the list of the `pos` entries of a matrix (its length is the count of `pos`).
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-! ## The outer loop -/

theorem mdv_oF_row_sound (B : List (List SatSym)) (n : ℕ) : ∀ (r l : List SatSym) (u v c : ℕ)
    (R : Str), sep ∉ r → mdv_oF B n (r ++ sep :: l) u v c R = true →
    (∀ j < r.length, j < c → r.getD j zero = pos →
      Relation.ReflTransGen (mdv_E B n) u (v + j)) ∧
    ∃ R', mdv_oF B n l (u + 1) 0 n R' = true
  | [], l, u, v, c, R, _, h => ⟨fun j hj => by simp at hj, R, by simpa [mdv_oF] using h⟩
  | x :: r, l, u, v, c, R, hs, h => by
    have hs' : sep ∉ r := fun e => hs (List.mem_cons_of_mem _ e)
    have hx : x ≠ sep := fun e => hs (by simp [e])
    simp only [List.cons_append] at h
    cases x with
    | sep => exact absurd rfl hx
    | pos =>
      rcases c with _ | c
      · simp only [mdv_oF] at h
        obtain ⟨-, h2⟩ := mdv_oF_row_sound B n r l u (v + 1) 0 R hs' h
        exact ⟨fun j _ hj => by omega, h2⟩
      · simp only [mdv_oF] at h
        rcases hp : mdv_pathF B n u v R with _ | R'
        · rw [hp] at h; simp at h
        rw [hp] at h
        dsimp only at h
        obtain ⟨h1, h2⟩ := mdv_oF_row_sound B n r l u (v + 1) c R' hs' h
        refine ⟨fun j hj hjc hjp => ?_, h2⟩
        rcases j with _ | j
        · exact mdv_path_sound B n u v R R' hp
        · have := h1 j (by simpa using hj) (by omega) (by simpa using hjp)
          rwa [show v + 1 + j = v + (j + 1) by omega] at this
    | zero =>
      simp only [mdv_oF] at h
      obtain ⟨h1, h2⟩ := mdv_oF_row_sound B n r l u (v + 1) (c - 1) R hs' h
      refine ⟨fun j hj hjc hjp => ?_, h2⟩
      rcases j with _ | j
      · simp at hjp
      · have := h1 j (by simpa using hj) (by omega) (by simpa using hjp)
        rwa [show v + 1 + j = v + (j + 1) by omega] at this
    | neg =>
      simp only [mdv_oF] at h
      obtain ⟨h1, h2⟩ := mdv_oF_row_sound B n r l u (v + 1) (c - 1) R hs' h
      refine ⟨fun j hj hjc hjp => ?_, h2⟩
      rcases j with _ | j
      · simp at hjp
      · have := h1 j (by simpa using hj) (by omega) (by simpa using hjp)
        rwa [show v + 1 + j = v + (j + 1) by omega] at this

theorem mdv_getD_pos_lt (r : List SatSym) (j : ℕ) (h : r.getD j zero = pos) : j < r.length := by
  by_contra hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

theorem mdv_oF_sound (B : List (List SatSym)) (n : ℕ) : ∀ (M : List (List SatSym)) (u : ℕ)
    (R : Str), (∀ r ∈ M, sep ∉ r) → mdv_oF B n (M.flatMap (· ++ [sep])) u 0 n R = true →
    ∀ i < M.length, ∀ j < n, (M.getD i []).getD j zero = pos →
      Relation.ReflTransGen (mdv_E B n) (u + i) j
  | [], _, _, _, _, i, hi, _, _, _ => by simp at hi
  | r :: M, u, R, hs, h, i, hi, j, hj, hp => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨h1, R', h2⟩ := mdv_oF_row_sound B n r _ u 0 n R (hs r (by simp)) h
    rcases i with _ | i
    · simp only [List.getD_cons_zero] at hp
      have := h1 j (mdv_getD_pos_lt r j hp) hj hp
      simpa using this
    · have := mdv_oF_sound B n M (u + 1) R' (fun r' h' => hs r' (by simp [h'])) h2 i
        (by simpa using hi) j hj (by simpa using hp)
      rwa [show u + 1 + i = u + (i + 1) by omega] at this

theorem mdv_SP_len (r : ℕ → ℕ → Prop) (n a b : ℕ) (σ : List ℕ) (h : mdv_SP r n a b σ) :
    1 ≤ σ.length ∧ σ.length ≤ n := by
  obtain ⟨hhd, -, hnd, hlt, -⟩ := h
  refine ⟨?_, ?_⟩
  · rcases σ with _ | _
    · simp at hhd
    · simp
  · have hsub : σ ⊆ List.range n := fun x hx => List.mem_range.2 (hlt x hx)
    simpa using (List.subperm_of_subset hnd hsub).length_le

theorem mdv_length_cert_le (r : ℕ → ℕ → Prop) (n a b : ℕ) (σ : List ℕ) (h : mdv_SP r n a b σ) :
    (mdv_cert n σ).length ≤ n * n + n := by
  obtain ⟨h1, h2⟩ := mdv_SP_len r n a b σ h
  rw [mdv_length_cert]
  have := Nat.mul_le_mul_right n h2
  omega

theorem mdv_oF_row_comp (B : List (List SatSym)) (n : ℕ) : ∀ (r l : List SatSym) (u v c : ℕ)
    (Rt : Str), sep ∉ r →
    (∀ j < r.length, j < c → r.getD j zero = pos → ∃ σ, mdv_SP (mdv_E B n) n u (v + j) σ) →
    mdv_oF B n l (u + 1) 0 n Rt = true →
    ∃ R, mdv_oF B n (r ++ sep :: l) u v c R = true ∧ R.length ≤ Rt.length + r.length * (n * n + n)
  | [], l, u, v, c, Rt, _, _, h => ⟨Rt, by simpa [mdv_oF] using h, by simp⟩
  | x :: r, l, u, v, c, Rt, hs, hg, h => by
    have hs' : sep ∉ r := fun e => hs (List.mem_cons_of_mem _ e)
    have hx : x ≠ sep := fun e => hs (by simp [e])
    have hg' : ∀ c', c' + 1 ≤ c → ∀ j < r.length, j < c' → r.getD j zero = pos →
        ∃ σ, mdv_SP (mdv_E B n) n u (v + 1 + j) σ := by
      intro c' hc' j hj hjc hjp
      have := hg (j + 1) (by simp; omega) (by omega) (by simpa using hjp)
      rwa [show v + (j + 1) = v + 1 + j by omega] at this
    simp only [List.cons_append, List.length_cons]
    cases x with
    | sep => exact absurd rfl hx
    | pos =>
      rcases c with _ | c
      · obtain ⟨R, h1, h2⟩ := mdv_oF_row_comp B n r l u (v + 1) 0 Rt hs'
          (fun j _ hjc _ => by omega) h
        exact ⟨R, by simpa [mdv_oF] using h1, by nlinarith⟩
      · obtain ⟨R, h1, h2⟩ := mdv_oF_row_comp B n r l u (v + 1) c Rt hs' (hg' c le_rfl) h
        obtain ⟨σ, hσ⟩ := hg 0 (by simp) (by omega) rfl
        rw [Nat.add_zero] at hσ
        refine ⟨mdv_cert n σ ++ R, ?_, ?_⟩
        · simp only [mdv_oF, mdv_path_comp B n u v σ R hσ]
          exact h1
        · have := mdv_length_cert_le _ n u v σ hσ
          simp only [List.length_append]; nlinarith
    | zero =>
      obtain ⟨R, h1, h2⟩ := mdv_oF_row_comp B n r l u (v + 1) (c - 1) Rt hs'
        (fun j hj hjc hjp => hg' (c - 1) (by omega) j hj hjc hjp |>.elim fun σ h => ⟨σ, h⟩) h
      exact ⟨R, by simpa [mdv_oF] using h1, by nlinarith⟩
    | neg =>
      obtain ⟨R, h1, h2⟩ := mdv_oF_row_comp B n r l u (v + 1) (c - 1) Rt hs'
        (fun j hj hjc hjp => hg' (c - 1) (by omega) j hj hjc hjp |>.elim fun σ h => ⟨σ, h⟩) h
      exact ⟨R, by simpa [mdv_oF] using h1, by nlinarith⟩

theorem mdv_oF_comp (B : List (List SatSym)) (n : ℕ) : ∀ (M : List (List SatSym)) (u : ℕ),
    (∀ r ∈ M, sep ∉ r) →
    (∀ i < M.length, ∀ j < n, (M.getD i []).getD j zero = pos →
      ∃ σ, mdv_SP (mdv_E B n) n (u + i) j σ) →
    ∃ R, mdv_oF B n (M.flatMap (· ++ [sep])) u 0 n R = true ∧
      R.length ≤ (M.flatMap (· ++ [sep])).length * (n * n + n)
  | [], _, _, _ => ⟨[], rfl, by simp⟩
  | r :: M, u, hs, hg => by
    obtain ⟨Rt, h1, h2⟩ := mdv_oF_comp B n M (u + 1) (fun r' h' => hs r' (by simp [h']))
      (fun i hi j hj hp => by
        have := hg (i + 1) (by simpa using hi) j hj (by simpa using hp)
        rwa [show u + (i + 1) = u + 1 + i by omega] at this)
    obtain ⟨R, h3, h4⟩ := mdv_oF_row_comp B n r _ u 0 n Rt (hs r (by simp))
      (fun j hj hjn hp => by
        have := hg 0 (by simp) j hjn (by simpa using hp)
        simpa using this) h1
    refine ⟨R, ?_, ?_⟩
    · rw [List.flatMap_cons, List.append_assoc, List.singleton_append]; exact h3
    · rw [List.flatMap_cons, List.length_append]
      simp only [List.length_append, List.length_singleton] at h4 ⊢
      nlinarith

end Pnp.Karp.MinEqDi
