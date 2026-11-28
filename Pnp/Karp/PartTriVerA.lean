import Pnp.Karp.PartTriVer
import Pnp.Karp.HamNP

/-!
# PARTITION INTO TRIANGLES ∈ NP: what the verifier checks

With `n = |clauses w|` and the blocks `B_i = hv_B n y i` of the certificate (and their unions
`hv_Sacc n y i`, `Pnp/Karp/HamNP.lean`):

* `ptv_res_iff`: `ptv_res w y` iff `3 ∣ n` and for every triple `i = 3t < n`, the blocks
  `B_i, B_{i+1}, B_{i+2}` each have exactly one `true` bit at a position no earlier block has,
  and the pairs `B_i B_{i+1}`, `B_{i+1} B_{i+2}`, `B_{i+2} B_i` are joined by a `pos` entry
  (`ptv_T3`).
* Some list facts for the certificate construction: `ptv_cnt3` (a range has three elements with
  a given quotient by `3`), `ptv_blocks` (in a concatenation of blocks of length `3`, entries of
  one triple come from the same block).
-/

namespace Pnp.Karp.PartTri

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- The checks of the triple starting at block `i`. -/
def ptv_T3 (rows : List (List SatSym)) (n : ℕ) (y : Str) (i : ℕ) : Prop :=
  hv_permOk (hv_B n y i) (hv_Sacc n y i) = true ∧
  hv_permOk (hv_B n y (i + 1)) (hv_Sacc n y (i + 1)) = true ∧
  hv_permOk (hv_B n y (i + 2)) (hv_Sacc n y (i + 2)) = true ∧
  hv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true ∧
  hv_edgeB rows (hv_B n y (i + 1)) (hv_B n y (i + 2)) = true ∧
  hv_edgeB rows (hv_B n y (i + 2)) (hv_B n y i) = true

theorem ptv_drop_succ (n : ℕ) (y : Str) (j : ℕ) :
    (y.drop (j * n)).drop n = y.drop ((j + 1) * n) := by
  rw [List.drop_drop]; congr 1; ring

theorem ptv_triOk_eq (rows : List (List SatSym)) (n : ℕ) (y : Str) (j : ℕ) :
    ptv_triOk rows n (y.drop (j * n)) (hv_Sacc n y j) = true ↔ ptv_T3 rows n y j := by
  simp only [ptv_triOk, ptv_drop_succ, ptv_T3, Bool.and_eq_true]
  have e1 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
  have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
  have e3 : hv_tk n (y.drop ((j + 1 + 1) * n)) = hv_B n y (j + 2) := rfl
  have s1 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
  have s2 : hv_orV (hv_B n y (j + 1)) (hv_Sacc n y (j + 1)) = hv_Sacc n y (j + 2) := rfl
  rw [e1, e2, e3, s1, s2]
  tauto

theorem ptv_S3_eq (n : ℕ) (y : Str) (j : ℕ) :
    ptv_S3 n (y.drop (j * n)) (hv_Sacc n y j) = hv_Sacc n y (j + 3) := by
  simp only [ptv_S3, ptv_drop_succ]
  rfl

theorem ptv_mainF_iff (rows : List (List SatSym)) (n : ℕ) (y : Str) : ∀ (m j : ℕ),
    ptv_mainF rows n m (y.drop (j * n)) (hv_Sacc n y j) = true ↔
      m % 3 = 0 ∧ ∀ t, 3 * t < m → ptv_T3 rows n y (j + 3 * t)
  | 0, j => by simp [ptv_mainF]
  | 1, j => by simp [ptv_mainF]
  | 2, j => by simp [ptv_mainF]
  | m + 3, j => by
    have ih := ptv_mainF_iff rows n y m (j + 3)
    rw [ptv_mainF, Bool.and_eq_true, ptv_triOk_eq, ptv_S3_eq, ptv_drop_succ, ptv_drop_succ,
      ptv_drop_succ, show j + 1 + 1 + 1 = j + 3 by ring, ih]
    constructor
    · rintro ⟨h0, hm, h⟩
      refine ⟨by omega, fun t ht => ?_⟩
      rcases t with _ | t
      · simpa using h0
      · have := h t (by omega)
        rwa [show j + 3 + 3 * t = j + 3 * (t + 1) by ring] at this
    · rintro ⟨hm, h⟩
      refine ⟨by simpa using h 0 (by omega), by omega, fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show j + 3 + 3 * t = j + 3 * (t + 1) by ring]

theorem ptv_res_iff (w : List SatSym) (y : Str) :
    ptv_res w y = true ↔ (clauses w).length % 3 = 0 ∧
      ∀ t, 3 * t < (clauses w).length → ptv_T3 (clauses w) (clauses w).length y (3 * t) := by
  have h := ptv_mainF_iff (clauses w) (clauses w).length y (clauses w).length 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at h
  exact h

/-! ## List facts -/

theorem ptv_cnt3 (t : ℕ) : ∀ n : ℕ,
    ((List.range n).filter (fun i => decide (i / 3 = t))).length = min (n - 3 * t) 3
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, ptv_cnt3 t n]
    by_cases h : n / 3 = t
    · simp only [h, decide_true, List.filter_cons_of_pos, List.filter_nil, List.length_singleton]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.filter_nil, List.length_nil]
      omega

theorem ptv_getD_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

theorem ptv_blocks (c : ℕ → ℕ) (f : ℕ → List ℕ) : ∀ D : List ℕ,
    (∀ t ∈ D, (f t).length = 3 ∧ ∀ x ∈ f t, c x = t) →
    (D.flatMap f).length = 3 * D.length ∧
      ∀ i j, i < (D.flatMap f).length → j < (D.flatMap f).length → i / 3 = j / 3 →
        c ((D.flatMap f).getD i 0) = c ((D.flatMap f).getD j 0)
  | [], _ => by simp
  | t :: D, h => by
    obtain ⟨ih1, ih2⟩ := ptv_blocks c f D (fun t' ht' => h t' (by simp [ht']))
    obtain ⟨hl, hc⟩ := h t (by simp)
    rw [List.flatMap_cons]
    refine ⟨by simp [hl, ih1]; ring, fun i j hi hj hij => ?_⟩
    simp only [List.length_append, hl] at hi hj
    by_cases hi3 : i < 3
    · have hj3 : j < 3 := by omega
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      rw [hc _ (ptv_getD_mem (by omega)), hc _ (ptv_getD_mem (by omega))]
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        hl]
      exact ih2 _ _ (by omega) (by omega) (by omega)

end Pnp.Karp.PartTri
