import Pnp.Karp.PathPartVer
import Pnp.Karp.PartTriVerA

/-!
# PARTITION INTO PATHS OF LENGTH 2 ∈ NP: what the verifier checks

With `n = |clauses w|` and the blocks `B_i = hv_B n y i` of the certificate (and their unions
`hv_Sacc n y i`, `Pnp/Karp/HamNP.lean`):

* `ppv_res_iff`: `ppv_res w y` iff `3 ∣ n` and for every triple `i = 3t < n`, the blocks
  `B_i, B_{i+1}, B_{i+2}` each have exactly one `true` bit at a position no earlier block has,
  and the pairs `B_i B_{i+1}`, `B_{i+1} B_{i+2}`, `B_{i+2} B_{i+1}` are joined by a `pos` entry
  (`ppv_T3`: the middle block is the centre of the class).

This is `ptv_res_iff` of `Pnp/Karp/PartTriVerA.lean` with the last edge check changed.
-/

namespace Pnp.Karp.PathPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham
  Pnp.Karp.PartTri

/-- The checks of the triple starting at block `i`. -/
def ppv_T3 (rows : List (List SatSym)) (n : ℕ) (y : Str) (i : ℕ) : Prop :=
  hv_permOk (hv_B n y i) (hv_Sacc n y i) = true ∧
  hv_permOk (hv_B n y (i + 1)) (hv_Sacc n y (i + 1)) = true ∧
  hv_permOk (hv_B n y (i + 2)) (hv_Sacc n y (i + 2)) = true ∧
  hv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true ∧
  hv_edgeB rows (hv_B n y (i + 1)) (hv_B n y (i + 2)) = true ∧
  hv_edgeB rows (hv_B n y (i + 2)) (hv_B n y (i + 1)) = true

theorem ppv_triOk_eq (rows : List (List SatSym)) (n : ℕ) (y : Str) (j : ℕ) :
    ppv_triOk rows n (y.drop (j * n)) (hv_Sacc n y j) = true ↔ ppv_T3 rows n y j := by
  simp only [ppv_triOk, ptv_drop_succ, ppv_T3, Bool.and_eq_true]
  have e1 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
  have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
  have e3 : hv_tk n (y.drop ((j + 1 + 1) * n)) = hv_B n y (j + 2) := rfl
  have s1 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
  have s2 : hv_orV (hv_B n y (j + 1)) (hv_Sacc n y (j + 1)) = hv_Sacc n y (j + 2) := rfl
  rw [e1, e2, e3, s1, s2]
  tauto

theorem ppv_mainF_iff (rows : List (List SatSym)) (n : ℕ) (y : Str) : ∀ (m j : ℕ),
    ppv_mainF rows n m (y.drop (j * n)) (hv_Sacc n y j) = true ↔
      m % 3 = 0 ∧ ∀ t, 3 * t < m → ppv_T3 rows n y (j + 3 * t)
  | 0, j => by simp [ppv_mainF]
  | 1, j => by simp [ppv_mainF]
  | 2, j => by simp [ppv_mainF]
  | m + 3, j => by
    have ih := ppv_mainF_iff rows n y m (j + 3)
    rw [ppv_mainF, Bool.and_eq_true, ppv_triOk_eq, ptv_S3_eq, ptv_drop_succ, ptv_drop_succ,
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

theorem ppv_res_iff (w : List SatSym) (y : Str) :
    ppv_res w y = true ↔ (clauses w).length % 3 = 0 ∧
      ∀ t, 3 * t < (clauses w).length → ppv_T3 (clauses w) (clauses w).length y (3 * t) := by
  have h := ppv_mainF_iff (clauses w) (clauses w).length y (clauses w).length 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at h
  exact h

end Pnp.Karp.PathPart
