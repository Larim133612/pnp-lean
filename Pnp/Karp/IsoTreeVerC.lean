import Pnp.Karp.IsoTreeVerB
import Pnp.Karp.MaxLeafVerC

/-!
# ISOMORPHIC SPANNING TREE ∈ NP: what the verifier checks

* bit lemmas: shifted scans (`isv_eT_iff`), the set difference (`isv_getD_mn`), lookups
  (`isv_lkZ_one`);
* the blocks of a certificate: `isv_Fb` (bijection blocks), `isv_V` (vertex blocks: `B_0`,
  then the `A_i`), `isv_D` (parent blocks);
* `isv_res_iff`: the verifier accepts iff `n = 0`, or the `F_u` form a permutation, `B_0` is
  one-hot without a `T`-loop, and every step passes `isv_step`.
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

/-! ## Bits -/

theorem isv_getD_rep_append (n : ℕ) (X : Str) (u : ℕ) :
    (List.replicate n false ++ X).getD u false = (decide (n ≤ u) && X.getD (u - n) false) := by
  by_cases hu : u < n
  · rw [List.getD_append _ _ _ _ (by simpa using hu), dcv_getD_rep]
    simp; omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp; omega

theorem isv_rows_drop (rows : List (List SatSym)) (n u : ℕ) :
    (rows.getD (n + u) []) = (rows.drop n).getD u [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem isv_goS_sh (rows : List (List SatSym)) (n : ℕ) (X Y : Str) :
    hv_goS Y rows (List.replicate n false ++ X) = true ↔
      ∃ u v, X.getD u false = true ∧ Y.getD v false = true ∧ entR (rows.drop n) u v = pos := by
  rw [hv_goS_iff]
  constructor
  · rintro ⟨u, v, h1, h2, h3⟩
    rw [isv_getD_rep_append, Bool.and_eq_true, decide_eq_true_iff] at h1
    refine ⟨u - n, v, h1.2, h2, ?_⟩
    unfold entR
    rw [← isv_rows_drop, show n + (u - n) = u by omega]
    exact h3
  · rintro ⟨u, v, h1, h2, h3⟩
    refine ⟨n + u, v, ?_, h2, ?_⟩
    · rw [isv_getD_rep_append, Nat.add_sub_cancel_left, h1]; simp
    · rw [isv_rows_drop]; exact h3

theorem isv_eT_iff (rows : List (List SatSym)) (n : ℕ) (X Y : Str) :
    isv_eT rows n X Y = true ↔ ∃ u v, entR (rows.drop n) u v = pos ∧
      ((X.getD u false = true ∧ Y.getD v false = true) ∨
        (Y.getD u false = true ∧ X.getD v false = true)) := by
  rw [isv_eT, Bool.or_eq_true, isv_goS_sh, isv_goS_sh]
  constructor
  · rintro (⟨u, v, h1, h2, h3⟩ | ⟨u, v, h1, h2, h3⟩)
    · exact ⟨u, v, h3, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨u, v, h3, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨u, v, h3, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨u, v, h1, h2, h3⟩
    · exact Or.inr ⟨u, v, h1, h2, h3⟩

theorem isv_getD_mn : ∀ (S D : Str) (v : ℕ),
    (isv_mn S D).getD v false = (S.getD v false && !(D.getD v false))
  | [], D, v => by simp [isv_mn]
  | x :: S, D, 0 => by cases D <;> simp [isv_mn]
  | x :: S, D, v + 1 => by
    rw [isv_mn, hv_getD_cons_succ, isv_getD_mn S D.tail v, hv_getD_cons_succ, hv_getD_tail]

theorem isv_lkZ_allF (n : ℕ) : ∀ (sel R Z : Str), (∀ v, sel.getD v false = false) →
    isv_lkZ n sel R Z = Z
  | [], _, _, _ => rfl
  | b :: sel, R, Z, h => by
    have hb : b = false := by simpa using h 0
    subst hb
    rw [isv_lkZ]
    exact isv_lkZ_allF n sel _ _ (fun v => by simpa using h (v + 1))

theorem isv_lkZ_one (n : ℕ) : ∀ (sel R Z : Str) (u : ℕ), u < sel.length →
    (∀ v, sel.getD v false = decide (v = u)) →
    isv_lkZ n sel R Z = hv_tk n (R.drop (u * n)) ++ Z
  | [], _, _, u, hu, _ => by simp at hu
  | b :: sel, R, Z, 0, _, h => by
    have hb : b = true := by simpa using h 0
    subst hb
    rw [isv_lkZ, if_pos rfl, isv_lkZ_allF n sel _ _ (fun v => by simpa using h (v + 1))]
    simp
  | b :: sel, R, Z, u + 1, hu, h => by
    have hb : b = false := by simpa using h 0
    subst hb
    simp only [isv_lkZ, Bool.false_eq_true, if_false]
    rw [isv_lkZ_one n sel _ Z u (by simpa using hu) (fun v => by simpa using h (v + 1))]
    simp only [List.drop_drop]
    congr 3
    ring

/-- Block `u` of the bijection. -/
def isv_Fb (n : ℕ) (y : Str) (u : ℕ) : Str := hv_tk n (y.drop (u * n))

theorem isv_length_Fb (n : ℕ) (y : Str) (u : ℕ) : (isv_Fb n y u).length = n := hv_length_tk _ _

/-- A lookup in the stored bijection blocks. -/
theorem isv_getD_lk (n : ℕ) (y R sel : Str) (u : ℕ) (hu : u < n) (hl : sel.length = n)
    (hs : ∀ v, sel.getD v false = decide (v = u)) (v : ℕ) :
    (isv_lkZ n sel (hv_tk (n * n) y ++ R) []).getD v false = (isv_Fb n y u).getD v false := by
  rw [isv_lkZ_one n sel _ [] u (by omega) hs, List.append_nil, isv_Fb, hv_getD_tk, hv_getD_tk,
    dcv_getD_drop, dcv_getD_drop]
  by_cases hv : v < n
  · have hlt : u * n + v < n * n := by
      have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
    rw [List.getD_append _ _ _ _ (by simpa [hv_length_tk] using hlt), hv_getD_tk]
    simp [hlt]
  · simp [hv]

/-! ## The blocks of a certificate -/

/-- Vertex block `i`: `B_0`, then the `A_i`. -/
def isv_V (n : ℕ) (y : Str) : ℕ → Str
  | 0 => hv_tk n (y.drop (n * n))
  | i + 1 => hv_tk n (y.drop (n * n + n + 2 * n * i))

/-- The parent block of step `i` (vertex `σ_{i+1}`). -/
def isv_D (n : ℕ) (y : Str) (i : ℕ) : Str := hv_tk n (y.drop (n * n + 2 * n + 2 * n * i))

theorem isv_length_V (n : ℕ) (y : Str) : ∀ i, (isv_V n y i).length = n
  | 0 => hv_length_tk _ _
  | _ + 1 => hv_length_tk _ _

theorem isv_length_D (n : ℕ) (y : Str) (i : ℕ) : (isv_D n y i).length = n := hv_length_tk _ _

/-- The checks of step `i` (vertex `σ_{i+1}`). -/
def isv_step (rows : List (List SatSym)) (n : ℕ) (y : Str) (i : ℕ) : Prop :=
  hv_permOk (isv_D n y i) [] = true ∧
  dcv_hit (isv_D n y i) (dcv_acc (isv_V n y) (List.replicate n false) (i + 1)) = true ∧
  hv_permOk (isv_V n y (i + 1)) (dcv_acc (isv_V n y) (List.replicate n false) (i + 1)) = true ∧
  isv_eT rows n (isv_V n y (i + 1)) (isv_D n y i) = true ∧
  isv_eT rows n (isv_V n y (i + 1))
    (isv_mn (dcv_acc (isv_V n y) (List.replicate n false) (i + 2)) (isv_D n y i)) = false ∧
  hv_edgeB rows (isv_lkZ n (isv_V n y (i + 1)) (hv_tk (n * n) y ++ y.drop (n * n + 2 * n + 2 * n * i + n)) [])
    (isv_lkZ n (isv_D n y i) (hv_tk (n * n) y ++ y.drop (n * n + 2 * n + 2 * n * i + n)) []) = true

theorem isv_mainF_iff (rows : List (List SatSym)) (n : ℕ) (y : Str) : ∀ (k j : ℕ),
    isv_mainF rows n (hv_tk (n * n) y) k (y.drop (n * n + n + 2 * n * j))
      (dcv_acc (isv_V n y) (List.replicate n false) (j + 1)) = true ↔
      ∀ i, j ≤ i → i < j + k → isv_step rows n y i
  | 0, j => by
    simp only [isv_mainF, true_iff]
    intro i h1 h2; omega
  | k + 1, j => by
    have ih := isv_mainF_iff rows n y k (j + 1)
    have e1 : (y.drop (n * n + n + 2 * n * j)).drop n = y.drop (n * n + 2 * n + 2 * n * j) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : (y.drop (n * n + 2 * n + 2 * n * j)).drop n =
        y.drop (n * n + n + 2 * n * (j + 1)) := by
      rw [List.drop_drop]; congr 1; ring
    have e3 : y.drop (n * n + n + 2 * n * (j + 1)) = y.drop (n * n + 2 * n + 2 * n * j + n) := by
      congr 1; ring
    have key : isv_mainF rows n (hv_tk (n * n) y) (k + 1) (y.drop (n * n + n + 2 * n * j))
        (dcv_acc (isv_V n y) (List.replicate n false) (j + 1)) =
        ((hv_permOk (isv_D n y j) [] &&
          (dcv_hit (isv_D n y j) (dcv_acc (isv_V n y) (List.replicate n false) (j + 1)) &&
          (hv_permOk (isv_V n y (j + 1)) (dcv_acc (isv_V n y) (List.replicate n false) (j + 1)) &&
          (isv_eT rows n (isv_V n y (j + 1)) (isv_D n y j) &&
          (!isv_eT rows n (isv_V n y (j + 1))
            (isv_mn (dcv_acc (isv_V n y) (List.replicate n false) (j + 2)) (isv_D n y j)) &&
          hv_edgeB rows (isv_lkZ n (isv_V n y (j + 1))
              (hv_tk (n * n) y ++ y.drop (n * n + 2 * n + 2 * n * j + n)) [])
            (isv_lkZ n (isv_D n y j)
              (hv_tk (n * n) y ++ y.drop (n * n + 2 * n + 2 * n * j + n)) [])))))) &&
        isv_mainF rows n (hv_tk (n * n) y) k (y.drop (n * n + n + 2 * n * (j + 1)))
          (dcv_acc (isv_V n y) (List.replicate n false) (j + 1 + 1))) := by
      rw [isv_mainF, isv_ok, e1, e2, ← e3]; rfl
    rw [key, Bool.and_eq_true, ih]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h3⟩ i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · obtain ⟨a, b, c, d, e, f⟩ := h1
        exact ⟨a, b, c, d, e, f⟩
      · exact h3 i (by omega) (by omega)
    · intro h
      obtain ⟨a, b, c, d, e, f⟩ := h j le_rfl (by omega)
      exact ⟨⟨a, b, c, d, e, f⟩, fun i hi1 hi2 => h i (by omega) (by omega)⟩

theorem isv_fF_iff (n : ℕ) (y : Str) : ∀ (k j : ℕ),
    isv_fF n k (y.drop (j * n)) (dcv_acc (isv_Fb n y) (List.replicate n false) j) = true ↔
      ∀ u, j ≤ u → u < j + k →
        hv_permOk (isv_Fb n y u) (dcv_acc (isv_Fb n y) (List.replicate n false) u) = true
  | 0, j => by
    simp only [isv_fF, true_iff]
    intro i h1 h2; omega
  | k + 1, j => by
    have ih := isv_fF_iff n y k (j + 1)
    have e1 : (y.drop (j * n)).drop n = y.drop ((j + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have key : isv_fF n (k + 1) (y.drop (j * n)) (dcv_acc (isv_Fb n y) (List.replicate n false) j) =
        (hv_permOk (isv_Fb n y j) (dcv_acc (isv_Fb n y) (List.replicate n false) j) &&
          isv_fF n k (y.drop ((j + 1) * n))
            (dcv_acc (isv_Fb n y) (List.replicate n false) (j + 1))) := by
      rw [isv_fF, e1]; rfl
    rw [key, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h3⟩ i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact h1
      · exact h3 i (by omega) (by omega)
    · intro h
      exact ⟨h j le_rfl (by omega), fun i hi1 hi2 => h i (by omega) (by omega)⟩

theorem isv_res_iff (rows : List (List SatSym)) (n : ℕ) (y : Str) :
    isv_res rows n y = true ↔ n = 0 ∨
      ((∀ u < n, hv_permOk (isv_Fb n y u)
          (dcv_acc (isv_Fb n y) (List.replicate n false) u) = true) ∧
        hv_permOk (isv_V n y 0) (List.replicate n false) = true ∧
        isv_eT rows n (isv_V n y 0) (isv_V n y 0) = false ∧
        ∀ i < n - 1, isv_step rows n y i) := by
  have hF := isv_fF_iff n y n 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hF
  have hM := isv_mainF_iff rows n y (n - 1) 0
  have e : y.drop (n * n + n + 2 * n * 0) = (y.drop (n * n)).drop n := by
    rw [List.drop_drop]; congr 1
  rw [e] at hM
  change isv_mainF rows n (hv_tk (n * n) y) (n - 1) ((y.drop (n * n)).drop n)
    (hv_orV (hv_tk n (y.drop (n * n))) (List.replicate n false)) = true ↔ _ at hM
  unfold isv_res
  simp only [Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true']
  change _ ∨ (isv_fF n n y (dcv_acc (isv_Fb n y) (List.replicate n false) 0) = true ∧ _) ↔ _
  rw [hF, hM]
  constructor
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun u hu => h1 u (Nat.zero_le _) hu, h2, h3,
        fun i hi => h4 i (Nat.zero_le _) (by omega)⟩
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun u _ hu => h1 u hu, h2, h3, fun i _ hi => h4 i (by omega)⟩

end Pnp.Karp.IsoTree
