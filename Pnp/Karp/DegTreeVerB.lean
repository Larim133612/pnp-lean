import Pnp.Karp.DegTreeVer
import Pnp.Karp.HamNP

/-!
# DEGREE-CONSTRAINED SPANNING TREE ∈ NP: what the verifier checks

* bit lemmas for the compression `dcv_comp`, the hit check `dcv_hit` and the accumulated seen
  vectors `dcv_acc`; the generic permutation chain (`dcv_chain_sound`, `dcv_chain_complete`);
* the blocks of a certificate: `dcv_V` (vertex blocks: `B_0` and the compressions of the `A_i`),
  `dcv_E` (slot blocks `A_1, D_1, A_2, D_2, …`), `dcv_C` (their compressions);
* `dcv_vres_iff`: the verifier accepts iff `n = 0`, or `B_0` is one-hot and every step `i`
  passes `dcv_step`.
-/

namespace Pnp.Karp.DegTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-! ## Bits -/

theorem dcv_getD_lt {X : Str} {u : ℕ} (h : X.getD u false = true) : u < X.length := by
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact absurd h (by simp)

theorem dcv_getD_drop (R : Str) (a c : ℕ) : (R.drop a).getD c false = R.getD (a + c) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem dcv_getD_rep (n u : ℕ) : (List.replicate n false).getD u false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem dcv_anyT_iff : ∀ X : Str, hv_anyT X = true ↔ ∃ v, X.getD v false = true
  | [] => by simp [hv_anyT]
  | x :: X => by
    rw [hv_anyT, Bool.or_eq_true, dcv_anyT_iff X]
    constructor
    · rintro (h | ⟨v, h⟩)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨v + 1, by simpa using h⟩
    · rintro ⟨v, h⟩
      rcases v with _ | v
      · left; simpa using h
      · right; exact ⟨v, by simpa using h⟩

theorem dcv_getD_comp : ∀ (m K : ℕ) (R : Str) (u : ℕ),
    (dcv_comp m K R).getD u false = true ↔ u < m ∧ ∃ c < K, R.getD (u * K + c) false = true
  | 0, K, R, u => by simp [dcv_comp]
  | m + 1, K, R, 0 => by
    simp only [dcv_comp, List.getD_cons_zero, dcv_anyT_iff, hv_getD_tk, Bool.and_eq_true,
      decide_eq_true_iff]
    simp
  | m + 1, K, R, u + 1 => by
    rw [dcv_comp, hv_getD_cons_succ, dcv_getD_comp m K (R.drop K) u]
    simp only [dcv_getD_drop]
    constructor
    · rintro ⟨h1, c, hc, h⟩
      exact ⟨by omega, c, hc, by rwa [show (u + 1) * K + c = K + (u * K + c) by ring]⟩
    · rintro ⟨h1, c, hc, h⟩
      exact ⟨by omega, c, hc, by rwa [show (u + 1) * K + c = K + (u * K + c) by ring] at h⟩

theorem dcv_divmod (a c K : ℕ) (hc : c < K) : (a * K + c) / K = a ∧ (a * K + c) % K = c := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-- The compression of a one-hot block of `n K` bits (at `q`) is one-hot at `q / K`. -/
theorem dcv_comp_onehot (n K q : ℕ) (R : Str) (hq : q < n * K)
    (hR : ∀ c < n * K, R.getD c false = decide (c = q)) :
    ∀ u, (dcv_comp n K R).getD u false = decide (u = q / K) := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h] at hq
    · exact h
  intro u
  have key : (dcv_comp n K R).getD u false = true ↔ u = q / K := by
    rw [dcv_getD_comp]
    constructor
    · rintro ⟨hu, c, hc, h⟩
      have hlt : u * K + c < n * K := by
        have := Nat.mul_le_mul_right K (show u + 1 ≤ n by omega)
        nlinarith
      rw [hR _ hlt, decide_eq_true_iff] at h
      subst h
      exact ((dcv_divmod u c K hc).1).symm
    · rintro rfl
      refine ⟨(Nat.div_lt_iff_lt_mul hK).2 hq, q % K, Nat.mod_lt _ hK, ?_⟩
      rw [Nat.div_add_mod', hR _ hq]
      simp
  cases h : (dcv_comp n K R).getD u false
  · symm; simp only [decide_eq_false_iff_not]; intro h'; have := key.2 h'; simp_all
  · symm; simpa using key.1 h

theorem dcv_hit_iff : ∀ (X S : Str),
    dcv_hit X S = true ↔ ∃ u, X.getD u false = true ∧ S.getD u false = true
  | [], S => by simp [dcv_hit]
  | x :: X, S => by
    rw [dcv_hit, Bool.or_eq_true, dcv_hit_iff X S.tail]
    constructor
    · rintro (h | ⟨u, h1, h2⟩)
      · simp only [Bool.and_eq_true] at h
        exact ⟨0, by simpa using h.1, by cases S <;> simp_all⟩
      · exact ⟨u + 1, by simpa using h1, by rwa [hv_getD_tail] at h2⟩
    · rintro ⟨u, h1, h2⟩
      rcases u with _ | u
      · left; simp only [List.getD_cons_zero] at h1; cases S <;> simp_all
      · right; exact ⟨u, by simpa using h1, by rwa [hv_getD_tail]⟩

/-! ## Accumulated seen vectors and permutation chains -/

/-- `I` together with the first `i` blocks `B 0, …, B (i - 1)`. -/
def dcv_acc (B : ℕ → Str) (I : Str) : ℕ → Str
  | 0 => I
  | i + 1 => hv_orV (B i) (dcv_acc B I i)

theorem dcv_acc_bit (B : ℕ → Str) (I : Str) (L : ℕ) (hL : ∀ i, (B i).length = L)
    (hI : ∀ u, I.getD u false = false) : ∀ i u,
    (dcv_acc B I i).getD u false = true ↔ ∃ i' < i, (B i').getD u false = true
  | 0, u => by rw [dcv_acc, hI]; simp
  | i + 1, u => by
    rw [dcv_acc, hv_getD_orV, hL, Bool.and_eq_true, Bool.or_eq_true,
      dcv_acc_bit B I L hL hI i u, decide_eq_true_iff]
    constructor
    · rintro ⟨-, h | ⟨i', hi', h⟩⟩
      · exact ⟨i, by omega, h⟩
      · exact ⟨i', by omega, h⟩
    · rintro ⟨i', hi', h⟩
      have hu : u < L := hL i' ▸ dcv_getD_lt h
      refine ⟨hu, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | rfl
      · exact Or.inr ⟨i', h', h⟩
      · exact Or.inl h

theorem dcv_chain_sound (B : ℕ → Str) (I : Str) (L m : ℕ) (hL : ∀ i, (B i).length = L)
    (hI : ∀ u, I.getD u false = false)
    (h : ∀ i < m, hv_permOk (B i) (dcv_acc B I i) = true) :
    ∃ g : ℕ → ℕ, (∀ i < m, ∀ v, (B i).getD v false = decide (v = g i)) ∧ (∀ i < m, g i < L) ∧
      (∀ i < m, ∀ j < m, g i = g j → i = j) := by
  have hex : ∀ i, i < m → ∃ u, (∀ v, (B i).getD v false = decide (v = u)) ∧
      (dcv_acc B I i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (h i hi)
  choose! g hg1 hg2 using hex
  refine ⟨g, hg1, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · have := hg1 i hi (g i); rw [← hL i]; exact dcv_getD_lt (by rw [this]; simp)
  · by_contra hne
    wlog hlt : j < i generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
    have hb : (B j).getD (g i) false = true := by rw [hg1 j hj, hij]; simp
    have := (dcv_acc_bit B I L hL hI i (g i)).2 ⟨j, hlt, hb⟩
    rw [hg2 i hi] at this
    exact absurd this (by simp)

theorem dcv_chain_complete (B : ℕ → Str) (I : Str) (L m : ℕ) (hL : ∀ i, (B i).length = L)
    (hI : ∀ u, I.getD u false = false) (g : ℕ → ℕ)
    (hb : ∀ i < m, ∀ v, (B i).getD v false = decide (v = g i))
    (hinj : ∀ i < m, ∀ j < m, g i = g j → i = j) :
    ∀ i < m, hv_permOk (B i) (dcv_acc B I i) = true := by
  intro i hi
  rw [hv_permOk_iff]
  refine ⟨g i, hb i hi, ?_⟩
  rcases hc : (dcv_acc B I i).getD (g i) false
  · rfl
  · obtain ⟨i', hi', h'⟩ := (dcv_acc_bit B I L hL hI i (g i)).1 hc
    rw [hb i' (by omega), decide_eq_true_iff] at h'
    have := hinj i hi i' (by omega) h'
    omega

/-! ## The blocks of a certificate -/

/-- Slot block `m` (`A_1, D_1, A_2, D_2, …`). -/
def dcv_E (n K : ℕ) (y : Str) (m : ℕ) : Str := hv_tk (n * K) (y.drop (n + m * (n * K)))

/-- The compression of slot block `m`. -/
def dcv_C (n K : ℕ) (y : Str) (m : ℕ) : Str := dcv_comp n K (y.drop (n + m * (n * K)))

/-- Vertex block `i`: `B_0`, then the compressions of the `A_i`. -/
def dcv_V (n K : ℕ) (y : Str) : ℕ → Str
  | 0 => hv_tk n y
  | i + 1 => dcv_C n K y (2 * i)

theorem dcv_length_V (n K : ℕ) (y : Str) : ∀ i, (dcv_V n K y i).length = n
  | 0 => hv_length_tk _ _
  | i + 1 => dcv_length_comp _ _ _

theorem dcv_length_E (n K : ℕ) (y : Str) (m : ℕ) : (dcv_E n K y m).length = n * K :=
  hv_length_tk _ _

/-- The checks of step `i` (vertex `σ_{i+1}`). -/
def dcv_step (M : List (List SatSym)) (n K : ℕ) (y : Str) (i : ℕ) : Prop :=
  hv_permOk (dcv_E n K y (2 * i)) (dcv_acc (dcv_E n K y) [] (2 * i)) = true ∧
  hv_permOk (dcv_E n K y (2 * i + 1)) (dcv_acc (dcv_E n K y) [] (2 * i + 1)) = true ∧
  dcv_hit (dcv_C n K y (2 * i + 1))
    (dcv_acc (dcv_V n K y) (List.replicate n false) (i + 1)) = true ∧
  hv_permOk (dcv_V n K y (i + 1)) (dcv_acc (dcv_V n K y) (List.replicate n false) (i + 1)) = true ∧
  hv_edgeB M (dcv_V n K y (i + 1)) (dcv_C n K y (2 * i + 1)) = true

theorem dcv_mainF_iff (M : List (List SatSym)) (n K : ℕ) (y : Str) : ∀ (k j : ℕ),
    dcv_mainF M n K k (y.drop (n + 2 * j * (n * K)))
      (dcv_acc (dcv_V n K y) (List.replicate n false) (j + 1))
      (dcv_acc (dcv_E n K y) [] (2 * j)) = true ↔
      ∀ i, j ≤ i → i < j + k → dcv_step M n K y i
  | 0, j => by
    simp only [dcv_mainF, true_iff]
    intro i h1 h2; omega
  | k + 1, j => by
    have ih := dcv_mainF_iff M n K y k (j + 1)
    have e1 : (y.drop (n + 2 * j * (n * K))).drop (n * K) =
        y.drop (n + (2 * j + 1) * (n * K)) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : (y.drop (n + (2 * j + 1) * (n * K))).drop (n * K) =
        y.drop (n + 2 * (j + 1) * (n * K)) := by
      rw [List.drop_drop]; congr 1; ring
    have e3 : dcv_acc (dcv_E n K y) [] (2 * (j + 1)) =
        hv_orV (hv_tk (n * K) (y.drop (n + (2 * j + 1) * (n * K))))
          (hv_orV (hv_tk (n * K) (y.drop (n + 2 * j * (n * K))))
            (dcv_acc (dcv_E n K y) [] (2 * j))) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; rfl
    have key : dcv_mainF M n K (k + 1) (y.drop (n + 2 * j * (n * K)))
        (dcv_acc (dcv_V n K y) (List.replicate n false) (j + 1))
        (dcv_acc (dcv_E n K y) [] (2 * j)) =
        ((hv_permOk (dcv_E n K y (2 * j)) (dcv_acc (dcv_E n K y) [] (2 * j)) &&
          (hv_permOk (dcv_E n K y (2 * j + 1)) (dcv_acc (dcv_E n K y) [] (2 * j + 1)) &&
          (dcv_hit (dcv_C n K y (2 * j + 1))
            (dcv_acc (dcv_V n K y) (List.replicate n false) (j + 1)) &&
          (hv_permOk (dcv_V n K y (j + 1))
            (dcv_acc (dcv_V n K y) (List.replicate n false) (j + 1)) &&
          hv_edgeB M (dcv_V n K y (j + 1)) (dcv_C n K y (2 * j + 1)))))) &&
        dcv_mainF M n K k (y.drop (n + 2 * (j + 1) * (n * K)))
          (dcv_acc (dcv_V n K y) (List.replicate n false) (j + 1 + 1))
          (dcv_acc (dcv_E n K y) [] (2 * (j + 1)))) := by
      rw [dcv_mainF, dcv_ok, e1, e2, e3]; rfl
    rw [key, Bool.and_eq_true, ih]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h3⟩ i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact h1
      · exact h3 i (by omega) (by omega)
    · intro h
      exact ⟨h j le_rfl (by omega), fun i hi1 hi2 => h i (by omega) (by omega)⟩

theorem dcv_vres_iff (w : List SatSym) (y : Str) (kr : List SatSym) (M : List (List SatSym))
    (hcw : clauses w = kr :: M) :
    dcv_vres w y = true ↔ M.length = 0 ∨
      (hv_permOk (dcv_V M.length kr.length y 0)
          (dcv_acc (dcv_V M.length kr.length y) (List.replicate M.length false) 0) = true ∧
        ∀ i < M.length - 1, dcv_step M M.length kr.length y i) := by
  unfold dcv_vres
  rw [hcw]
  simp only
  rw [Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true]
  have h := dcv_mainF_iff M M.length kr.length y (M.length - 1) 0
  rw [show M.length + 2 * 0 * (M.length * kr.length) = M.length by simp] at h
  change dcv_mainF _ _ _ _ _ (hv_orV (hv_tk M.length y) (List.replicate M.length false)) [] =
    true ↔ _ at h
  rw [h]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, fun i hi => h2 i (by omega) (by omega)⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, fun i _ hi => h2 i (by omega)⟩

end Pnp.Karp.DegTree
