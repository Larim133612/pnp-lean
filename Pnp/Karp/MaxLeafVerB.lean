import Pnp.Karp.MaxLeafVer

/-!
# MAXIMUM LEAF SPANNING TREE ∈ NP: what the verifier checks

* the blocks of a certificate: `Lf = hv_tk n y`, `mlv_V` (vertex blocks: `B_0`, then the
  `A_i`), `mlv_D` (parent blocks `D_i`), `mlv_Z` (the forbidden parents of step `i`: none for
  `i = 0`, `Lf` afterwards);
* `mlv_res_iff`: the verifier accepts iff `K ≤ #Lf` and (`n = 0`, or `B_0` is one-hot and every
  step passes `mlv_step`, and for `n = 1` the block `Lf` is empty of `true` bits);
* `mlv_sound`, `mlv_complete`.
-/

namespace Pnp.Karp.MaxLeaf

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.DegTree

open scoped BigOperators

/-! ## The blocks of a certificate -/

/-- Vertex block `i`: `B_0`, then the `A_i`. -/
def mlv_V (n : ℕ) (y : Str) : ℕ → Str
  | 0 => hv_tk n (y.drop n)
  | i + 1 => hv_tk n (y.drop (2 * n + 2 * n * i))

/-- The parent block of step `i` (vertex `σ_{i+1}`). -/
def mlv_D (n : ℕ) (y : Str) (i : ℕ) : Str := hv_tk n (y.drop (3 * n + 2 * n * i))

/-- The forbidden parents of step `i`. -/
def mlv_Z (n : ℕ) (y : Str) (i : ℕ) : Str := if i = 0 then [] else hv_tk n y

theorem mlv_length_V (n : ℕ) (y : Str) : ∀ i, (mlv_V n y i).length = n
  | 0 => hv_length_tk _ _
  | _ + 1 => hv_length_tk _ _

/-- The checks of step `i` (vertex `σ_{i+1}`). -/
def mlv_step (M : List (List SatSym)) (n : ℕ) (y : Str) (i : ℕ) : Prop :=
  hv_permOk (mlv_D n y i) (mlv_Z n y i) = true ∧
  dcv_hit (mlv_D n y i) (dcv_acc (mlv_V n y) (List.replicate n false) (i + 1)) = true ∧
  hv_permOk (mlv_V n y (i + 1)) (dcv_acc (mlv_V n y) (List.replicate n false) (i + 1)) = true ∧
  hv_edgeB M (mlv_V n y (i + 1)) (mlv_D n y i) = true

theorem mlv_mainF_iff (M : List (List SatSym)) (n : ℕ) (y : Str) : ∀ (k j : ℕ),
    mlv_mainF M n (hv_tk n y) k (y.drop (2 * n + 2 * n * j))
      (dcv_acc (mlv_V n y) (List.replicate n false) (j + 1)) (mlv_Z n y j) = true ↔
      (∀ i, j ≤ i → i < j + k → mlv_step M n y i) ∧
        mlv_finB (mlv_Z n y (j + k)) (hv_tk n y) = true
  | 0, j => by
    simp only [mlv_mainF, Nat.add_zero]
    constructor
    · intro h; exact ⟨fun i h1 h2 => by omega, h⟩
    · intro h; exact h.2
  | k + 1, j => by
    have ih := mlv_mainF_iff M n y k (j + 1)
    have e1 : (y.drop (2 * n + 2 * n * j)).drop n = y.drop (3 * n + 2 * n * j) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : (y.drop (3 * n + 2 * n * j)).drop n = y.drop (2 * n + 2 * n * (j + 1)) := by
      rw [List.drop_drop]; congr 1; ring
    have e3 : mlv_Z n y (j + 1) = hv_tk n y := by simp [mlv_Z]
    have key : mlv_mainF M n (hv_tk n y) (k + 1) (y.drop (2 * n + 2 * n * j))
        (dcv_acc (mlv_V n y) (List.replicate n false) (j + 1)) (mlv_Z n y j) =
        ((hv_permOk (mlv_D n y j) (mlv_Z n y j) &&
          (dcv_hit (mlv_D n y j) (dcv_acc (mlv_V n y) (List.replicate n false) (j + 1)) &&
          (hv_permOk (mlv_V n y (j + 1)) (dcv_acc (mlv_V n y) (List.replicate n false) (j + 1)) &&
          hv_edgeB M (mlv_V n y (j + 1)) (mlv_D n y j)))) &&
        mlv_mainF M n (hv_tk n y) k (y.drop (2 * n + 2 * n * (j + 1)))
          (dcv_acc (mlv_V n y) (List.replicate n false) (j + 1 + 1)) (mlv_Z n y (j + 1))) := by
      rw [mlv_mainF, mlv_ok, e1, e2, e3]; rfl
    rw [key, Bool.and_eq_true, ih, show j + 1 + k = j + (k + 1) by omega]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h3, hf⟩
      refine ⟨fun i hi1 hi2 => ?_, hf⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact h1
      · exact h3 i (by omega) (by omega)
    · rintro ⟨h, hf⟩
      exact ⟨h j le_rfl (by omega), fun i hi1 hi2 => h i (by omega) (by omega), hf⟩

theorem mlv_res_iff (M : List (List SatSym)) (K : ℕ) (y : Str) :
    mlv_res M K y = true ↔ K ≤ (hv_tk M.length y).count true ∧ (M.length = 0 ∨
      (hv_permOk (mlv_V M.length y 0)
          (dcv_acc (mlv_V M.length y) (List.replicate M.length false) 0) = true ∧
        (∀ i < M.length - 1, mlv_step M M.length y i) ∧
        mlv_finB (mlv_Z M.length y (M.length - 1)) (hv_tk M.length y) = true)) := by
  set n := M.length
  have e : y.drop (2 * n + 2 * n * 0) = (y.drop n).drop n := by
    rw [List.drop_drop]; congr 1; ring
  have z0 : mlv_Z n y 0 = [] := by simp [mlv_Z]
  have h' : mlv_mainF M n (hv_tk n y) (n - 1) ((y.drop n).drop n)
      (hv_orV (hv_tk n (y.drop n)) (List.replicate n false)) [] = true ↔
      (∀ i, 0 ≤ i → i < 0 + (n - 1) → mlv_step M n y i) ∧
        mlv_finB (mlv_Z n y (0 + (n - 1))) (hv_tk n y) = true := by
    have := mlv_mainF_iff M n y (n - 1) 0
    rw [e, z0] at this
    exact this
  unfold mlv_res
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff]
  rw [h', Nat.zero_add]
  constructor
  · rintro ⟨hK, h | ⟨h0, hs, hf⟩⟩
    · exact ⟨hK, Or.inl h⟩
    · exact ⟨hK, Or.inr ⟨h0, fun i hi => hs i (Nat.zero_le _) (by omega), hf⟩⟩
  · rintro ⟨hK, h | ⟨h0, hs, hf⟩⟩
    · exact ⟨hK, Or.inl h⟩
    · exact ⟨hK, Or.inr ⟨h0, fun i _ hi => hs i (by omega), hf⟩⟩

/-! ## Counting bits -/

theorem mlv_count_eq : ∀ X : Str,
    X.count true = (List.range X.length).countP (fun v => X.getD v false)
  | [] => rfl
  | b :: X => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.count_cons, mlv_count_eq X]
    cases b <;> simp [Function.comp_def]

/-! ## Soundness -/

theorem mlv_sound (M : List (List SatSym)) (n K : ℕ) (hn1 : 1 ≤ n) (y : Str)
    (hK : K ≤ (hv_tk n y).count true)
    (h0 : hv_permOk (mlv_V n y 0) (dcv_acc (mlv_V n y) (List.replicate n false) 0) = true)
    (hs : ∀ i < n - 1, mlv_step M n y i)
    (hf : mlv_finB (mlv_Z n y (n - 1)) (hv_tk n y) = true) :
    ∃ σ : List ℕ, ∃ p : ℕ → ℕ, σ.Perm (List.range n) ∧
      (∀ i, 1 ≤ i → i < σ.length →
        p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0))) ∧
      K ≤ leafCnt n σ p := by
  classical
  set k := n - 1 with hk
  have hI : ∀ u, (List.replicate n false).getD u false = false := dcv_getD_rep n
  -- the vertex chain
  have hVc : ∀ i < n, hv_permOk (mlv_V n y i)
      (dcv_acc (mlv_V n y) (List.replicate n false) i) = true := by
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact (hs i (by omega)).2.2.1
  obtain ⟨g, hg1, hg2, hg3⟩ := dcv_chain_sound _ _ n n (mlv_length_V n y) hI hVc
  -- the parents
  have hDex : ∀ i < k, ∃ u, (∀ v, (mlv_D n y i).getD v false = decide (v = u)) ∧
      (mlv_Z n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (hs i hi).1
  choose! par hpar1 hpar2 using hDex
  have hbitV : ∀ i < n, ∀ u, (mlv_V n y i).getD u false = true ↔ u = g i := by
    intro i hi u; rw [hg1 i hi]; simp
  have hbitD : ∀ i < k, ∀ u, (mlv_D n y i).getD u false = true ↔ u = par i := by
    intro i hi u; rw [hpar1 i hi]; simp
  have hparmem : ∀ j < k, ∃ i' < j + 1, g i' = par j := by
    intro j hj
    obtain ⟨u, hu1, hu2⟩ := (dcv_hit_iff _ _).1 (hs j hj).2.1
    rw [hbitD j hj] at hu1
    obtain ⟨i', hi', hb⟩ := (dcv_acc_bit _ _ n (mlv_length_V n y) hI (j + 1) u).1 hu2
    rw [hbitV i' (by omega)] at hb
    exact ⟨i', hi', by rw [← hb, hu1]⟩
  -- the ordering
  set σ : List ℕ := (List.range n).map g with hσdef
  have hσl : σ.length = n := by simp [σ]
  have hσg : ∀ i < n, σ.getD i 0 = g i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa [σ] using hi)]
    simp [σ]
  have hnd : σ.Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hg3 a (List.mem_range.1 ha) b
      (List.mem_range.1 hb) h) List.nodup_range
  have hsub : σ ⊆ List.range n := by
    intro x hx
    simp only [σ, List.mem_map, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simpa using hg2 a ha
  have hperm : σ.Perm (List.range n) :=
    (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [σ])
  let p : ℕ → ℕ := fun v => if h : ∃ i, i < k ∧ g (i + 1) = v then par (Classical.choose h) else 0
  have hp : ∀ i < k, p (g (i + 1)) = par i := by
    intro i hi
    have hex : ∃ i', i' < k ∧ g (i' + 1) = g (i + 1) := ⟨i, hi, rfl⟩
    have hc := Classical.choose_spec hex
    have : Classical.choose hex = i := by
      have := hg3 _ (by omega) _ (by omega) hc.2; omega
    simp only [p, dif_pos hex, this]
  refine ⟨σ, p, hperm, ?_, ?_⟩
  · intro i hi1 hi2
    rw [hσl] at hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < k := by omega
    rw [hσg _ hi2, hp j hj]
    obtain ⟨_, _, _, hedge⟩ := hs j hj
    constructor
    · obtain ⟨i', hi', hb⟩ := hparmem j hj
      rw [List.mem_take_iff_getElem]
      refine ⟨i', by simp [σ]; omega, ?_⟩
      simp only [σ, List.getElem_map, List.getElem_range]
      exact hb
    · obtain ⟨u, v, hpos, h⟩ := (hv_edgeB_iff _ _ _).1 hedge
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hbitV _ hi2] at h1; rw [hbitD j hj] at h2
        subst h1 h2
        exact Or.inl hpos
      · rw [hbitD j hj] at h1; rw [hbitV _ hi2] at h2
        subst h1 h2
        exact Or.inr hpos
  · have hLl : (hv_tk n y).length = n := hv_length_tk _ _
    rw [mlv_count_eq, hLl] at hK
    unfold leafCnt
    refine le_trans hK (List.countP_mono_left ?_)
    intro v hv hLv
    simp only [decide_eq_true_eq]
    rw [dcv_treeDeg_eq σ p n hσl hn1 v, hσg 0 (by omega)]
    have e1 : (∑ i ∈ Finset.range (n - 1), if p (σ.getD (i + 1) 0) = v then 1 else 0) =
        ∑ i ∈ Finset.range k, if par i = v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hσg (i + 1) (by omega), hp i hi]
    rw [e1]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · exfalso
      rw [hk0] at hf
      simp only [mlv_Z, if_true, mlv_finB, Bool.not_eq_true'] at hf
      rw [Bool.eq_false_iff] at hf
      exact hf ((dcv_anyT_iff _).2 ⟨v, hLv⟩)
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hk', Finset.sum_range_succ']
      have hz : (∑ i ∈ Finset.range k', if par (i + 1) = v then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_neg]
        intro hpv
        have h2 := hpar2 (i + 1) (by omega)
        simp only [mlv_Z, Nat.add_one_ne_zero, if_false] at h2
        rw [hpv, hLv] at h2
        exact absurd h2 (by simp)
      rw [hz]
      obtain ⟨i', hi', hb⟩ := hparmem 0 (by omega)
      obtain rfl : i' = 0 := by omega
      rw [← hb]
      split_ifs <;> omega

end Pnp.Karp.MaxLeaf
