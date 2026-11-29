import Pnp.Karp.BiConnVerE

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: what the vertex loop means

* `bcv_coreF_append`: one run of the core only reads its `bcv_cl` certificate bits;
* `bcv_zF_iff`: the loop accepts iff every run of the core accepts;
* `bcv_dt_sound`: an accepted run gives paths inside the vertex range;
* `bcv_entR_del`: the entries of `bcv_del z B` are those of `B` at the shifted indices
  `bcv_sh z` (skipping `z`).
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree
  Pnp.Karp.DegConn

/-! ## Prefixes of the certificate -/

theorem bcv_tk_append : ∀ (a : ℕ) (R X : Str), a ≤ R.length → hv_tk a (R ++ X) = hv_tk a R
  | 0, _, _, _ => rfl
  | a + 1, [], X, h => by simp at h
  | a + 1, r :: R, X, h => by
    simp only [hv_tk, List.cons_append, List.headD_cons, List.tail_cons]
    rw [bcv_tk_append a R X (by simp at h; omega)]

theorem bcv_comp_append : ∀ (m K : ℕ) (R X : Str), m * K ≤ R.length →
    dcv_comp m K (R ++ X) = dcv_comp m K R
  | 0, _, _, _, _ => rfl
  | m + 1, K, R, X, h => by
    have hK : K ≤ R.length := le_trans (by nlinarith) h
    simp only [dcv_comp]
    rw [bcv_tk_append K R X hK, List.drop_append_of_le_length hK,
      bcv_comp_append m K (R.drop K) X (by rw [List.length_drop]; rw [Nat.succ_mul] at h; omega)]

theorem bcv_ok_append (M : List (List SatSym)) (n K : ℕ) (R X S SS : Str)
    (h : 2 * (n * K) ≤ R.length) : dcv_ok M n K (R ++ X) S SS = dcv_ok M n K R S SS := by
  have h1 : n * K ≤ R.length := by omega
  have h2 : n * K ≤ (R.drop (n * K)).length := by rw [List.length_drop]; omega
  unfold dcv_ok
  rw [List.drop_append_of_le_length h1, bcv_tk_append _ _ _ h1, bcv_tk_append _ _ _ h2,
    bcv_comp_append _ _ _ _ h1, bcv_comp_append _ _ _ _ h2]

theorem bcv_mainF_append (M : List (List SatSym)) (n K : ℕ) : ∀ (k : ℕ) (R X S SS : Str),
    k * (2 * (n * K)) ≤ R.length →
    dcv_mainF M n K k (R ++ X) S SS = dcv_mainF M n K k R S SS
  | 0, _, _, _, _, _ => rfl
  | k + 1, R, X, S, SS, h => by
    have h0 : 2 * (n * K) ≤ R.length := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h
    have h1 : n * K ≤ R.length := by omega
    have h2 : n * K ≤ (R.drop (n * K)).length := by rw [List.length_drop]; omega
    simp only [dcv_mainF]
    rw [bcv_ok_append M n K R X S SS h0, List.drop_append_of_le_length h1,
      List.drop_append_of_le_length h2, bcv_tk_append _ _ _ h1, bcv_tk_append _ _ _ h2,
      bcv_comp_append _ _ _ _ h1,
      bcv_mainF_append M n K k _ X _ _ (by
        rw [List.length_drop, List.length_drop]; rw [Nat.succ_mul] at h; omega)]

theorem bcv_coreF_append (M : List (List SatSym)) (K : ℕ) (y X : Str)
    (h : bcv_cl M.length K ≤ y.length) : bcv_coreF M K (y ++ X) = bcv_coreF M K y := by
  unfold bcv_coreF bcv_cl at *
  have h1 : M.length ≤ y.length := by omega
  rw [bcv_tk_append _ _ _ h1, List.drop_append_of_le_length h1,
    bcv_mainF_append _ _ _ _ _ _ _ _ (by rw [List.length_drop]; omega)]

/-! ## The loop -/

theorem bcv_zF_iff (B : List (List SatSym)) (n : ℕ) : ∀ (k z : ℕ) (R : Str),
    bcv_zF B n z k R = true ↔ ∀ i < k,
      bcv_coreF (bcv_del (z + i) B) (n - 1) (R.drop (i * bcv_cl (n - 1) (n - 1))) = true
  | 0, z, R => by simp [bcv_zF]
  | k + 1, z, R => by
    rw [bcv_zF, Bool.and_eq_true, bcv_zF_iff B n k (z + 1)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have := h i (by omega)
        rw [List.drop_drop] at this
        rw [show z + (i + 1) = z + 1 + i by omega, show (i + 1) * bcv_cl (n - 1) (n - 1) =
          bcv_cl (n - 1) (n - 1) + i * bcv_cl (n - 1) (n - 1) by ring]
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      rw [List.drop_drop]
      rw [show z + (i + 1) = z + 1 + i by omega, show (i + 1) * bcv_cl (n - 1) (n - 1) =
          bcv_cl (n - 1) (n - 1) + i * bcv_cl (n - 1) (n - 1) by ring] at this
      exact this

theorem bcv_coreF_dt (M : List (List SatSym)) (y : Str) (hn : M.length ≠ 0) :
    bcv_coreF M M.length y = dcv_dt M M.length y := by
  simp [bcv_coreF, dcv_dt, hn]

/-! ## Soundness of one run, inside the vertex range -/

theorem bcv_dt_sound (B : List (List SatSym)) (n : ℕ) (y : Str) (h : dcv_dt B n y = true) :
    ∀ u < n, ∀ v < n, Relation.ReflTransGen (fun a b => a < n ∧ b < n ∧ adjR B a b) u v := by
  set r : ℕ → ℕ → Prop := fun a b => a < n ∧ b < n ∧ adjR B a b
  rcases (dcv_dt_iff B n y).1 h with hn | ⟨h0, hs⟩
  · intro u hu; omega
  intro u hu v hv
  obtain ⟨σ, p, hσ, hpar, -⟩ := dcv_sound B n n (by omega) y h0 hs
  have hl : σ.length = n := by simpa using hσ.length_eq
  have hlt : ∀ i < σ.length, σ.getD i 0 < n := by
    intro i hi
    have : σ.getD i 0 ∈ σ := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    exact List.mem_range.1 (hσ.subset this)
  have reach : ∀ i < σ.length, Relation.ReflTransGen r (σ.getD 0 0) (σ.getD i 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact Relation.ReflTransGen.refl
      obtain ⟨hm, hadj⟩ := hpar i hi0 hi
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
      rw [List.length_take] at hj
      have hj' : j < i := by omega
      have e : σ.getD j 0 = p (σ.getD i 0) := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hjeq, List.getElem_take]
      exact (ih j hj' (by omega)).tail (by
        rw [e]
        refine ⟨by rw [← e]; exact hlt j (by omega), hlt i hi, dcv_adjR_symm _ _ _ hadj⟩)
  have hmem : ∀ x < n, ∃ i < σ.length, σ.getD i 0 = x := by
    intro x hx
    have : x ∈ σ := hσ.symm.subset (List.mem_range.2 hx)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 this
    exact ⟨i, hi, by rw [List.getD_eq_getElem]⟩
  obtain ⟨i, hi, rfl⟩ := hmem u hu
  obtain ⟨j, hj, rfl⟩ := hmem v hv
  have hsym : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      exact (Relation.ReflTransGen.single ⟨hab.2.1, hab.1, dcv_adjR_symm _ _ _ hab.2.2⟩).trans ih
  exact (hsym _ _ (reach i hi)).trans (reach j hj)

/-! ## The entries of the matrix without `z` -/

/-- The index of `B` of the index `a` of `bcv_del z B`. -/
def bcv_sh (z a : ℕ) : ℕ := if a < z then a else a + 1

theorem bcv_getD_eraseIdx {α : Type} (l : List α) (z a : ℕ) (d : α) :
    (l.eraseIdx z).getD a d = l.getD (bcv_sh z a) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx, List.getD_eq_getElem?_getD, bcv_sh]
  split_ifs <;> rfl

theorem bcv_entR_del (z : ℕ) (B : List (List SatSym)) (a b : ℕ) :
    entR (bcv_del z B) a b = entR B (bcv_sh z a) (bcv_sh z b) := by
  unfold entR bcv_del
  have e : ((B.eraseIdx z).map (·.eraseIdx z)).getD a [] = ((B.eraseIdx z).getD a []).eraseIdx z := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (B.eraseIdx z)[a]? <;> rfl
  rw [e, bcv_getD_eraseIdx, bcv_getD_eraseIdx]

end Pnp.Karp.BiConn
