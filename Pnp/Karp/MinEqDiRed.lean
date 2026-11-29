import Pnp.Karp.MinEqDi
import Pnp.Karp.LongestRed

/-!
# MINIMUM EQUIVALENT DIGRAPH: correctness of the reduction from DIRECTED HAMILTONIAN PATH

`dhp_iff_med`: `w ∈ DHPathLang ↔ MEDI w ∈ MEDLang`.  The encoding is reduced to the abstract
statement `mdr_abs` on the digraph `mdr_A n adj` (a new vertex `n` joined both ways to all).
-/

namespace Pnp.Karp.MinEqDi

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham Pnp.Karp.Longest

theorem mdr_ent_ne_sep (w : List SatSym) (u v : ℕ) : Pnp.Karp.Ham.ent w u v ≠ sep := by
  unfold Pnp.Karp.Ham.ent
  intro h
  rw [List.getD_eq_getElem?_getD] at h
  cases hv : ((clauses w).getD u [])[v]? with
  | none => rw [hv] at h; simp at h
  | some s =>
    rw [hv] at h; simp only [Option.getD_some] at h; subst h
    have hm : sep ∈ (clauses w).getD u [] := List.mem_of_getElem? hv
    rw [List.getD_eq_getElem?_getD] at hm
    cases hu : (clauses w)[u]? with
    | none => rw [hu] at hm; simp at hm
    | some c =>
      rw [hu] at hm
      exact sep_not_mem_clauses w c (List.mem_of_getElem? hu) hm

theorem mdr_clauses (w : List SatSym) :
    clauses (MEDI w) = List.replicate ((clauses w).length + 1) zero ::
      ((List.range (clauses w).length).map (medRow w) ++
        [List.replicate ((clauses w).length + 1) pos]) := by
  refine clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, 
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨u, -, rfl⟩ | rfl
  · simp [List.mem_replicate]
  · simp only [medRow, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
      reduceCtorEq, or_false, not_exists, not_and]
    intro v _ h
    exact mdr_ent_ne_sep w u v h
  · simp [List.mem_replicate]

/-- The arcs of the new digraph on `n + 1` vertices. -/
def mdr_A (n : ℕ) (adj : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  u < n + 1 ∧ v < n + 1 ∧ (u = n ∨ v = n ∨ adj u v)

theorem mdr_len (w : List SatSym) :
    ((List.range (clauses w).length).map (medRow w) ++
        [List.replicate ((clauses w).length + 1) pos]).length = (clauses w).length + 1 := by
  simp

theorem mdr_row (w : List SatSym) {u : ℕ} (hu : u < (clauses w).length) :
    ((List.range (clauses w).length).map (medRow w) ++
        [List.replicate ((clauses w).length + 1) pos]).getD u [] = medRow w u := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hu)]
  simp

theorem mdr_row_n (w : List SatSym) :
    ((List.range (clauses w).length).map (medRow w) ++
        [List.replicate ((clauses w).length + 1) pos]).getD (clauses w).length [] =
      List.replicate ((clauses w).length + 1) pos := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

theorem mdr_medRow (w : List SatSym) (u : ℕ) {v : ℕ} (hv : v < (clauses w).length) :
    (medRow w u).getD v zero = Pnp.Karp.Ham.ent w u v := by
  unfold medRow
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hv)]
  simp

theorem mdr_medRow_n (w : List SatSym) (u : ℕ) :
    (medRow w u).getD (clauses w).length zero = pos := by
  unfold medRow
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

theorem mdr_arcV (w : List SatSym) :
    arcV ((List.range (clauses w).length).map (medRow w) ++
        [List.replicate ((clauses w).length + 1) pos]) = mdr_A (clauses w).length (adjD w) := by
  funext u v
  apply propext
  unfold arcV mdr_A
  rw [mdr_len]
  constructor
  · rintro ⟨hu, hv, he⟩
    refine ⟨hu, hv, ?_⟩
    by_cases hun : u = (clauses w).length
    · exact Or.inl hun
    by_cases hvn : v = (clauses w).length
    · exact Or.inr (Or.inl hvn)
    refine Or.inr (Or.inr ?_)
    have hu' : u < (clauses w).length := by omega
    have hv' : v < (clauses w).length := by omega
    unfold entR at he
    rwa [mdr_row w hu', mdr_medRow w u hv'] at he
  · rintro ⟨hu, hv, h⟩
    refine ⟨hu, hv, ?_⟩
    unfold entR
    by_cases hun : u = (clauses w).length
    · subst hun; rw [mdr_row_n, List.getD_eq_getElem _ _ (by simpa using hv)]; simp
    have hu' : u < (clauses w).length := by omega
    rw [mdr_row w hu']
    by_cases hvn : v = (clauses w).length
    · subst hvn; exact mdr_medRow_n w u
    have hv' : v < (clauses w).length := by omega
    rw [mdr_medRow w u hv']
    rcases h with h | h | h
    · exact absurd h hun
    · exact absurd h hvn
    · exact h

theorem mdr_getD_lt {n : ℕ} {σ : List ℕ} (hlt : ∀ x ∈ σ, x < n) (i : ℕ) :
    σ.getD i n < n + 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : σ[i]? with
  | none => simp
  | some x => have := hlt x (List.mem_of_getElem? h); simp; omega

theorem mdr_fwd {n : ℕ} {adj : ℕ → ℕ → Prop} {σ : List ℕ} (h : IsHamPath n adj σ) :
    ∃ B : Finset (ℕ × ℕ), (∀ p ∈ B, mdr_A n adj p.1 p.2) ∧ B.card ≤ n + 1 ∧
      ∀ u < n + 1, ∀ v < n + 1, Relation.ReflTransGen (fun a b => (a, b) ∈ B) u v := by
  obtain ⟨hp, hadj⟩ := h
  obtain ⟨hnd, hlt, hlen⟩ := lr_of_perm hp
  have hclt : ∀ i, (n :: σ).getD i n < n + 1 := by
    intro i; cases i with
    | zero => simp
    | succ j => rw [List.getD_cons_succ]; exact mdr_getD_lt hlt j
  have hlast : (n :: σ).getD (n + 1) n = n := by
    rw [List.getD_cons_succ, List.getD_eq_default _ _ (by omega)]
  let L := (List.range (n + 1)).map (fun i => ((n :: σ).getD i n, (n :: σ).getD (i + 1) n))
  have hstep : ∀ i < n + 1, ((n :: σ).getD i n, (n :: σ).getD (i + 1) n) ∈ L.toFinset := by
    intro i hi
    rw [List.mem_toFinset]
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · intro p hpB
    rw [List.mem_toFinset] at hpB
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpB
    rw [List.mem_range] at hi
    refine ⟨hclt i, hclt (i + 1), ?_⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ j =>
      by_cases hj : j + 1 = n
      · right; left
        rw [hj]; exact hlast
      · right; right
        rw [List.getD_cons_succ, List.getD_cons_succ,
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have := hadj j (by omega)
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
  · calc L.toFinset.card ≤ L.length := List.toFinset_card_le _
      _ = n + 1 := by simp [L]
  · have hk : ∀ k i, i + k ≤ n + 1 → Relation.ReflTransGen (fun a b => (a, b) ∈ L.toFinset)
        ((n :: σ).getD i n) ((n :: σ).getD (i + k) n) := by
      intro k
      induction k with
      | zero => intro i _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro i hik
        exact (ih i (by omega)).tail (hstep (i + k) (by omega))
    have hidx : ∀ u < n + 1, ∃ i ≤ n, (n :: σ).getD i n = u := by
      intro u hu
      have hmem : u ∈ n :: σ := by
        by_cases hun : u = n
        · subst hun; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hp.mem_iff.2 (List.mem_range.2 (by omega)))
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨i, by simp at hi; omega, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, he]
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := hidx u hu
    obtain ⟨j, hj, rfl⟩ := hidx v hv
    have h1 := hk (n + 1 - i) i (by omega)
    rw [show i + (n + 1 - i) = n + 1 by omega, hlast] at h1
    have h2 := hk j 0 (by omega)
    rw [Nat.zero_add, show (n :: σ).getD 0 n = n from rfl] at h2
    exact h1.trans h2

theorem mdr_exit {r : ℕ → ℕ → Prop} {a b : ℕ} (h : Relation.ReflTransGen r a b) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ r a c := by
  revert hab
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro hab; exact absurd rfl hab
  | head hac hcb ih =>
    rename_i a' c'
    intro hab
    by_cases hc : c' = a'
    · subst hc; exact ih hab
    · exact ⟨c', hc, hac⟩

theorem mdr_bwd {n : ℕ} {adj : ℕ → ℕ → Prop} (B : Finset (ℕ × ℕ))
    (hA : ∀ p ∈ B, mdr_A n adj p.1 p.2) (hc : B.card ≤ n + 1)
    (hr : ∀ u < n + 1, ∀ v < n + 1, Relation.ReflTransGen (fun a b => (a, b) ∈ B) u v) :
    ∃ σ, IsHamPath n adj σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], by simp [IsHamPath]⟩
  have hout : ∀ u, ∃ v, u < n + 1 → v ≠ u ∧ (u, v) ∈ B := by
    intro u
    by_cases hu : u < n + 1
    · obtain ⟨v, hv, h⟩ := mdr_exit (hr u hu (if u = 0 then 1 else 0) (by split_ifs <;> omega))
        (by split_ifs <;> omega)
      exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose f hf using hout
  have hfN : ∀ u < n + 1, f u < n + 1 := fun u hu => (hA _ (hf u hu).2).2.1
  let S := (Finset.range (n + 1)).image (fun u => (u, f u))
  have hSB : S ⊆ B := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    exact (hf u (Finset.mem_range.1 hu)).2
  have hScard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]; simp
  have hSeq : S = B := Finset.eq_of_subset_of_card_le hSB (by omega)
  have hBf : ∀ a b, (a, b) ∈ B → b = f a := by
    intro a b h
    rw [← hSeq] at h
    obtain ⟨u, -, he⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  have horb : ∀ v, Relation.ReflTransGen (fun a b => (a, b) ∈ B) n v → ∃ k, v = f^[k] n := by
    intro v h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, rfl⟩ := ih
      exact ⟨k + 1, by rw [hBf _ _ hbc, Function.iterate_succ_apply']⟩
  have hitN : ∀ k, f^[k] n < n + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact hfN _ ih
  have key : ∀ a b, a < b → b ≤ n → f^[a] n = f^[b] n → False := by
    intro a b hab hb he
    have hper : ∀ k, ∃ m < b, f^[k] n = f^[m] n := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < b
        · exact ⟨k, hk, rfl⟩
        · obtain ⟨m, hm, hm'⟩ := ih (k - b + a) (by omega)
          refine ⟨m, hm, ?_⟩
          rw [← hm']
          have e1 : k = (k - b) + b := by omega
          rw [e1, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply]
          congr 1
          omega
    have hsub : Finset.range (n + 1) ⊆ (Finset.range b).image (fun m => f^[m] n) := by
      intro v hv
      rw [Finset.mem_range] at hv
      obtain ⟨k, rfl⟩ := horb v (hr n (by omega) v hv)
      obtain ⟨m, hm, hm'⟩ := hper k
      exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, hm'.symm⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.range b) (f := fun m => f^[m] n)
    simp only [Finset.card_range] at h1 h2
    omega
  have hinj : ∀ i ≤ n, ∀ j ≤ n, f^[i] n = f^[j] n → i = j := by
    intro i hi j hj he
    by_contra hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hj he
    · exact key j i h hi he.symm
  refine ⟨(List.range n).map (fun i => f^[i + 1] n), ?_, ?_⟩
  · apply lr_perm
    · apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy he
      rw [List.mem_range] at hx hy
      have := hinj (x + 1) (by omega) (y + 1) (by omega) he
      omega
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hi
      have h1 := hitN (i + 1)
      have h2 : f^[i + 1] n ≠ n := fun he => by
        have := hinj (i + 1) (by omega) 0 (by omega) (by simpa using he)
        omega
      omega
    · simp
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    have hB := (hf _ (hitN (i + 1))).2
    rw [← Function.iterate_succ_apply' f] at hB
    obtain ⟨-, -, h⟩ := hA _ hB
    rcases h with h | h | h
    · have := hinj (i + 1) (by omega) 0 (by omega) (by simpa using h); omega
    · have := hinj (i + 1 + 1) (by omega) 0 (by omega) (by simpa using h); omega
    · exact h

theorem mdr_abs (n : ℕ) (adj : ℕ → ℕ → Prop) :
    (∃ σ, IsHamPath n adj σ) ↔ ∃ B : Finset (ℕ × ℕ), (∀ p ∈ B, mdr_A n adj p.1 p.2) ∧
      B.card ≤ n + 1 ∧ ∀ u < n + 1, ∀ v < n + 1,
        (Relation.ReflTransGen (fun a b => (a, b) ∈ B) u v ↔
          Relation.ReflTransGen (mdr_A n adj) u v) := by
  have hall : ∀ u < n + 1, ∀ v < n + 1, Relation.ReflTransGen (mdr_A n adj) u v :=
    fun u hu v hv => (Relation.ReflTransGen.single ⟨hu, by omega, Or.inr (Or.inl rfl)⟩).trans
      (Relation.ReflTransGen.single ⟨by omega, hv, Or.inl rfl⟩)
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨B, h1, h2, h3⟩ := mdr_fwd hσ
    exact ⟨B, h1, h2, fun u hu v hv => iff_of_true (h3 u hu v hv) (hall u hu v hv)⟩
  · rintro ⟨B, h1, h2, h3⟩
    exact mdr_bwd B h1 h2 fun u hu v hv => (h3 u hu v hv).2 (hall u hu v hv)

/-- **Correctness of the reduction** DIRECTED HAMILTONIAN PATH → MINIMUM EQUIVALENT DIGRAPH. -/
theorem dhp_iff_med (w : List SatSym) : DHPathLang w ↔ MEDLang (MEDI w) := by
  unfold DHPathLang MEDLang
  rw [mdr_clauses]
  dsimp only
  rw [mdr_len, mdr_arcV, List.length_replicate]
  exact mdr_abs _ _

end Pnp.Karp.MinEqDi
