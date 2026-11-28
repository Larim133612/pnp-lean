import Pnp.Karp.DegTree
import Pnp.Karp.CliqueRed

/-!
# DEGREE-CONSTRAINED SPANNING TREE: correctness of the reduction from HAMILTONIAN PATH

`uhpath_iff_dc`: `x ∈ UHPathLang ↔ dcT x ∈ DCLang`.

*Forward:* a Hamiltonian path `σ` is a rooted spanning tree with `p σᵢ = σᵢ₋₁`; every vertex
has at most one child, so degree `≤ 2`.

*Backward:* by induction on `k`, the prefix `σ.take k` can be arranged as a path `P` whose
interior vertices already have degree `2` (counting the parent edge and the children among
`σ₁, …, σₖ₋₁`, `dr_D`).  The parent of `σₖ` then has a free slot, so it is an endpoint of `P`,
and `σₖ` is appended or prepended.
-/

namespace Pnp.Karp.DegTree

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

/-- The degree of `v` counting its parent edge and its children among `σ₁, …, σₖ₋₁`. -/
def dr_D (σ : List ℕ) (p : ℕ → ℕ) (k v : ℕ) : ℕ :=
  (if σ.head? = some v then 0 else 1) +
    (List.range k).countP (fun i => 1 ≤ i ∧ p (σ.getD i 0) = v)

theorem dr_D_succ (σ : List ℕ) (p : ℕ → ℕ) (k v : ℕ) :
    dr_D σ p (k + 1) v = dr_D σ p k v + (if 1 ≤ k ∧ p (σ.getD k 0) = v then 1 else 0) := by
  simp only [dr_D, List.range_succ, List.countP_append, List.countP_singleton]
  split_ifs <;> (simp_all; try omega)

theorem dr_D_mono (σ : List ℕ) (p : ℕ → ℕ) (v : ℕ) {k l : ℕ} (h : k ≤ l) :
    dr_D σ p k v ≤ dr_D σ p l v := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => rw [dr_D_succ]; omega

theorem dr_D_pos (σ : List ℕ) (p : ℕ → ℕ) (hp : ∀ i, 1 ≤ i → i < σ.length →
    p (σ.getD i 0) ∈ σ.take i) {k : ℕ} (hk : 2 ≤ k) (hkl : k ≤ σ.length) (v : ℕ) :
    1 ≤ dr_D σ p k v := by
  unfold dr_D
  by_cases hv : σ.head? = some v
  · rw [if_pos hv]
    have h1 := hp 1 le_rfl (by omega)
    obtain ⟨a, t, rfl⟩ : ∃ a t, σ = a :: t := by
      cases σ with
      | nil => simp at hkl; omega
      | cons a t => exact ⟨a, t, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hv
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at h1
    have : 0 < (List.range k).countP (fun i => 1 ≤ i ∧ p ((a :: t).getD i 0) = v) :=
      List.countP_pos_iff.2 ⟨1, List.mem_range.2 (by omega), by subst hv; simpa using h1⟩
    omega
  · rw [if_neg hv]; omega

theorem dr_countP_le_one {P : ℕ → Prop} [DecidablePred P] :
    ∀ l : List ℕ, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) → l.countP P ≤ 1
  | [], _, _ => by simp
  | a :: l, hn, h => by
    rw [List.countP_cons]
    have hl := dr_countP_le_one l (List.nodup_cons.1 hn).2
      (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    by_cases ha : P a
    · have : l.countP P = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hPb
        have := h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) ha (by simpa using hPb)
        exact (List.nodup_cons.1 hn).1 (this ▸ hb)
      simp [ha, this]
    · simp [ha, hl]

theorem dr_getD_eq {σ : List ℕ} (hn : σ.Nodup) {i j : ℕ} (hi : i < σ.length)
    (hj : j < σ.length) (h : σ.getD i 0 = σ.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hn).1 h

theorem dr_fwd (x : List SatSym) {σ : List ℕ} (hσ : IsHamPath (clauses x).length (adjU x) σ) :
    DCLang (dcT x) := by
  have hcl : clauses (dcT x) = [zero, zero] :: clauses x :=
    Pnp.Karp.Clique.clauses_flatMap _ (by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · exact Pnp.Karp.Clique.sep_not_mem_clauses x c hc)
  unfold DCLang; rw [hcl]
  have hnd : σ.Nodup := hσ.1.nodup_iff.2 List.nodup_range
  refine ⟨σ, fun v => σ.getD (σ.idxOf v - 1) 0, hσ.1, ?_, ?_⟩
  · intro i hi hil
    have hidx : σ.idxOf (σ.getD i 0) = i := by
      rw [List.getD_eq_getElem _ _ hil]; exact List.get_idxOf hnd ⟨i, hil⟩
    simp only [hidx]
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_iff_getElem.2 ⟨i - 1, by simp; omega, by simp⟩
    · have := hσ.2 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact Or.symm this
  · intro v _
    unfold treeDeg
    have : (List.range σ.length).countP
        (fun i => 1 ≤ i ∧ σ.getD (σ.idxOf (σ.getD i 0) - 1) 0 = v) ≤ 1 := by
      apply dr_countP_le_one _ List.nodup_range
      intro a ha b hb hPa hPb
      rw [List.mem_range] at ha hb
      have e : ∀ c, c < σ.length → σ.idxOf (σ.getD c 0) = c := fun c hc => by
        rw [List.getD_eq_getElem _ _ hc]; exact List.get_idxOf hnd ⟨c, hc⟩
      simp only [e a ha, e b hb] at hPa hPb
      have := dr_getD_eq hnd (i := a - 1) (j := b - 1) (by omega) (by omega)
        (hPa.2.trans hPb.2.symm)
      omega
    simp only [List.length_cons, List.length_nil]
    split_ifs <;> omega

theorem dr_bwd (x : List SatSym) (h : DCLang (dcT x)) : UHPathLang x := by
  have hcl : clauses (dcT x) = [zero, zero] :: clauses x :=
    Pnp.Karp.Clique.clauses_flatMap _ (by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · exact Pnp.Karp.Clique.sep_not_mem_clauses x c hc)
  unfold DCLang at h; rw [hcl] at h
  obtain ⟨σ, p, hperm, hpar, hdeg⟩ := h
  simp only [List.length_cons, List.length_nil] at hdeg
  have hpar1 : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ∈ σ.take i :=
    fun i h1 h2 => (hpar i h1 h2).1
  have hlt : ∀ v ∈ σ, v < (clauses x).length := fun v hv =>
    List.mem_range.1 (hperm.subset hv)
  -- the invariant
  have key : ∀ k, 1 ≤ k → k ≤ σ.length → ∃ P : List ℕ, P.Perm (σ.take k) ∧
      (∀ i, i + 1 < P.length → adjU x (P.getD i 0) (P.getD (i + 1) 0)) ∧
      ∀ j, 0 < j → j + 1 < P.length → 2 ≤ dr_D σ p k (P.getD j 0) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact ⟨σ.take 1, List.Perm.refl _, fun i hi => by simp at hi,
        fun j hj hj' => by simp at hj'⟩
    | succ k hk ih =>
      intro hkl
      obtain ⟨P, hP, hch, hint⟩ := ih (by omega)
      have hPl : P.length = k := by rw [hP.length_eq]; simp; omega
      set v := σ.getD k 0 with hv
      obtain ⟨hqm, hadj⟩ := hpar k hk (by omega)
      set q := p v with hq
      have htake : σ.take (k + 1) = σ.take k ++ [v] := by
        rw [List.take_add_one, hv, List.getD_eq_getElem _ _ (by omega),
          List.getElem?_eq_getElem (by omega)]; rfl
      have hqlt : q < (clauses x).length := hlt q (List.mem_of_mem_take hqm)
      have hDq : dr_D σ p (k + 1) q = dr_D σ p k q + 1 := by
        rw [dr_D_succ, if_pos ⟨hk, rfl⟩]
      have hDq2 : dr_D σ p (k + 1) q ≤ 2 :=
        (dr_D_mono σ p q hkl).trans (hdeg q hqlt)
      obtain ⟨j, hj, hjq⟩ : ∃ j, j < P.length ∧ P.getD j 0 = q := by
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (hP.symm.subset hqm)
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, e]⟩
      have hend : j = 0 ∨ j + 1 = P.length := by
        by_contra hc
        have := hint j (by omega) (by omega)
        rw [hjq] at this; omega
      have hmono : ∀ u, dr_D σ p k u ≤ dr_D σ p (k + 1) u :=
        fun u => dr_D_mono σ p u (Nat.le_succ k)
      have hqpos : 2 ≤ k → 2 ≤ dr_D σ p (k + 1) q := fun h2 => by
        have := dr_D_pos σ p hpar1 h2 (by omega) q; omega
      by_cases hlast : j + 1 = P.length
      · refine ⟨P ++ [v], ?_, ?_, ?_⟩
        · rw [htake]; exact hP.append_right _
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          rw [List.getD_append _ _ _ _ (by omega)]
          by_cases hi' : i + 1 < P.length
          · rw [List.getD_append _ _ _ _ hi']; exact hch i hi'
          · have hij : i = j := by omega
            rw [List.getD_append_right _ _ _ _ (by omega), hij, hjq,
              show j + 1 - P.length = 0 by omega]
            exact Or.symm hadj
        · intro j' hj' hj'l
          simp only [List.length_append, List.length_singleton] at hj'l
          rw [List.getD_append _ _ _ _ (by omega)]
          by_cases hj'' : j' + 1 < P.length
          · exact (hint j' hj' hj'').trans (hmono _)
          · rw [show j' = j by omega, hjq]; exact hqpos (by omega)
      · have hj0 : j = 0 := by omega
        have hq0 : P.getD 0 0 = q := hj0 ▸ hjq
        refine ⟨v :: P, ?_, ?_, ?_⟩
        · rw [htake]; exact (hP.cons v).trans (List.perm_append_singleton _ _).symm
        · intro i hi
          simp only [List.length_cons] at hi
          cases i with
          | zero =>
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [hq0]; exact hadj
          | succ i =>
            simp only [List.getD_cons_succ]; exact hch i (by omega)
        · intro j' hj' hj'l
          simp only [List.length_cons] at hj'l
          obtain ⟨j', rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
          simp only [List.getD_cons_succ]
          by_cases hj'' : j' = 0
          · rw [hj'', hq0]; exact hqpos (by omega)
          · exact (hint j' (by omega) (by omega)).trans (hmono _)
  by_cases hσ0 : σ.length = 0
  · refine ⟨σ, hperm, fun i hi => by omega⟩
  · obtain ⟨P, hP, hch, -⟩ := key σ.length (by omega) le_rfl
    rw [List.take_length] at hP
    exact ⟨P, hP.trans hperm, hch⟩

theorem uhpath_iff_dc (x : List SatSym) : UHPathLang x ↔ DCLang (dcT x) :=
  ⟨fun ⟨_, hσ⟩ => dr_fwd x hσ, dr_bwd x⟩

end Pnp.Karp.DegTree
