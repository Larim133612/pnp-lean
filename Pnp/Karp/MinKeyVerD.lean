import Pnp.Karp.MinKeyVerC

/-!
# MINIMUM CARDINALITY KEY ∈ NP: the semantics of the checks, derivation depths

* `mkv_go_iff`, `mkv_rowC_iff`, `mkv_fin_iff`: what the verifier checks, quantified;
* `mkv_S k`: the attributes derivable in at most `k` rounds; `mkv_d`: the derivation depth;
* `mkv_wit`: a witness row of a derivable attribute outside `K` (all its `pos` entries of
  smaller depth); `mkv_cnt`, `mkv_mx`: the ranks of the certificate (`mkv_rk_pos`,
  `mkv_rk_wit`).
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS Pnp.Karp.UFVS

/-! ## The checks, quantified -/

theorem mkv_go_iff (y : Str) : ∀ (rows : List (List SatSym)) (R : Str) (i : ℕ),
    mkv_go y rows R i = true ↔
      ∀ j < rows.length, mkv_rowR y (i + j) (rows.getD j []) (mkv_nx2^[j] R) = true
  | [], R, i => by simp [mkv_go]
  | r :: rows, R, i => by
    rw [mkv_go, Bool.and_eq_true, mkv_go_iff y rows]
    constructor
    · rintro ⟨h0, h1⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · simpa [iterate_succ_apply, show i + (j + 1) = i + 1 + j by omega] using
          h1 j (by simpa using hj)
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
      simpa [iterate_succ_apply, show i + (j + 1) = i + 1 + j by omega] using
        h (j + 1) (by simpa using hj)

theorem mkv_rowC_iff (a i : ℕ) : ∀ (r : List SatSym) (Y : Str),
    mkv_rowC a i r Y = true ↔
      ∀ t < r.length, mkv_bad a i (r.getD t zero) (mkv_nx2^[t] Y) = false
  | [], Y => by simp [mkv_rowC]
  | s :: r, Y => by
    rw [mkv_rowC, Bool.and_eq_true, mkv_rowC_iff a i r, Bool.not_eq_true']
    constructor
    · rintro ⟨h0, h1⟩ t ht
      rcases t with _ | t
      · simpa using h0
      · simpa [iterate_succ_apply] using h1 t (by simpa using ht)
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun t ht => ?_⟩
      simpa [iterate_succ_apply] using h (t + 1) (by simpa using ht)

/-- `1` for a block with first field `0`. -/
def mkv_z0 (Y : Str) : ℕ := if fvv_rk Y = 0 then 1 else 0

theorem mkv_fin_iff (I : ℕ) : ∀ (n c : ℕ) (Y : Str),
    mkv_fin I c n Y = true ↔
      (∀ t < n, (mkv_nx2^[t] Y).head? = some false ∧
        (fvv_rk (mkv_nx2^[t] Y) ≠ 0 → fvv_rk (mkv_nx2^[t] Y) < I)) ∧
      (∑ t ∈ Finset.range n, mkv_z0 (mkv_nx2^[t] Y)) ≤ c ∧
      mkv_fz I (mkv_nx2^[n] Y) = true
  | 0, c, Y => by simp [mkv_fin]
  | n + 1, c, Y => by
    have ih := mkv_fin_iff I n
    rw [Finset.sum_range_succ']
    simp only [iterate_succ_apply]
    have hall : (∀ t < n + 1, (mkv_nx2^[t] Y).head? = some false ∧
        (fvv_rk (mkv_nx2^[t] Y) ≠ 0 → fvv_rk (mkv_nx2^[t] Y) < I)) ↔
        ((Y.head? = some false ∧ (fvv_rk Y ≠ 0 → fvv_rk Y < I)) ∧
          ∀ t < n, (mkv_nx2^[t] (mkv_nx2 Y)).head? = some false ∧
            (fvv_rk (mkv_nx2^[t] (mkv_nx2 Y)) ≠ 0 → fvv_rk (mkv_nx2^[t] (mkv_nx2 Y)) < I)) := by
      constructor
      · intro h
        refine ⟨h 0 (by omega), fun t ht => ?_⟩
        have := h (t + 1) (by omega)
        rwa [iterate_succ_apply] at this
      · rintro ⟨h0, h1⟩ t ht
        rcases t with _ | t
        · exact h0
        · rw [iterate_succ_apply]; exact h1 t (by omega)
    rw [hall]
    simp only [mkv_fin, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h0 : fvv_rk Y = 0
    · have hz : mkv_z0 (mkv_nx2^[0] Y) = 1 := by simp [mkv_z0, h0]
      rw [hz]
      simp only [h0, if_true, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hh, hc, h1, h2, h3⟩
        exact ⟨⟨⟨hh, fun h => (h rfl).elim⟩, h1⟩, by omega, h3⟩
      · rintro ⟨⟨⟨hh, -⟩, h1⟩, h2, h3⟩
        exact ⟨hh, by omega, h1, by omega, h3⟩
    · have hz : mkv_z0 (mkv_nx2^[0] Y) = 0 := by simp [mkv_z0, h0]
      rw [hz]
      simp only [h0, if_false, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hh, hc, h1, h2, h3⟩
        exact ⟨⟨⟨hh, fun _ => hc⟩, h1⟩, by omega, h3⟩
      · rintro ⟨⟨⟨hh, hc⟩, h1⟩, h2, h3⟩
        exact ⟨hh, hc h0, h1, by omega, h3⟩

theorem mkv_fz_iff (I : ℕ) (Y : Str) :
    mkv_fz I Y = true ↔ ∀ k, (mkv_nx2^[k] Y).head? = some false →
      0 < fvv_rk (mkv_nx2^[k] Y) ∧ fvv_rk (mkv_nx2^[k] Y) < I :=
  mkv_all_iff _ (by simp) Y

/-! ## Derivation depths -/

section Depth

variable (fds : List (List SatSym)) (K : Finset ℕ)

/-- The attributes derivable in at most `k` rounds. -/
def mkv_S : ℕ → ℕ → Prop
  | 0, a => a ∈ K
  | k + 1, a => mkv_S k a ∨
      ∃ f ∈ fds, f.getD a zero = neg ∧ ∀ b, f.getD b zero = pos → mkv_S k b

variable {fds K}

theorem mkv_S_mono {k k' a : ℕ} (hk : k ≤ k') (h : mkv_S fds K k a) : mkv_S fds K k' a := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ k' _ ih => rw [mkv_S]; exact Or.inl ih

theorem mkv_der_of_S : ∀ {k a : ℕ}, mkv_S fds K k a → Derivable fds K a
  | 0, _, h => .base h
  | k + 1, a, h => by
    rw [mkv_S] at h
    rcases h with h | ⟨f, hf, hn, hp⟩
    · exact mkv_der_of_S h
    · exact .step f hf hn fun b hb => mkv_der_of_S (hp b hb)

theorem mkv_lt_of_getD {f : List SatSym} {b : ℕ} (h : f.getD b zero ≠ zero) : b < f.length := by
  by_contra hc
  exact h (List.getD_eq_default _ _ (by omega))

theorem mkv_S_of_der {a : ℕ} (h : Derivable fds K a) : ∃ k, mkv_S fds K k a := by
  classical
  induction h with
  | base ha => exact ⟨0, ha⟩
  | step f hf hfa _ ih =>
    let g : ℕ → ℕ := fun b => if hb : f.getD b zero = pos then Nat.find (ih b hb) else 0
    refine ⟨(Finset.range f.length).sup g + 1, ?_⟩
    rw [mkv_S]
    refine Or.inr ⟨f, hf, hfa, fun b hb => ?_⟩
    have hbl : b < f.length := mkv_lt_of_getD (by rw [hb]; decide)
    have h1 : g b ≤ (Finset.range f.length).sup g := Finset.le_sup (Finset.mem_range.2 hbl)
    have h2 : mkv_S fds K (g b) b := by
      simp only [g, dif_pos hb]; exact Nat.find_spec (ih b hb)
    exact mkv_S_mono h1 h2

variable (fds K)

open Classical in
/-- The derivation depth. -/
noncomputable def mkv_d (a : ℕ) : ℕ := if h : ∃ k, mkv_S fds K k a then Nat.find h else 0

variable {fds K}

theorem mkv_S_d {a : ℕ} (h : Derivable fds K a) : mkv_S fds K (mkv_d fds K a) a := by
  classical
  have h' := mkv_S_of_der h
  unfold mkv_d
  rw [dif_pos h']
  convert Nat.find_spec h'

theorem mkv_d_le {k a : ℕ} (h : mkv_S fds K k a) : mkv_d fds K a ≤ k := by
  classical
  have h' : ∃ k, mkv_S fds K k a := ⟨k, h⟩
  unfold mkv_d
  rw [dif_pos h']
  convert Nat.find_min' h' h

theorem mkv_d_mem {a : ℕ} (ha : a ∈ K) : mkv_d fds K a = 0 :=
  Nat.le_zero.1 (mkv_d_le (k := 0) ha)

variable (fds K)

/-- A witness row of `a`. -/
def mkv_Wt (a j : ℕ) : Prop := j < fds.length ∧ (fds.getD j []).getD a zero = neg ∧
  ∀ b, (fds.getD j []).getD b zero = pos → mkv_S fds K (mkv_d fds K a - 1) b

open Classical in
noncomputable def mkv_wit (a : ℕ) : ℕ := if h : ∃ j, mkv_Wt fds K a j then Nat.find h else 0

variable {fds K}

theorem mkv_wit_spec {a : ℕ} (h : Derivable fds K a) (ha : a ∉ K) :
    mkv_Wt fds K a (mkv_wit fds K a) := by
  classical
  have hS := mkv_S_d h
  have hex : ∃ j, mkv_Wt fds K a j := by
    rcases hd : mkv_d fds K a with _ | k
    · rw [hd] at hS; exact absurd hS ha
    · rw [hd, mkv_S] at hS
      rcases hS with hS | ⟨f, hf, hn, hp⟩
      · have := mkv_d_le hS; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
        refine ⟨j, hj, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ hj]; exact hn
        · intro b hb
          rw [List.getD_eq_getElem _ _ hj] at hb
          rw [hd]; exact hp b hb
  unfold mkv_wit
  rw [dif_pos hex]
  convert Nat.find_spec hex

theorem mkv_getD_mem {j : ℕ} (hj : j < fds.length) : fds.getD j [] ∈ fds := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

/-! ## Ranks -/

variable (fds K)

open Classical in
/-- The number of derivable attributes `< L` of depth `< x`. -/
noncomputable def mkv_cnt (L x : ℕ) : ℕ :=
  ((Finset.range L).filter fun u => Derivable fds K u ∧ mkv_d fds K u < x).card

open Classical in
/-- The largest depth of a `pos` entry of the row `j`. -/
noncomputable def mkv_mx (j : ℕ) : ℕ :=
  ((Finset.range (fds.getD j []).length).filter fun b => (fds.getD j []).getD b zero = pos).sup
    (mkv_d fds K)

variable {fds K}

theorem mkv_cnt_le (L x : ℕ) : mkv_cnt fds K L x ≤ L := by
  classical
  unfold mkv_cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem mkv_cnt_mono (L : ℕ) {x x' : ℕ} (h : x ≤ x') : mkv_cnt fds K L x ≤ mkv_cnt fds K L x' := by
  classical
  unfold mkv_cnt
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1, by omega⟩

/-- A `pos` entry of a used row has a smaller rank than the row. -/
theorem mkv_rk_pos (L : ℕ) {j b : ℕ} (hpos : (fds.getD j []).getD b zero = pos)
    (hder : Derivable fds K b) (hL : (fds.getD j []).length ≤ L) :
    2 * mkv_cnt fds K L (mkv_d fds K b) + 2 < 2 * mkv_cnt fds K L (mkv_mx fds K j + 1) + 1 := by
  classical
  have hbl : b < (fds.getD j []).length := mkv_lt_of_getD (by rw [hpos]; decide)
  have hle : mkv_d fds K b ≤ mkv_mx fds K j :=
    Finset.le_sup (f := mkv_d fds K) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hbl, hpos⟩)
  have : mkv_cnt fds K L (mkv_d fds K b) < mkv_cnt fds K L (mkv_mx fds K j + 1) := by
    unfold mkv_cnt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hder, by omega⟩
      · simp
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1, by omega⟩
  omega

/-- The witness row of `a` has a smaller rank than `a`. -/
theorem mkv_rk_wit (L : ℕ) {a : ℕ} (h : Derivable fds K a) (ha : a ∉ K) :
    2 * mkv_cnt fds K L (mkv_mx fds K (mkv_wit fds K a) + 1) + 1 <
      2 * mkv_cnt fds K L (mkv_d fds K a) + 2 := by
  classical
  obtain ⟨-, -, hp⟩ := mkv_wit_spec h ha
  have hd : mkv_d fds K a ≠ 0 := by
    intro hd
    have := mkv_S_d h
    rw [hd] at this
    exact ha this
  have hmx : mkv_mx fds K (mkv_wit fds K a) + 1 ≤ mkv_d fds K a := by
    have : mkv_mx fds K (mkv_wit fds K a) ≤ mkv_d fds K a - 1 := by
      unfold mkv_mx
      apply Finset.sup_le
      intro b hb
      simp only [Finset.mem_filter] at hb
      exact mkv_d_le (hp b hb.2)
    omega
  have := mkv_cnt_mono (fds := fds) (K := K) L hmx
  omega

end Depth

end Pnp.Karp.MinKey
