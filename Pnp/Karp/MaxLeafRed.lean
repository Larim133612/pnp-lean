import Pnp.Karp.MaxLeaf
import Pnp.Karp.CliqueRed

/-!
# MAXIMUM LEAF SPANNING TREE: correctness of the reduction from SET COVER

`sc_iff_ml`: `SCLang x ↔ MLLang (mlT x)` for every word `x`.

* Adjacency of `mlG N rs` (`mlr_ent`, `mlr_adjP`, `mlr_adjE`): the pendants `1, 2` are adjacent
  only to `0`, an element `3 + e` only to sets `3 + N + j` containing `e`.
* *Tree ⇒ cover* (`mlr_bwd`): the hub is inner (`mlr_hub`); two tree-adjacent leaves are
  impossible on `≥ 3` vertices (`mlr_two_leaves`); every element has a set as tree neighbour
  (`mlr_nb`); the cover is the image of the inner vertices `≥ 3` under
  "set itself / neighbour set of an element", of size `≤ #inner - 1 ≤ k`.
* *Cover ⇒ tree* (`mlr_fwd`): order `0, 1, 2`, sets, elements (`mlr_g`); the pendants and sets
  hang on `0`, every element on a chosen set containing it; only `0` and chosen sets are inner.
-/

namespace Pnp.Karp.MaxLeaf

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.DegTree Pnp.Karp.SetCover

theorem mlr_len (N : ℕ) (rs : List (List SatSym)) : (mlG N rs).length = N + rs.length + 3 := by
  simp [mlG]

theorem mlr_row0 (N : ℕ) (rs : List (List SatSym)) : (mlG N rs).getD 0 [] = [] := rfl
theorem mlr_row1 (N : ℕ) (rs : List (List SatSym)) : (mlG N rs).getD 1 [] = [pos] := rfl
theorem mlr_row2 (N : ℕ) (rs : List (List SatSym)) : (mlG N rs).getD 2 [] = [pos] := rfl

theorem mlr_rowE (N : ℕ) (rs : List (List SatSym)) {e : ℕ} (he : e < N) :
    (mlG N rs).getD (3 + e) [] = [] := by
  rw [show 3 + e = e + 1 + 1 + 1 by omega]
  simp only [mlG, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simpa using he)]
  simp [he]

theorem mlr_rowS (N : ℕ) (rs : List (List SatSym)) {j : ℕ} (hj : j < rs.length) :
    (mlG N rs).getD (3 + N + j) [] = pos :: zero :: zero :: rs.getD j [] := by
  rw [show 3 + N + j = N + j + 1 + 1 + 1 by omega]
  simp only [mlG, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [hj]

theorem mlr_rowBig (N : ℕ) (rs : List (List SatSym)) {v : ℕ} (hv : N + rs.length + 3 ≤ v) :
    (mlG N rs).getD v [] = [] := by
  rw [List.getD_eq_default _ _ (by rw [mlr_len]; exact hv)]

theorem mlr_ent (N : ℕ) (rs : List (List SatSym)) {a b : ℕ}
    (h : entR (mlG N rs) a b = pos) :
    ((a = 1 ∨ a = 2) ∧ b = 0) ∨ (∃ j < rs.length, a = 3 + N + j ∧
      (b = 0 ∨ (3 ≤ b ∧ (rs.getD j []).getD (b - 3) zero = pos))) := by
  unfold entR at h
  rcases Nat.lt_or_ge a 3 with ha | ha
  · interval_cases a
    · rw [mlr_row0] at h; simp at h
    · rw [mlr_row1] at h; left; refine ⟨by omega, ?_⟩
      cases b with
      | zero => rfl
      | succ b => simp at h
    · rw [mlr_row2] at h; left; refine ⟨by omega, ?_⟩
      cases b with
      | zero => rfl
      | succ b => simp at h
  rcases Nat.lt_or_ge a (3 + N) with ha' | ha'
  · obtain ⟨e, rfl⟩ : ∃ e, a = 3 + e := ⟨a - 3, by omega⟩
    rw [mlr_rowE N rs (by omega)] at h; simp at h
  rcases Nat.lt_or_ge a (N + rs.length + 3) with ha'' | ha''
  · obtain ⟨j, rfl⟩ : ∃ j, a = 3 + N + j := ⟨a - 3 - N, by omega⟩
    rw [mlr_rowS N rs (by omega)] at h
    right; refine ⟨j, by omega, rfl, ?_⟩
    match b, h with
    | 0, _ => left; rfl
    | 1, h => simp at h
    | 2, h => simp at h
    | b + 3, h => right; simpa using h
  · rw [mlr_rowBig N rs ha''] at h; simp at h


theorem mlr_adjP (N : ℕ) (rs : List (List SatSym)) {a b : ℕ} (ha : a = 1 ∨ a = 2)
    (h : adjR (mlG N rs) a b) : b = 0 := by
  rcases h with h | h
  · rcases mlr_ent N rs h with h | ⟨j, -, rfl, -⟩
    · exact h.2
    · omega
  · rcases mlr_ent N rs h with h | ⟨j, -, rfl, h⟩
    · omega
    · omega

theorem mlr_adjE (N : ℕ) (rs : List (List SatSym)) {e b : ℕ} (he : e < N)
    (h : adjR (mlG N rs) (3 + e) b) :
    ∃ j < rs.length, b = 3 + N + j ∧ (rs.getD j []).getD e zero = pos := by
  rcases h with h | h
  · rcases mlr_ent N rs h with h | ⟨j, -, h, -⟩ <;> omega
  · rcases mlr_ent N rs h with h | ⟨j, hj, hb, h2⟩
    · omega
    · rcases h2 with h2 | h2
      · omega
      · exact ⟨j, hj, hb, by simpa using h2.2⟩

theorem mlr_adjSE (N : ℕ) (rs : List (List SatSym)) {e j : ℕ} (hj : j < rs.length)
    (h : (rs.getD j []).getD e zero = pos) : adjR (mlG N rs) (3 + e) (3 + N + j) := by
  right; unfold entR; rw [mlr_rowS N rs hj, show 3 + e = e + 1 + 1 + 1 by omega]
  simpa using h

theorem mlr_adjS0 (N : ℕ) (rs : List (List SatSym)) {j : ℕ} (hj : j < rs.length) :
    adjR (mlG N rs) (3 + N + j) 0 := by
  left; unfold entR; rw [mlr_rowS N rs hj]; rfl

theorem mlr_adj10 (N : ℕ) (rs : List (List SatSym)) : adjR (mlG N rs) 1 0 := Or.inl rfl
theorem mlr_adj20 (N : ℕ) (rs : List (List SatSym)) : adjR (mlG N rs) 2 0 := Or.inl rfl


/-! ### Generic counting lemmas -/

theorem mlr_countP_le_card (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (T : Finset ℕ)
    (h : ∀ v < n, Q v → v ∈ T) : (List.range n).countP (fun v => Q v) ≤ T.card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_le_card
  intro v hv
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
  exact h v hv.1 hv.2

theorem mlr_two_le_countP (L : ℕ) (Q : ℕ → Prop) [DecidablePred Q] {i j : ℕ} (hi : i < L)
    (hj : j < L) (hij : i ≠ j) (hQi : Q i) (hQj : Q j) :
    2 ≤ (List.range L).countP (fun v => Q v) := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have : ({i, j} : Finset ℕ) ⊆ ((List.range L).filter (fun v => Q v)).toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [*]
  have h2 := Finset.card_le_card this
  rw [Finset.card_pair hij] at h2
  exact h2

theorem mlr_cnt_sub (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (hn : 1 ≤ n) (h0 : ¬ P 0) :
    (List.range n).countP (fun v => 3 ≤ v ∧ ¬ P v) + 1 ≤
      (List.range n).countP (fun v => ¬ P v) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_cons, List.countP_map,
    List.countP_map]
  have : (List.range n).countP ((fun v => decide (3 ≤ v ∧ ¬ P v)) ∘ Nat.succ) ≤
      (List.range n).countP ((fun v => decide (¬ P v)) ∘ Nat.succ) := by
    apply List.countP_mono_left
    intro x _ hx
    simp only [Function.comp, decide_eq_true_eq] at hx ⊢
    exact hx.2
  simp only [h0, not_false_eq_true, and_true, decide_true, if_true]
  have : decide (3 ≤ 0) = false := by decide
  rw [this, if_neg (by simp)]
  omega

/-! ### Rooted trees -/

theorem mlr_getD_eq {σ : List ℕ} (hn : σ.Nodup) {i j : ℕ} (hi : i < σ.length)
    (hj : j < σ.length) (h : σ.getD i 0 = σ.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hn).1 h

theorem mlr_closed {σ : List ℕ} {p : ℕ → ℕ} {a b : ℕ}
    (hpar : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ∈ σ.take i)
    (h0 : σ.getD 0 0 = a) (hb : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ≠ b)
    (ha : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) = a → σ.getD i 0 = b) :
    ∀ i < σ.length, σ.getD i 0 = a ∨ σ.getD i 0 = b := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · exact Or.inl h0
    · have hm := hpar i hi1 hi
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hm
      simp only [List.length_take] at hj
      rw [List.getElem_take] at e
      have hjl : j < σ.length := by omega
      have := ih j (by omega) hjl
      rw [List.getD_eq_getElem _ _ hjl, e] at this
      rcases this with h | h
      · exact Or.inr (ha i hi1 hi h)
      · exact absurd h (hb i hi1 hi)

theorem mlr_deg_nonroot {σ : List ℕ} (p : ℕ → ℕ) {v : ℕ} (h : σ.head? ≠ some v) :
    treeDeg σ p v = 1 + (List.range σ.length).countP
      (fun i => 1 ≤ i ∧ p (σ.getD i 0) = v) := by
  unfold treeDeg; rw [if_neg h]

theorem mlr_deg_root {σ : List ℕ} (p : ℕ → ℕ) {v : ℕ} (h : σ.head? = some v) :
    treeDeg σ p v = (List.range σ.length).countP
      (fun i => 1 ≤ i ∧ p (σ.getD i 0) = v) := by
  unfold treeDeg; rw [if_pos h, zero_add]

theorem mlr_head {σ : List ℕ} (h : 0 < σ.length) : σ.head? = some (σ.getD 0 0) := by
  cases σ with
  | nil => simp at h
  | cons a t => rfl

theorem mlr_head_iff {σ : List ℕ} (hn : σ.Nodup) {i : ℕ} (hi : i < σ.length) :
    σ.head? = some (σ.getD i 0) ↔ i = 0 := by
  rw [mlr_head (by omega), Option.some.injEq]
  constructor
  · intro h; exact (mlr_getD_eq hn (by omega) hi h).symm
  · rintro rfl; rfl

/-- Two adjacent leaves in a rooted spanning tree on at least `3` vertices are impossible. -/
theorem mlr_two_leaves {σ : List ℕ} {p : ℕ → ℕ} (hn : σ.Nodup) (h3 : 3 ≤ σ.length)
    (hpar : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ∈ σ.take i) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < σ.length) (hv : treeDeg σ p (σ.getD i 0) = 1)
    (hc : treeDeg σ p (p (σ.getD i 0)) = 1) : False := by
  set v := σ.getD i 0 with hvdef
  set c := p v with hcdef
  have hvr : σ.head? ≠ some v := fun h => by
    have := (mlr_head_iff hn hi).1 h; omega
  rw [mlr_deg_nonroot p hvr] at hv
  have hv0 : ∀ i', 1 ≤ i' → i' < σ.length → p (σ.getD i' 0) ≠ v := by
    intro i' h1 h2 he
    have : 0 < (List.range σ.length).countP (fun i => 1 ≤ i ∧ p (σ.getD i 0) = v) :=
      List.countP_pos_iff.2 ⟨i', List.mem_range.2 h2, decide_eq_true ⟨h1, he⟩⟩
    omega
  have hcpos : 0 < (List.range σ.length).countP (fun i => 1 ≤ i ∧ p (σ.getD i 0) = c) :=
    List.countP_pos_iff.2 ⟨i, List.mem_range.2 hi, decide_eq_true ⟨hi1, rfl⟩⟩
  have hcr : σ.head? = some c := by
    by_contra hh
    rw [mlr_deg_nonroot p hh] at hc; omega
  rw [mlr_deg_root p hcr] at hc
  have hc0 : σ.getD 0 0 = c := by
    rw [mlr_head (by omega)] at hcr; exact Option.some.inj hcr
  have honly : ∀ i', 1 ≤ i' → i' < σ.length → p (σ.getD i' 0) = c → σ.getD i' 0 = v := by
    intro i' h1 h2 he
    by_contra hne
    have hii : i' ≠ i := fun h => hne (h ▸ rfl)
    have := mlr_two_le_countP σ.length (fun i => 1 ≤ i ∧ p (σ.getD i 0) = c) h2 hi hii
      ⟨h1, he⟩ ⟨hi1, rfl⟩
    omega
  have hcl := mlr_closed hpar hc0 hv0 honly
  have e0 := hcl 0 (by omega)
  have e1 := hcl 1 (by omega)
  have e2 := hcl 2 (by omega)
  have d01 : σ.getD 0 0 ≠ σ.getD 1 0 := fun h => by
    have := mlr_getD_eq hn (i := 0) (j := 1) (by omega) (by omega) h; omega
  have d02 : σ.getD 0 0 ≠ σ.getD 2 0 := fun h => by
    have := mlr_getD_eq hn (i := 0) (j := 2) (by omega) (by omega) h; omega
  have d12 : σ.getD 1 0 ≠ σ.getD 2 0 := fun h => by
    have := mlr_getD_eq hn (i := 1) (j := 2) (by omega) (by omega) h; omega
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    first
    | exact d01 (e0.trans e1.symm)
    | exact d02 (e0.trans e2.symm)
    | exact d12 (e1.trans e2.symm)


/-- A tree neighbour of `v`: its parent, or the first child `σ₁` for the root. -/
def mlr_nb (σ : List ℕ) (p : ℕ → ℕ) (v : ℕ) : ℕ :=
  if σ.head? = some v then σ.getD 1 0 else p v

theorem mlr_root_child {σ : List ℕ} {p : ℕ → ℕ} (h2 : 2 ≤ σ.length)
    (hpar : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ∈ σ.take i) :
    p (σ.getD 1 0) = σ.getD 0 0 := by
  have := hpar 1 le_rfl (by omega)
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, σ = a :: b :: t := by
    match σ, h2 with
    | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
  simpa using this

theorem mlr_nb_adj (M : List (List SatSym)) {σ : List ℕ} {p : ℕ → ℕ} (hn : σ.Nodup)
    (h2 : 2 ≤ σ.length)
    (hpar : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR M (σ.getD i 0) (p (σ.getD i 0)))
    {i : ℕ} (hi : i < σ.length) : adjR M (σ.getD i 0) (mlr_nb σ p (σ.getD i 0)) := by
  unfold mlr_nb
  by_cases hr : σ.head? = some (σ.getD i 0)
  · rw [if_pos hr]
    have h0 := (mlr_head_iff hn hi).1 hr
    subst h0
    have := (hpar 1 le_rfl (by omega)).2
    rw [mlr_root_child h2 (fun i a b => (hpar i a b).1)] at this
    exact Or.symm this
  · rw [if_neg hr]
    have : i ≠ 0 := fun h => hr ((mlr_head_iff hn hi).2 h)
    exact (hpar i (by omega) hi).2

theorem mlr_nb_leaf {σ : List ℕ} {p : ℕ → ℕ} (hn : σ.Nodup) (h3 : 3 ≤ σ.length)
    (hpar : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ∈ σ.take i)
    {i : ℕ} (hi : i < σ.length) (hv : treeDeg σ p (σ.getD i 0) = 1)
    (hc : treeDeg σ p (mlr_nb σ p (σ.getD i 0)) = 1) : False := by
  unfold mlr_nb at hc
  by_cases hr : σ.head? = some (σ.getD i 0)
  · rw [if_pos hr] at hc
    have h0 := (mlr_head_iff hn hi).1 hr
    subst h0
    refine mlr_two_leaves hn h3 hpar (i := 1) le_rfl (by omega) hc ?_
    rw [mlr_root_child (by omega) hpar]; exact hv
  · rw [if_neg hr] at hc
    have : i ≠ 0 := fun h => hr ((mlr_head_iff hn hi).2 h)
    exact mlr_two_leaves hn h3 hpar (by omega) hi hv hc

theorem mlr_mem_idx {σ : List ℕ} {v : ℕ} (h : v ∈ σ) : ∃ i < σ.length, σ.getD i 0 = v := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, e]⟩

theorem mlr_hub (N : ℕ) (rs : List (List SatSym)) {σ : List ℕ} {p : ℕ → ℕ}
    (hperm : σ.Perm (List.range (mlG N rs).length))
    (hpar : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR (mlG N rs) (σ.getD i 0) (p (σ.getD i 0))) :
    treeDeg σ p 0 ≠ 1 := by
  have hn : σ.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlen : σ.length = N + rs.length + 3 := by rw [hperm.length_eq, List.length_range, mlr_len]
  have hm : ∀ v, v < N + rs.length + 3 → v ∈ σ := fun v hv =>
    hperm.symm.subset (List.mem_range.2 (by rw [mlr_len]; exact hv))
  obtain ⟨i1, hi1, e1⟩ := mlr_mem_idx (hm 1 (by omega))
  obtain ⟨i2, hi2, e2⟩ := mlr_mem_idx (hm 2 (by omega))
  have hp : ∀ i, 1 ≤ i → i < σ.length → (σ.getD i 0 = 1 ∨ σ.getD i 0 = 2) →
      p (σ.getD i 0) = 0 := fun i h1 h2 h => mlr_adjP N rs h (hpar i h1 h2).2
  have h12 : i1 ≠ i2 := by rintro rfl; rw [e1] at e2; omega
  by_cases hr : σ.head? = some 0
  · rw [mlr_deg_root p hr]
    have h0 : σ.getD 0 0 = 0 := by rw [mlr_head (by omega)] at hr; exact Option.some.inj hr
    have hi1' : i1 ≠ 0 := by rintro rfl; omega
    have hi2' : i2 ≠ 0 := by rintro rfl; omega
    have := mlr_two_le_countP σ.length (fun i => 1 ≤ i ∧ p (σ.getD i 0) = 0) hi1 hi2 h12
      ⟨by omega, hp i1 (by omega) hi1 (Or.inl e1)⟩ ⟨by omega, hp i2 (by omega) hi2 (Or.inr e2)⟩
    omega
  · rw [mlr_deg_nonroot p hr]
    obtain ⟨i, hi, hi0, hx⟩ : ∃ i < σ.length, 1 ≤ i ∧ (σ.getD i 0 = 1 ∨ σ.getD i 0 = 2) := by
      rcases Nat.eq_zero_or_pos i1 with h | h
      · exact ⟨i2, hi2, by omega, Or.inr e2⟩
      · exact ⟨i1, hi1, h, Or.inl e1⟩
    have : 0 < (List.range σ.length).countP (fun i => 1 ≤ i ∧ p (σ.getD i 0) = 0) :=
      List.countP_pos_iff.2 ⟨i, List.mem_range.2 hi, decide_eq_true ⟨hi0, hp i hi0 hi hx⟩⟩
    omega


/-- *Tree ⇒ cover.* -/
theorem mlr_bwd (N k : ℕ) (rs : List (List SatSym)) {σ : List ℕ} {p : ℕ → ℕ}
    (hperm : σ.Perm (List.range (mlG N rs).length))
    (hpar : ∀ i, 1 ≤ i → i < σ.length →
      p (σ.getD i 0) ∈ σ.take i ∧ adjR (mlG N rs) (σ.getD i 0) (p (σ.getD i 0)))
    (hK : N + rs.length + 2 - k ≤ leafCnt (mlG N rs).length σ p) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ i ∈ S, i < rs.length) ∧
      ∀ e < N, ∃ i ∈ S, (rs.getD i []).getD e zero = pos := by
  classical
  have hn : σ.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlen : σ.length = N + rs.length + 3 := by rw [hperm.length_eq, List.length_range, mlr_len]
  have hm : ∀ v, v < N + rs.length + 3 → v ∈ σ := fun v hv =>
    hperm.symm.subset (List.mem_range.2 (by rw [mlr_len]; exact hv))
  have hpar1 : ∀ i, 1 ≤ i → i < σ.length → p (σ.getD i 0) ∈ σ.take i :=
    fun i h1 h2 => (hpar i h1 h2).1
  rw [mlr_len] at hK
  set n := N + rs.length + 3 with hndef
  -- the element neighbours
  have hE : ∀ e < N, ∃ j < rs.length, mlr_nb σ p (3 + e) = 3 + N + j ∧
      (rs.getD j []).getD e zero = pos ∧
      (treeDeg σ p (3 + e) = 1 → treeDeg σ p (3 + N + j) ≠ 1) := by
    intro e he
    obtain ⟨i, hi, hv⟩ := mlr_mem_idx (hm (3 + e) (by omega))
    have hadj := mlr_nb_adj (mlG N rs) hn (by omega) hpar hi
    rw [hv] at hadj
    obtain ⟨j, hj, hb, hc⟩ := mlr_adjE N rs he hadj
    refine ⟨j, hj, hb, hc, fun h1 h2 => ?_⟩
    rw [← hb, ← hv] at h2
    rw [← hv] at h1
    exact mlr_nb_leaf hn (by omega) hpar1 hi h1 h2
  let f : ℕ → ℕ := fun v => if v < 3 + N then mlr_nb σ p v - (3 + N) else v - (3 + N)
  let L' := (List.range n).filter (fun v => 3 ≤ v ∧ treeDeg σ p v ≠ 1)
  refine ⟨(L'.map f).toFinset, ?_, ?_, ?_⟩
  · have h1 := List.toFinset_card_le (L'.map f)
    rw [List.length_map] at h1
    have h2 : L'.length = (List.range n).countP (fun v => 3 ≤ v ∧ treeDeg σ p v ≠ 1) := by
      rw [List.countP_eq_length_filter]
    have h3 := mlr_cnt_sub n (fun v => treeDeg σ p v = 1) (by omega) (mlr_hub N rs hperm hpar)
    have h4 := List.length_eq_countP_add_countP (fun v => decide (treeDeg σ p v = 1))
      (l := List.range n)
    simp only [List.length_range, decide_not, decide_eq_true_eq] at h4
    have h5 : leafCnt n σ p = (List.range n).countP (fun v => decide (treeDeg σ p v = 1)) := rfl
    simp only [ne_eq, decide_not] at h1 h2 h3 h4
    rw [h5] at hK
    omega
  · intro i hi
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, L',
      decide_eq_true_eq] at hi
    obtain ⟨v, ⟨hv, hv3, -⟩, rfl⟩ := hi
    simp only [f]
    split_ifs with h
    · obtain ⟨j, hj, hb, -⟩ := hE (v - 3) (by omega)
      rw [show 3 + (v - 3) = v by omega] at hb
      rw [hb]; omega
    · omega
  · intro e he
    obtain ⟨j, hj, hb, hc, hl⟩ := hE e he
    refine ⟨j, ?_, hc⟩
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, L',
      decide_eq_true_eq]
    by_cases hd : treeDeg σ p (3 + e) = 1
    · refine ⟨3 + N + j, ⟨by omega, by omega, hl hd⟩, ?_⟩
      simp only [f]; rw [if_neg (by omega)]; omega
    · refine ⟨3 + e, ⟨by omega, by omega, hd⟩, ?_⟩
      simp only [f]; rw [if_pos (by omega), hb]; omega


/-- The vertex order of the forward direction: `0, 1, 2`, the sets, the elements. -/
def mlr_g (N m i : ℕ) : ℕ := if i < 3 then i else if i < 3 + m then 3 + N + (i - 3) else
  3 + (i - 3 - m)

theorem mlr_perm (N m : ℕ) :
    ((List.range (N + m + 3)).map (mlr_g N m)).Perm (List.range (N + m + 3)) := by
  have hnd : ((List.range (N + m + 3)).map (mlr_g N m)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb h
    simp only [List.mem_range] at ha hb
    unfold mlr_g at h
    split_ifs at h <;> omega
  apply (hnd.subperm _).perm_of_length_le (by simp)
  intro v hv
  simp only [List.mem_map, List.mem_range] at hv ⊢
  obtain ⟨a, ha, rfl⟩ := hv
  unfold mlr_g; split_ifs <;> omega

/-- *Cover ⇒ tree.* -/
theorem mlr_fwd (N k : ℕ) (rs : List (List SatSym)) (S : Finset ℕ) (hS : S.card ≤ k)
    (hSm : ∀ i ∈ S, i < rs.length)
    (hcov : ∀ e < N, ∃ i ∈ S, (rs.getD i []).getD e zero = pos) :
    ∃ σ : List ℕ, ∃ p : ℕ → ℕ, σ.Perm (List.range (mlG N rs).length) ∧
      (∀ i, 1 ≤ i → i < σ.length →
        p (σ.getD i 0) ∈ σ.take i ∧ adjR (mlG N rs) (σ.getD i 0) (p (σ.getD i 0))) ∧
      N + rs.length + 2 - k ≤ leafCnt (mlG N rs).length σ p := by
  classical
  set m := rs.length with hmdef
  let ch : ℕ → ℕ := fun e =>
    if h : ∃ i ∈ S, (rs.getD i []).getD e zero = pos then Classical.choose h else 0
  have hch : ∀ e < N, ch e ∈ S ∧ (rs.getD (ch e) []).getD e zero = pos := by
    intro e he
    have h := hcov e he
    simp only [ch, dif_pos h]
    exact Classical.choose_spec h
  let p : ℕ → ℕ := fun v => if 3 ≤ v ∧ v < 3 + N then 3 + N + ch (v - 3) else 0
  have hpS : ∀ w, p w = 0 ∨ ∃ j ∈ S, p w = 3 + N + j := by
    intro w
    simp only [p]
    split_ifs with h
    · exact Or.inr ⟨_, (hch (w - 3) (by omega)).1, rfl⟩
    · exact Or.inl rfl
  let σ := (List.range (N + m + 3)).map (mlr_g N m)
  have hσl : σ.length = N + m + 3 := by simp [σ]
  have hσg : ∀ i < N + m + 3, σ.getD i 0 = mlr_g N m i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hσl]; exact hi)]
    simp [σ]
  have htake : ∀ i ≤ N + m + 3, ∀ j < i, mlr_g N m j ∈ σ.take i := by
    intro i hi j hj
    simp only [σ, ← List.map_take, List.take_range, List.mem_map, List.mem_range]
    exact ⟨j, by omega, rfl⟩
  refine ⟨σ, p, by rw [mlr_len]; exact mlr_perm N m, ?_, ?_⟩
  · intro i hi1 hi
    rw [hσl] at hi
    rw [hσg i hi]
    by_cases h3 : i < 3
    · have hg : mlr_g N m i = i := by unfold mlr_g; rw [if_pos h3]
      have hp : p i = 0 := by simp only [p]; rw [if_neg (by omega)]
      rw [hg, hp]
      refine ⟨htake i hi.le 0 (by omega), ?_⟩
      interval_cases i
      · exact mlr_adj10 N rs
      · exact mlr_adj20 N rs
    by_cases hs : i < 3 + m
    · have hg : mlr_g N m i = 3 + N + (i - 3) := by unfold mlr_g; rw [if_neg h3, if_pos hs]
      have hp : p (3 + N + (i - 3)) = 0 := by simp only [p]; rw [if_neg (by omega)]
      rw [hg, hp]
      exact ⟨htake i hi.le 0 (by omega), mlr_adjS0 N rs (by omega)⟩
    · have hg : mlr_g N m i = 3 + (i - 3 - m) := by unfold mlr_g; rw [if_neg h3, if_neg hs]
      have he : i - 3 - m < N := by omega
      have hp : p (3 + (i - 3 - m)) = 3 + N + ch (i - 3 - m) := by
        simp only [p]; rw [if_pos (by omega), show 3 + (i - 3 - m) - 3 = i - 3 - m by omega]
      obtain ⟨hcS, hcc⟩ := hch _ he
      have hcm := hSm _ hcS
      rw [hg, hp]
      refine ⟨?_, mlr_adjSE N rs hcm hcc⟩
      have := htake i hi.le (3 + ch (i - 3 - m)) (by omega)
      have e : mlr_g N m (3 + ch (i - 3 - m)) = 3 + N + ch (i - 3 - m) := by
        unfold mlr_g; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      rwa [e] at this
  · rw [mlr_len]
    have hhead : σ.head? = some 0 := by
      rw [mlr_head (by omega), hσg 0 (by omega)]; rfl
    have hleaf : ∀ v < N + m + 3, ¬ treeDeg σ p v = 1 →
        v ∈ insert 0 (S.image fun j => 3 + N + j) := by
      intro v _ hv
      by_contra hc
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hc
      apply hv
      rw [mlr_deg_nonroot p (by rw [hhead]; simpa using fun h => hc.1 h.symm)]
      have : (List.range σ.length).countP (fun i => 1 ≤ i ∧ p (σ.getD i 0) = v) = 0 := by
        rw [List.countP_eq_zero]
        intro i _ hi
        simp only [decide_eq_true_eq] at hi
        rcases hpS (σ.getD i 0) with h | ⟨j, hj, h⟩
        · exact hc.1 (hi.2.symm.trans h)
        · exact hc.2 j hj (h.symm.trans hi.2)
      omega
    have h1 := mlr_countP_le_card (N + m + 3) (fun v => ¬ treeDeg σ p v = 1) _ hleaf
    have h2 := Finset.card_insert_le 0 (S.image fun j => 3 + N + j)
    have h3 : (S.image fun j => 3 + N + j).card ≤ S.card := Finset.card_image_le
    have h4 := List.length_eq_countP_add_countP (fun v => decide (treeDeg σ p v = 1))
      (l := List.range (N + m + 3))
    simp only [List.length_range, decide_not, decide_eq_true_eq] at h4 h1
    have h5 : leafCnt (N + m + 3) σ p =
      (List.range (N + m + 3)).countP (fun v => decide (treeDeg σ p v = 1)) := rfl
    show N + m + 2 - k ≤ leafCnt (N + m + 3) σ p
    omega


theorem mlr_clauses (x : List SatSym) {u kr : List SatSym} {rs : List (List SatSym)}
    (h : clauses x = u :: kr :: rs) :
    clauses (mlT x) = List.replicate (u.length + rs.length + 2 - kr.length) zero ::
      mlG u.length rs := by
  unfold mlT; rw [h]
  apply Pnp.Karp.Clique.clauses_flatMap
  intro c hc
  have hrs : ∀ r ∈ rs, sep ∉ r := fun r hr =>
    Pnp.Karp.Clique.sep_not_mem_clauses x r (by rw [h]; simp [hr])
  simp only [mlG, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_map] at hc
  rcases hc with rfl | rfl | rfl | rfl | ⟨-, rfl⟩ | ⟨r, hr, rfl⟩
  · simp [List.mem_replicate]
  · simp
  · simp
  · simp
  · simp
  · simpa using hrs r hr

/-- **SET COVER ↔ MAXIMUM LEAF SPANNING TREE** for the reduction `mlT`. -/
theorem sc_iff_ml (x : List SatSym) : SCLang x ↔ MLLang (mlT x) := by
  by_cases hx : ∃ u kr rs, clauses x = u :: kr :: rs
  · obtain ⟨u, kr, rs, h⟩ := hx
    unfold MLLang; rw [mlr_clauses x h]
    simp only [List.length_replicate]
    constructor
    · rintro ⟨u', kr', rs', h', S, hS, hSm, hcov⟩
      rw [h] at h'
      simp only [List.cons.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact mlr_fwd u.length kr.length rs S hS hSm hcov
    · rintro ⟨σ, p, hperm, hpar, hK⟩
      obtain ⟨S, hS, hSm, hcov⟩ := mlr_bwd u.length kr.length rs hperm hpar hK
      exact ⟨u, kr, rs, h, S, hS, hSm, hcov⟩
  · have hT : mlT x = [] := by
      unfold mlT
      split
      · rename_i u kr rs h; exact absurd ⟨u, kr, rs, h⟩ hx
      · rfl
    rw [hT]
    constructor
    · rintro ⟨u, kr, rs, h, -⟩; exact absurd ⟨u, kr, rs, h⟩ hx
    · intro h; unfold MLLang at h; exact h.elim

end Pnp.Karp.MaxLeaf
