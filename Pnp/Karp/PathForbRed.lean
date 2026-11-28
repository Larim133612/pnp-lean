import Pnp.Karp.PathForb
import Pnp.Karp.CliqueRed

/-!
# PATH WITH FORBIDDEN PAIRS: correctness of the reduction from SAT

`sat_iff_pf`: `SATLang w ↔ PFLang (pfI w)`.
-/

namespace Pnp.Karp.PathForb

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

/-! ## List lemmas -/

theorem pfr_getD_append {α : Type*} (l₁ l₂ : List α) (j : ℕ) (d : α) :
    (l₁ ++ l₂).getD j d = if j < l₁.length then l₁.getD j d else l₂.getD (j - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

theorem pfr_getD_rep {α : Type*} (t j : ℕ) (d : α) : (List.replicate t d).getD j d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem pfr_len_fm {α : Type*} (p : ℕ) (f : ℕ → List α) (hf : ∀ m, (f m).length = p) :
    ∀ n, ((List.range n).flatMap f).length = n * p
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pfr_len_fm p f hf n]
    simp [hf, Nat.succ_mul]

theorem pfr_get_fm {α : Type*} (p : ℕ) (f : ℕ → List α) (hf : ∀ m, (f m).length = p) :
    ∀ n m k, m < n → k < p → ((List.range n).flatMap f)[m * p + k]? = (f m)[k]?
  | 0, _, _, hm, _ => by omega
  | n + 1, m, k, hm, hk => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge m n with h | h
    · have : m * p + p ≤ n * p := by
        have := Nat.mul_le_mul_right p (show m + 1 ≤ n by omega); rw [Nat.succ_mul] at this; exact this
      rw [List.getElem?_append_left (by rw [pfr_len_fm p f hf]; omega),
        pfr_get_fm p f hf n m k h hk]
    · have : m = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [pfr_len_fm p f hf]; omega), pfr_len_fm p f hf]
      simp

theorem pfr_getD_fm {α : Type*} (p : ℕ) (f : ℕ → List α) (hf : ∀ m, (f m).length = p)
    (n m k : ℕ) (hm : m < n) (hk : k < p) (d : α) :
    ((List.range n).flatMap f).getD (m * p + k) d = (f m).getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, pfr_get_fm p f hf n m k hm hk]

theorem pfr_getD_fm_ge {α : Type*} (p : ℕ) (f : ℕ → List α) (hf : ∀ m, (f m).length = p)
    (n i : ℕ) (hi : n * p ≤ i) (d : α) : ((List.range n).flatMap f).getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [pfr_len_fm p f hf]; omega)]
  rfl

theorem pfr_getD_mapr {α : Type*} (L j : ℕ) (g : ℕ → α) (hj : j < L) (d : α) :
    ((List.range L).map g).getD j d = g j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem pfr_getD_map_lt {α : Type*} (n j : ℕ) (g : ℕ → α) (hj : j < n) (d : α) :
    ((List.range n).map g).getD j d = g j := pfr_getD_mapr n j g hj d

/-- Division into blocks of `L`. -/
theorem pfr_split (L i : ℕ) (hL : 0 < L) : i = i / L * L + i % L ∧ i % L < L := by
  refine ⟨?_, Nat.mod_lt _ hL⟩
  have := Nat.div_add_mod i L
  rw [Nat.mul_comm] at this; omega

theorem pfr_lv_inj {M L k j k' j' : ℕ} (hj : j < L) (hj' : j' < L)
    (h : lv M L k j = lv M L k' j') : k = k' ∧ j = j' := by
  unfold lv at h
  rcases lt_trichotomy k k' with hk | hk | hk
  · have := Nat.mul_le_mul_right L (show k + 1 ≤ k' by omega)
    rw [Nat.succ_mul] at this; omega
  · subst hk; omega
  · have := Nat.mul_le_mul_right L (show k' + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this; omega

theorem pfr_lv_lt {M L k j : ℕ} (hk : k < M) (hj : j < L) : lv M L k j < M + 1 + M * L := by
  unfold lv
  have := Nat.mul_le_mul_right L (show k + 1 ≤ M by omega)
  rw [Nat.succ_mul] at this; omega

/-! ## Parameters -/

theorem pfr_L_pos (w : List SatSym) : 0 < NV w := Nat.succ_pos _

theorem pfr_clause_lt (w : List SatSym) {c : List SatSym} (hc : c ∈ clauses w) :
    c.length < NV w := by
  have h : List.Sublist (c ++ [sep]) (Pnp.Karp.Clique.trunc w) := by
    unfold Pnp.Karp.Clique.trunc
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
  have := h.length_le
  simp at this
  unfold NV; omega

theorem pfr_row_len (w : List SatSym) (k : ℕ) : ((clauses w).getD k []).length < NV w := by
  rcases Nat.lt_or_ge k (clauses w).length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]; exact pfr_clause_lt w (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ hk]; exact pfr_L_pos w

theorem pfr_isLit_zero : isLit zero = false := rfl

theorem pfr_sy_lt (w : List SatSym) {k j : ℕ} (h : isLit (sy w k j) = true) : j < NV w := by
  by_contra hj
  have hl := pfr_row_len w k
  have : sy w k j = zero := by
    unfold sy; rw [List.getD_eq_default _ _ (by omega)]
  rw [this] at h; exact absurd h (by decide)

/-! ## The rows -/

/-- The clause rows. -/
def pfr_A (w : List SatSym) : List (List SatSym) :=
  (List.range (mC w)).map fun k => cRow (mC w) (NV w) k ((clauses w).getD k [])

/-- The literal rows. -/
def pfr_B (w : List SatSym) : List (List SatSym) :=
  (List.range (mC w)).flatMap fun k => (List.range (NV w)).map fun j => lRow k (sy w k j)

/-- The forbidden-pair rows of the literal vertices. -/
def pfr_D (w : List SatSym) : List (List SatSym) :=
  (List.range (mC w)).flatMap fun k =>
    (List.range (NV w)).map fun j => fRow w (mC w) (NV w) j (sy w k j)

theorem pfr_rows_eq (w : List SatSym) :
    pfRows w = (pfr_A w ++ [[]] ++ pfr_B w) ++ (List.replicate (mC w + 1) [] ++ pfr_D w) := by
  simp only [pfRows, pfr_A, pfr_B, pfr_D, List.append_assoc]

theorem pfr_len_A (w : List SatSym) : (pfr_A w).length = mC w := by simp [pfr_A]

theorem pfr_len_B (w : List SatSym) : (pfr_B w).length = mC w * NV w :=
  pfr_len_fm _ _ (fun _ => by simp) _

theorem pfr_len_head (w : List SatSym) :
    (pfr_A w ++ [[]] ++ pfr_B w).length = mC w + 1 + mC w * NV w := by
  simp [pfr_len_A, pfr_len_B]; omega

theorem pfr_drop (w : List SatSym) :
    (pfRows w).drop (mC w + 1 + mC w * NV w) = List.replicate (mC w + 1) [] ++ pfr_D w := by
  rw [pfr_rows_eq, ← pfr_len_head w, List.drop_left]

theorem pfr_row_c (w : List SatSym) {k : ℕ} (hk : k < mC w) :
    (pfRows w).getD k [] = cRow (mC w) (NV w) k ((clauses w).getD k []) := by
  rw [pfr_rows_eq, pfr_getD_append, if_pos (by rw [pfr_len_head]; omega), pfr_getD_append,
    if_pos (by simp [pfr_len_A]; omega), pfr_getD_append, if_pos (by rw [pfr_len_A]; omega)]
  unfold pfr_A; rw [pfr_getD_map_lt _ _ _ hk]

theorem pfr_row_M (w : List SatSym) : (pfRows w).getD (mC w) [] = [] := by
  rw [pfr_rows_eq, pfr_getD_append, if_pos (by rw [pfr_len_head]; omega), pfr_getD_append,
    if_pos (by simp [pfr_len_A]), pfr_getD_append, if_neg (by rw [pfr_len_A]; omega),
    pfr_len_A]
  simp

theorem pfr_row_l (w : List SatSym) {k j : ℕ} (hk : k < mC w) (hj : j < NV w) :
    (pfRows w).getD (lv (mC w) (NV w) k j) [] = lRow k (sy w k j) := by
  have hlt := pfr_lv_lt (M := mC w) hk hj
  unfold lv at hlt ⊢
  rw [pfr_rows_eq, pfr_getD_append, if_pos (by rw [pfr_len_head]; omega), pfr_getD_append,
    if_neg (by simp [pfr_len_A] <;> omega), List.length_append, pfr_len_A]
  simp only [List.length_singleton]
  rw [show mC w + 1 + k * NV w + j - (mC w + 1) = k * NV w + j by omega]
  unfold pfr_B
  rw [pfr_getD_fm _ _ (fun _ => by simp) _ _ _ hk hj, pfr_getD_mapr _ _ _ hj]

theorem pfr_frow_lo (w : List SatSym) {u : ℕ} (hu : u ≤ mC w) :
    (List.replicate (mC w + 1) [] ++ pfr_D w).getD u [] = [] := by
  rw [pfr_getD_append, if_pos (by simp; omega), pfr_getD_rep]

theorem pfr_frow (w : List SatSym) {k j : ℕ} (hk : k < mC w) (hj : j < NV w) :
    (List.replicate (mC w + 1) [] ++ pfr_D w).getD (lv (mC w) (NV w) k j) [] =
      fRow w (mC w) (NV w) j (sy w k j) := by
  unfold lv
  rw [pfr_getD_append, if_neg (by simp; omega), List.length_replicate,
    show mC w + 1 + k * NV w + j - (mC w + 1) = k * NV w + j by omega]
  unfold pfr_D
  rw [pfr_getD_fm _ _ (fun _ => by simp) _ _ _ hk hj, pfr_getD_mapr _ _ _ hj]

/-! ## Entries of the rows -/

theorem pfr_getD_map_zero (c : List SatSym) (g : SatSym → SatSym) (hg : g zero = zero) (i : ℕ) :
    (c.map g).getD i zero = g (c.getD i zero) := by
  have := List.getD_map (l := c) (n := i) (d := zero) g
  rw [hg] at this; exact this

theorem pfr_cRow_ent (M L k : ℕ) (c : List SatSym) (v : ℕ) :
    (cRow M L k c).getD v zero = pos ↔
      M + 1 + k * L ≤ v ∧ isLit (c.getD (v - (M + 1 + k * L)) zero) = true := by
  unfold cRow
  rw [pfr_getD_append, List.length_replicate]
  split_ifs with h
  · rw [pfr_getD_rep]; simp; omega
  · rw [pfr_getD_map_zero _ _ (by rfl)]
    cases hl : isLit (c.getD (v - (M + 1 + k * L)) zero) <;> simp <;> omega

theorem pfr_lRow_ent (k : ℕ) (s : SatSym) (v : ℕ) :
    (lRow k s).getD v zero = pos ↔ isLit s = true ∧ v = k + 1 := by
  unfold lRow
  split_ifs with h
  · rw [pfr_getD_append, List.length_replicate]
    split_ifs with h2
    · rw [pfr_getD_rep]; simp; omega
    · rcases Nat.lt_or_ge (v - (k + 1)) 1 with h' | h'
      · rw [show v - (k + 1) = 0 by omega]; simp [h]; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h')]; simp; omega
  · simp [h]

theorem pfr_fRow_ent (w : List SatSym) (M L j : ℕ) (hL : 0 < L) (s : SatSym) (v : ℕ) :
    (fRow w M L j s).getD v zero = pos ↔
      s = pos ∧ ∃ k' < M, ∃ j' < L, v = M + 1 + k' * L + j' ∧ j' = j ∧ sy w k' j = neg := by
  unfold fRow
  split_ifs with hs
  · simp only [hs, true_and]
    rw [pfr_getD_append, List.length_replicate]
    split_ifs with h
    · rw [pfr_getD_rep]; simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro _ _ _ _ hv; omega
    · obtain ⟨he, hm⟩ := pfr_split L (v - (M + 1)) hL
      rcases Nat.lt_or_ge ((v - (M + 1)) / L) M with hq | hq
      · rw [he, pfr_getD_fm _ _ (fun _ => by simp) _ _ _ hq hm, pfr_getD_mapr _ _ _ hm]
        constructor
        · intro h'
          split_ifs at h' with h3
          · exact ⟨_, hq, _, hm, by omega, h3.1, h3.1 ▸ h3.2⟩
        · rintro ⟨k', hk', j', hj', hv, rfl, hneg⟩
          have := pfr_lv_inj (M := M) (L := L) (k := k') (j := j') (k' := (v - (M + 1)) / L)
            (j' := (v - (M + 1)) % L) hj' hm (by unfold lv; omega)
          obtain ⟨rfl, rfl⟩ := this
          simp [hneg]
      · rw [pfr_getD_fm_ge L _ (fun _ => by simp) M _ (by
          have := Nat.mul_le_mul_right L hq
          have := he; omega)]
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro k' hk' j' hj' hv
        have h1 := Nat.mul_le_mul_right L (show k' + 1 ≤ M by omega)
        rw [Nat.succ_mul] at h1
        have h2 := Nat.mul_le_mul_right L hq
        omega
  · simp [hs, List.getD_eq_getElem?_getD]

/-! ## Arcs and pairs of the instance -/

section
variable (w : List SatSym)

theorem pfr_out_c {k v : ℕ} (hk : k ≤ mC w) (h : entR (pfRows w) k v = pos) :
    k < mC w ∧ ∃ j < NV w, v = lv (mC w) (NV w) k j ∧ isLit (sy w k j) = true := by
  unfold entR at h
  rcases Nat.lt_or_ge k (mC w) with hk' | hk'
  · rw [pfr_row_c w hk', pfr_cRow_ent] at h
    obtain ⟨h1, h2⟩ := h
    have := pfr_sy_lt w (k := k) h2
    exact ⟨hk', _, this, by unfold lv; omega, h2⟩
  · rw [show k = mC w by omega, pfr_row_M] at h; simp at h

theorem pfr_in_c {k j : ℕ} (hk : k < mC w) (h : isLit (sy w k j) = true) :
    entR (pfRows w) k (lv (mC w) (NV w) k j) = pos := by
  unfold entR
  rw [pfr_row_c w hk, pfr_cRow_ent]
  unfold lv
  refine ⟨by omega, ?_⟩
  rw [show mC w + 1 + k * NV w + j - (mC w + 1 + k * NV w) = j by omega]; exact h

theorem pfr_out_l {k j v : ℕ} (hk : k < mC w) (hj : j < NV w) :
    entR (pfRows w) (lv (mC w) (NV w) k j) v = pos ↔ isLit (sy w k j) = true ∧ v = k + 1 := by
  unfold entR; rw [pfr_row_l w hk hj, pfr_lRow_ent]

theorem pfr_F_c {u v : ℕ} (hu : u ≤ mC w) :
    entR ((pfRows w).drop (mC w + 1 + mC w * NV w)) u v ≠ pos := by
  unfold entR; rw [pfr_drop, pfr_frow_lo w hu]; simp

theorem pfr_F_l {k j v : ℕ} (hk : k < mC w) (hj : j < NV w) :
    entR ((pfRows w).drop (mC w + 1 + mC w * NV w)) (lv (mC w) (NV w) k j) v = pos ↔
      sy w k j = pos ∧ ∃ k' < mC w, v = lv (mC w) (NV w) k' j ∧ sy w k' j = neg := by
  unfold entR; rw [pfr_drop, pfr_frow w hk hj, pfr_fRow_ent w _ _ _ (pfr_L_pos w)]
  constructor
  · rintro ⟨h1, k', hk', j', _, hv, rfl, hn⟩; exact ⟨h1, k', hk', hv, hn⟩
  · rintro ⟨h1, k', hk', hv, hn⟩; exact ⟨h1, k', hk', j, hj, hv, rfl, hn⟩

end

/-! ## Rows of the instance word -/

theorem pfr_sep_rows (w : List SatSym) : ∀ r ∈ pfRows w, sep ∉ r := by
  intro r hr
  simp only [pfRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_singleton, List.mem_replicate] at hr
  rcases hr with (((⟨k, _, rfl⟩ | rfl) | ⟨k, _, j, _, rfl⟩) | ⟨_, rfl⟩) | ⟨k, _, j, _, rfl⟩
  · simp only [cRow, List.mem_append, List.mem_replicate, List.mem_map, not_or]
    refine ⟨by simp, ?_⟩
    rintro ⟨s, _, h⟩; split_ifs at h
  · simp
  · unfold lRow; split_ifs <;> simp [List.mem_replicate]
  · simp
  · unfold fRow; split_ifs
    · simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_map, not_or]
      refine ⟨by simp, ?_⟩
      rintro ⟨_, _, _, _, h⟩; split_ifs at h
    · simp

theorem pfr_clauses (w : List SatSym) :
    clauses (pfI w) = List.replicate (mC w + 1 + mC w * NV w) zero :: [] ::
      List.replicate (mC w) zero :: pfRows w := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | hc
  · simp [List.mem_replicate]
  · simp
  · simp [List.mem_replicate]
  · exact pfr_sep_rows w c hc

/-! ## The two directions -/

theorem pfr_fwd (w : List SatSym) (a : ℕ → Bool) (ha : ∀ c ∈ clauses w, ClauseSat a c) :
    PFLang (pfI w) := by
  set M := mC w with hM
  set L := NV w with hL
  have hex : ∀ k, ∃ j, k < M → litTrue a j (sy w k j) := by
    intro k
    by_cases hk : k < M
    · have hc : (clauses w).getD k [] ∈ clauses w := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
      obtain ⟨j, _, hl⟩ := ha _ hc
      exact ⟨j, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose jj hjj using hex
  have hlit : ∀ k < M, isLit (sy w k (jj k)) = true := fun k hk => by
    have := hjj k hk
    revert this; cases sy w k (jj k) <;> simp [litTrue, isLit]
  have hjL : ∀ k < M, jj k < L := fun k hk => pfr_sy_lt w (hlit k hk)
  let f : ℕ → ℕ := fun i => if i % 2 = 0 then i / 2 else lv M L (i / 2) (jj (i / 2))
  have hf0 : ∀ i, i % 2 = 0 → f i = i / 2 := fun i h => by simp [f, h]
  have hf1 : ∀ i, i % 2 = 1 → f i = lv M L (i / 2) (jj (i / 2)) := fun i h => by simp [f, h]
  let σ := (List.range (2 * M + 1)).map f
  have hlen : σ.length = 2 * M + 1 := by simp [σ]
  have hget : ∀ i < 2 * M + 1, σ.getD i 0 = f i := fun i hi => pfr_getD_map_lt _ _ _ hi 0
  unfold PFLang
  refine ⟨_, _, _, _, pfr_clauses w, σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_range (by omega)]
    simp [hf0 0 rfl]
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [σ, List.getElem?_map, Nat.add_sub_cancel, List.getElem?_range (show 2 * M < 2 * M + 1 by omega),
      Option.map_some]
    rw [hf0 _ (by omega)]; simp [M]
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    rw [List.mem_range] at hi
    simp only [List.length_replicate]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [hf0 i h]; omega
    · rw [hf1 i h]; exact pfr_lv_lt (by omega) (hjL _ (by omega))
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
    rw [List.mem_range] at hx hy
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one y with h' | h'
    · rw [hf0 x h, hf0 y h'] at hxy; omega
    · rw [hf0 x h, hf1 y h'] at hxy; unfold lv at hxy; omega
    · rw [hf1 x h, hf0 y h'] at hxy; unfold lv at hxy; omega
    · rw [hf1 x h, hf1 y h'] at hxy
      have := (pfr_lv_inj (hjL _ (by omega)) (hjL _ (by omega)) hxy).1; omega
  · intro i hi
    rw [hlen] at hi
    rw [hget i (by omega), hget (i + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [hf0 i h, hf1 (i + 1) (by omega), show (i + 1) / 2 = i / 2 by omega]
      exact pfr_in_c w (by omega) (hlit _ (by omega))
    · rw [hf1 i h, hf0 (i + 1) (by omega)]
      exact (pfr_out_l w (by omega) (hjL _ (by omega))).2 ⟨hlit _ (by omega), by omega⟩
  · simp only [List.length_replicate]
    have key : ∀ i i', i < 2 * M + 1 → i' < 2 * M + 1 →
        entR ((pfRows w).drop (M + 1 + M * L)) (f i) (f i') ≠ pos := by
      intro i i' hi hi' hp
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hf0 i h] at hp; exact pfr_F_c w (by omega) hp
      · rw [hf1 i h, pfr_F_l w (by omega) (hjL _ (by omega))] at hp
        obtain ⟨hp1, k', hk', hv, hn⟩ := hp
        have e1 := hjj _ (show i / 2 < M by omega)
        rw [hp1] at e1
        rcases Nat.mod_two_eq_zero_or_one i' with h' | h'
        · rw [hf0 i' h'] at hv; unfold lv at hv; omega
        · rw [hf1 i' h'] at hv
          obtain ⟨rfl, he⟩ := pfr_lv_inj (hjL _ (by omega)) (hjL _ (by omega)) hv
          have e2 := hjj _ hk'
          rw [he, hn] at e2
          simp only [litTrue] at e1 e2
          rw [e1] at e2; exact absurd e2 (by decide)
    intro i j hij hj
    rw [hlen] at hj
    rw [hget i (by omega), hget j hj]
    exact ⟨key i j (by omega) hj, key j i hj (by omega)⟩

theorem pfr_bwd (w : List SatSym) (h : PFLang (pfI w)) :
    ∃ a : ℕ → Bool, ∀ c ∈ clauses w, ClauseSat a c := by
  obtain ⟨hr, sr, tr, rest, hcl, σ, hhd, hlast, hlt, _, harc, hforb⟩ := h
  rw [pfr_clauses] at hcl
  simp only [List.cons.injEq] at hcl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcl
  simp only [List.length_replicate, List.length_nil] at hhd hlast hlt hforb
  set M := mC w with hM
  set L := NV w with hL
  have hne : σ ≠ [] := by rintro rfl; simp at hhd
  have hpos : 0 < σ.length := List.length_pos_iff.2 hne
  have h0 : σ.getD 0 0 = 0 := by
    rw [List.head?_eq_getElem?] at hhd; rw [List.getD_eq_getElem?_getD, hhd]; rfl
  have hl : σ.getD (σ.length - 1) 0 = M := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [List.getD_eq_getElem?_getD, hlast]; rfl
  -- the path alternates
  have ind : ∀ m, (2 * m < σ.length → σ.getD (2 * m) 0 = m ∧ m ≤ M) ∧
      (2 * m + 1 < σ.length → m < M ∧ ∃ j < L, σ.getD (2 * m + 1) 0 = lv M L m j ∧
        isLit (sy w m j) = true) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => ⟨h0, by omega⟩, fun h1 => ?_⟩
      have := harc 0 h1
      rw [h0] at this
      simpa using pfr_out_c w (by omega) this
    | succ m ih =>
      have ev : 2 * (m + 1) < σ.length → σ.getD (2 * (m + 1)) 0 = m + 1 ∧ m + 1 ≤ M := by
        intro h2
        obtain ⟨hm, j, hj, he, _⟩ := ih.2 (by omega)
        have := harc (2 * m + 1) (by omega)
        rw [he, pfr_out_l w hm hj, show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at this
        exact ⟨this.2, by omega⟩
      refine ⟨ev, fun h1 => ?_⟩
      obtain ⟨he, hm⟩ := ev (by omega)
      have := harc (2 * (m + 1)) (by omega)
      rw [he] at this
      exact pfr_out_c w hm this
  -- the length is `2M + 1`
  have hlen : σ.length = 2 * M + 1 := by
    rcases Nat.mod_two_eq_zero_or_one (σ.length - 1) with h | h
    · obtain ⟨he, _⟩ := (ind ((σ.length - 1) / 2)).1 (by omega)
      rw [show 2 * ((σ.length - 1) / 2) = σ.length - 1 by omega, hl] at he
      omega
    · obtain ⟨_, j, _, he, _⟩ := (ind ((σ.length - 1) / 2)).2 (by omega)
      rw [show 2 * ((σ.length - 1) / 2) + 1 = σ.length - 1 by omega, hl] at he
      unfold lv at he; omega
  have hex : ∀ k, ∃ j, k < M → j < L ∧ σ.getD (2 * k + 1) 0 = lv M L k j ∧
      isLit (sy w k j) = true := by
    intro k
    by_cases hk : k < M
    · obtain ⟨_, j, hj, he, hi⟩ := (ind k).2 (by omega)
      exact ⟨j, fun _ => ⟨hj, he, hi⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose jj hjj using hex
  -- no forbidden pair between two literal positions
  have hnp : ∀ k k', k < M → k' < M → sy w k (jj k) = pos → jj k' = jj k →
      sy w k' (jj k) ≠ neg := by
    intro k k' hk hk' hp heq hn
    have hne : k ≠ k' := by rintro rfl; rw [hp] at hn; exact absurd hn (by decide)
    obtain ⟨hj, he, _⟩ := hjj k hk
    obtain ⟨_, he', _⟩ := hjj k' hk'
    have hF : entR ((pfRows w).drop (M + 1 + M * L)) (σ.getD (2 * k + 1) 0) (σ.getD (2 * k' + 1) 0) = pos := by
      rw [he, he', heq]
      exact (pfr_F_l w hk hj).2 ⟨hp, k', hk', rfl, hn⟩
    rcases Nat.lt_or_ge k k' with hlt' | hge
    · exact (hforb (2 * k + 1) (2 * k' + 1) (by omega) (by omega)).1 hF
    · exact (hforb (2 * k' + 1) (2 * k + 1) (by omega) (by omega)).2 hF
  refine ⟨fun x => decide (∃ k < M, jj k = x ∧ sy w k x = pos), fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨hj, _, hi⟩ := hjj k hk
  have hcm : (clauses w)[k] = (clauses w).getD k [] := (List.getD_eq_getElem _ _ hk).symm
  refine ⟨jj k, ?_, ?_⟩
  · by_contra hge
    have : sy w k (jj k) = zero := by
      unfold sy; rw [List.getD_eq_default _ _ (by rw [← hcm]; omega)]
    rw [this] at hi; exact absurd hi (by decide)
  · rw [hcm]
    change litTrue _ _ (sy w k (jj k))
    revert hi
    cases hs : sy w k (jj k) <;> simp only [isLit, litTrue] <;> intro hi
    · exact decide_eq_true ⟨k, hk, rfl, hs⟩
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro k' hk' heq hp
      exact hnp k' k hk' hk (by rw [heq]; exact hp) heq.symm (by rw [heq]; exact hs)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

theorem sat_iff_pf (w : List SatSym) : SATLang w ↔ PFLang (pfI w) := by
  rw [clauses_sat_iff]
  exact ⟨fun ⟨a, ha⟩ => pfr_fwd w a ha, pfr_bwd w⟩

end Pnp.Karp.PathForb
