import Pnp.Karp.Sat3Occ
import Pnp.Karp.Clique

/-!
# 3-SAT ≤ 3-SAT with ≤ 3 occurrences: list tools, row entries, clause shapes

Generic counting lemmas (`s3r_len_filter_le`), the entries of `origRow`/`chainRow`,
`clauses (S3OI w) = s3oRows w`, and the literal counts of the rows.
-/

namespace Pnp.Karp.Sat3Occ

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-! ## Generic list tools -/

theorem s3r_filter_map_len {α β : Type*} (L : List α) (f : α → β) (p : β → Bool) :
    ((L.map f).filter p).length = (L.filter (p ∘ f)).length := by
  rw [List.filter_map, List.length_map]

/-- Counting by an injective key into a list `S`. -/
theorem s3r_len_filter_le {α β γ : Type*} (L : List α) (f : α → β) (p : β → Bool)
    (g : α → γ) (hg : (L.map g).Nodup) (S : List γ)
    (h : ∀ x ∈ L, p (f x) = true → g x ∈ S) : ((L.map f).filter p).length ≤ S.length := by
  rw [s3r_filter_map_len, ← List.length_map (f := g)]
  refine (List.Nodup.subperm ?_ ?_).length_le
  · exact hg.sublist ((List.filter_sublist).map g)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_filter] at hx
    exact h x hx.1 hx.2

theorem s3r_getD_map_range {β : Type*} (n a : ℕ) (f : ℕ → β) (d : β) :
    ((List.range n).map f).getD a d = if a < n then f a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem s3r_map_getD (c : List SatSym) : (List.range c.length).map (c.getD · zero) = c := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem s3r_getD_mem (c : List SatSym) (i : ℕ) : c.getD i zero ∈ c ∨ c.getD i zero = zero := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < c.length
  · left; rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  · right; rw [List.getElem?_eq_none (by omega)]; rfl

theorem s3r_getD_ge (c : List SatSym) (i : ℕ) (h : c.length ≤ i) : c.getD i zero = zero :=
  List.getD_eq_default _ _ h

/-! ## Shape facts -/

theorem s3r_len_le (w c : List SatSym) (hc : c ∈ clauses w) : c.length ≤ w.length := by
  refine le_trans ?_ (Pnp.Karp.Clique.length_trunc_le w)
  unfold Pnp.Karp.Clique.trunc
  generalize clauses w = cs at hc ⊢
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [List.mem_cons] at hc
    simp only [List.flatMap_cons, List.length_append, List.length_singleton]
    rcases hc with rfl | h
    · omega
    · have := ih h; omega

theorem s3r_succ_mod (L j : ℕ) (hj : j ≤ L) :
    (j + 1) % (L + 1) = if j = L then 0 else j + 1 := by
  split_ifs with h
  · subst h; exact Nat.mod_self _
  · exact Nat.mod_eq_of_lt (by omega)

theorem s3r_mod_div (P v j : ℕ) (hj : j < P) : (v * P + j) % P = j ∧ (v * P + j) / P = v := by
  have hP : 0 < P := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem s3r_lt_LP (L v j : ℕ) (hv : v < L) (hj : j ≤ L) : v * (L + 1) + j < L * (L + 1) := by
  have : (v + 1) * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ hv
  rw [Nat.succ_mul] at this; omega

theorem s3r_decomp (P a : ℕ) (_hP : 0 < P) : a = a / P * P + a % P := by
  have := Nat.div_add_mod a P; rw [Nat.mul_comm] at this; omega

/-! ## Entries -/

theorem s3r_origRow_getD (L j a : ℕ) (c : List SatSym) :
    (origRow L j c).getD a zero =
      if a < L * (L + 1) then (if a % (L + 1) = j then c.getD (a / (L + 1)) zero else zero)
      else zero :=
  s3r_getD_map_range _ _ _ _

theorem s3r_chainRow_getD (L v j a : ℕ) :
    (chainRow L v j).getD a zero =
      if a < L * (L + 1) then
        (if a = v * (L + 1) + j then neg
          else if a = v * (L + 1) + (j + 1) % (L + 1) then pos else zero)
      else zero :=
  s3r_getD_map_range _ _ _ _

theorem s3r_mem_zipIdx {l : List (List SatSym)} {x : List SatSym × ℕ} (h : x ∈ l.zipIdx) :
    x.1 ∈ l ∧ x.2 < l.length := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  exact ⟨List.mem_of_getElem? h, (List.getElem?_eq_some_iff.1 h).1⟩

theorem s3r_zipIdx_of_mem {l : List (List SatSym)} {c : List SatSym} (h : c ∈ l) :
    ∃ j, (c, j) ∈ l.zipIdx := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨j, List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)⟩

theorem s3r_mem_rows (w r : List SatSym) :
    r ∈ s3oRows w ↔ (∃ x ∈ (clauses w).zipIdx, r = origRow w.length x.2 x.1) ∨
      ∃ v < w.length, ∃ j ≤ w.length, r = chainRow w.length v j := by
  unfold s3oRows chainRows
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨v, hv, j, hj, rfl⟩)
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨v, hv, j, by omega, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨v, hv, j, hj, rfl⟩)
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨v, hv, j, by omega, rfl⟩

theorem s3r_sep_not_mem (w r : List SatSym) (hr : r ∈ s3oRows w) : sep ∉ r := by
  rcases (s3r_mem_rows w r).1 hr with ⟨x, hx, rfl⟩ | ⟨v, -, j, -, rfl⟩
  · intro h
    obtain ⟨a, -, ha⟩ := List.mem_map.1 h
    split_ifs at ha
    · rcases s3r_getD_mem x.1 (a / (w.length + 1)) with h1 | h1
      · rw [ha] at h1
        exact Pnp.Karp.Clique.sep_not_mem_clauses w _ (s3r_mem_zipIdx hx).1 h1
      · rw [ha] at h1; cases h1
  · intro h
    obtain ⟨a, -, ha⟩ := List.mem_map.1 h
    split_ifs at ha

theorem s3r_clauses (w : List SatSym) : clauses (S3OI w) = s3oRows w :=
  clauses_flatMap _ (s3r_sep_not_mem w)

/-! ## Literal counts of the rows -/

theorem s3r_count_c (c : List SatSym) :
    (c.filter (· ≠ zero)).length =
      ((List.range c.length).filter (fun v => decide (c.getD v zero ≠ zero))).length := by
  conv_lhs => rw [← s3r_map_getD c]
  rw [s3r_filter_map_len]; rfl

theorem s3r_origRow_count (L j : ℕ) (c : List SatSym) (hc : c.length ≤ L) (hj : j ≤ L) :
    ((origRow L j c).filter (· ≠ zero)).length = (c.filter (· ≠ zero)).length := by
  have hP : 0 < L + 1 := by omega
  apply le_antisymm
  · rw [s3r_count_c c, ← List.length_map (f := fun v => v * (L + 1) + j)]
    unfold origRow
    refine s3r_len_filter_le _ _ _ id ?_ _ ?_
    · simpa using List.nodup_range
    intro a ha hne
    simp only [decide_eq_true_eq] at hne
    simp only [id, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    split_ifs at hne with h
    · refine ⟨a / (L + 1), ⟨?_, hne⟩, ?_⟩
      · by_contra hl; exact hne (s3r_getD_ge _ _ (by omega))
      · rw [← h]; exact (s3r_decomp _ a hP).symm
    · exact absurd rfl hne
  · rw [s3r_count_c c, s3r_count_c (origRow L j c), ← List.map_id (List.range c.length)]
    have hlen : (origRow L j c).length = L * (L + 1) := by simp [origRow]
    rw [hlen]
    refine s3r_len_filter_le _ _ _ (fun v => v * (L + 1) + j) ?_ _ ?_
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro x _ y _ hxy
      have := (s3r_mod_div (L + 1) x j (by omega)).2
      rw [hxy, (s3r_mod_div (L + 1) y j (by omega)).2] at this
      exact this.symm
    · intro v hv hne
      rw [List.mem_range] at hv
      simp only [id, decide_eq_true_eq] at hne
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      have hlt := s3r_lt_LP L v j (by omega) hj
      obtain ⟨h1, h2⟩ := s3r_mod_div (L + 1) v j (by omega)
      refine ⟨hlt, ?_⟩
      rw [s3r_origRow_getD, if_pos hlt, if_pos h1, h2]
      exact hne

theorem s3r_chainRow_count (L v j : ℕ) :
    ((chainRow L v j).filter (· ≠ zero)).length ≤ 2 := by
  unfold chainRow
  refine s3r_len_filter_le _ _ _ id ?_
    [v * (L + 1) + j, v * (L + 1) + (j + 1) % (L + 1)] ?_
  · simpa using List.nodup_range
  intro a _ hne
  simp only [id, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs at hne with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hne

theorem s3r_is3_iff (w : List SatSym) : Is3 (S3OI w) ↔ Is3 w := by
  unfold Is3
  rw [s3r_clauses]
  constructor
  · intro h c hc
    obtain ⟨j, hj⟩ := s3r_zipIdx_of_mem hc
    have hjl := (s3r_mem_zipIdx hj).2
    have := h _ ((s3r_mem_rows w _).2 (Or.inl ⟨_, hj, rfl⟩))
    rwa [s3r_origRow_count _ _ _ (s3r_len_le w c hc)
      (by have := Pnp.Karp.Clique.length_clauses_le w; simp only at hjl; omega)] at this
  · intro h r hr
    rcases (s3r_mem_rows w r).1 hr with ⟨x, hx, rfl⟩ | ⟨v, -, j, -, rfl⟩
    · obtain ⟨h1, h2⟩ := s3r_mem_zipIdx hx
      rw [s3r_origRow_count _ _ _ (s3r_len_le w _ h1)
        (by have := Pnp.Karp.Clique.length_clauses_le w; omega)]
      exact h _ h1
    · exact (s3r_chainRow_count _ _ _).trans (by omega)

end Pnp.Karp.Sat3Occ
