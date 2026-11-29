import Pnp.Karp.UFVS
import Pnp.Karp.DHamProg

/-!
# UNDIRECTED FEEDBACK VERTEX SET, the program output (part A)

The reduction program prints `ufp_T x` instead of `UFI x`: the header row is `zero ^ |kr|`, the
first `n` rows are printed in full length `n` (`pos`/`zero` by the entries of `rows`), and the
triangle row of `(i, j)` has `pos` at the columns `k` with `(k = i) xor (k = j)` when the entry
`(i, j)` is `pos` (and is empty otherwise).  Every entry is `pos` exactly when the corresponding
entry of `UFI x` is (`ufp_getD_iff`), so `UFLang (ufp_T x) ↔ UFLang (UFI x)` (`ufp_lang`).
-/

namespace Pnp.Karp.UFVS

open Pnp.CookLevin SatSym Pnp.Karp.HamComp Pnp.Karp.Clique Pnp.Karp.Ham

/-- An original row as printed. -/
def ufp_oRow (rows : List (List SatSym)) (n u : ℕ) : List SatSym :=
  (List.range n).map fun v => dp_sym (isPos (ent rows u v))

/-- A triangle row as printed. -/
def ufp_tRow (rows : List (List SatSym)) (n i j : ℕ) : List SatSym :=
  if isPos (ent rows i j) then
    (List.range n).map fun k => dp_sym (xor (decide (k = i)) (decide (k = j)))
  else []

/-- The printed matrix. -/
def ufp_M (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (ufp_oRow rows rows.length) ++
    (List.range (rows.length * rows.length)).map
      (fun p => ufp_tRow rows rows.length (p / rows.length) (p % rows.length))

/-- The printed word. -/
def ufp_T (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate kr.length zero ++ [sep]) ++ (ufp_M rows).flatMap (· ++ [sep])

theorem ufp_getD_eq (l : List SatSym) (b : ℕ) : l.getD b zero = (l[b]?).getD zero := by
  simp [List.getD_eq_getElem?_getD]

theorem ufp_isPos (s : SatSym) : isPos s = true ↔ s = pos := by cases s <;> simp [isPos]

theorem ufp_dp_sym (c : Bool) : dp_sym c = pos ↔ c = true := by cases c <;> simp [dp_sym]

theorem ufp_map_range (f : ℕ → SatSym) (n b : ℕ) :
    ((List.range n).map f).getD b zero = if b < n then f b else zero := by
  by_cases hb : b < n
  · rw [if_pos hb, List.getD_eq_getElem _ _ (by simpa using hb)]; simp
  · rw [if_neg hb, List.getD_eq_default _ _ (by simpa using hb)]

theorem ufp_map_rangeL (f : ℕ → List SatSym) (n a : ℕ) :
    ((List.range n).map f).getD a [] = if a < n then f a else [] := by
  by_cases ha : a < n
  · rw [if_pos ha, List.getD_eq_getElem _ _ (by simpa using ha)]; simp
  · rw [if_neg ha, List.getD_eq_default _ _ (by simpa using ha)]

theorem ufp_oRow_iff (rows : List (List SatSym)) (n u b : ℕ) :
    (ufp_oRow rows n u).getD b zero = pos ↔ b < n ∧ ent rows u b = pos := by
  rw [ufp_oRow, ufp_map_range]
  by_cases hb : b < n
  · simp [hb, ufp_dp_sym, ufp_isPos]
  · simp [hb]

theorem ufp_take_iff (r : List SatSym) (n b : ℕ) :
    (r.take n).getD b zero = pos ↔ b < n ∧ r.getD b zero = pos := by
  rw [ufp_getD_eq, ufp_getD_eq, List.getElem?_take]
  by_cases hb : b < n <;> simp [hb]

theorem ufp_tRow_iff (rows : List (List SatSym)) (n i j b : ℕ) :
    (ufp_tRow rows n i j).getD b zero = pos ↔
      (i ≠ j ∧ ent rows i j = pos) ∧ b < n ∧ (b = i ∨ b = j) := by
  unfold ufp_tRow
  by_cases he : isPos (ent rows i j) = true
  · rw [if_pos he, ufp_map_range]
    have he' := (ufp_isPos _).1 he
    by_cases hb : b < n
    · rw [if_pos hb, ufp_dp_sym]
      by_cases hi : b = i <;> by_cases hj : b = j
      · subst hi; subst hj; simp
      · subst hi; simp [hj, he', hb]
      · subst hj; simp [he', hb]; omega
      · simp [hi, hj]
    · simp [hb]
  · rw [if_neg he]
    have : ¬ ent rows i j = pos := fun h => he ((ufp_isPos _).2 h)
    simp [this]

theorem ufp_tRow_tri (rows : List (List SatSym)) (p b : ℕ) :
    (ufp_tRow rows rows.length (p / rows.length) (p % rows.length)).getD b zero = pos ↔
      (triRow rows p).getD b zero = pos := by
  rw [ufp_tRow_iff]
  unfold triRow
  split_ifs with h
  · rw [tRow, ufp_map_range]
    by_cases hb : b < rows.length
    · rw [if_pos hb]
      by_cases hc : b = p / rows.length ∨ b = p % rows.length
      · simp [hc, h, hb]
      · simp [hc]
    · simp [hb]
  · simp only [List.getD_nil]
    constructor
    · rintro ⟨h1, -⟩; exact absurd h1 h
    · intro h; cases h

theorem ufp_getD_append {A B : List (List SatSym)} (a : ℕ) :
    (A ++ B).getD a [] = if a < A.length then A.getD a [] else B.getD (a - A.length) [] := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

theorem ufp_getD_iff (rows : List (List SatSym)) (a b : ℕ) :
    ((ufp_M rows).getD a []).getD b zero = pos ↔ ((ufRows rows).getD a []).getD b zero = pos := by
  unfold ufp_M ufRows
  rw [ufp_getD_append, ufp_getD_append]
  simp only [List.length_map, List.length_range]
  split_ifs with ha
  · rw [ufp_map_rangeL, if_pos ha, ufp_oRow_iff,
      List.getD_eq_getElem (rows.map (·.take rows.length)) _ (by simpa using ha),
      List.getElem_map, ufp_take_iff, ent]
    simp [List.getD_eq_getElem?_getD, ha]
  · rw [ufp_map_rangeL, ufp_map_rangeL]
    split_ifs with hp
    · exact ufp_tRow_tri rows _ b
    · rfl

theorem ufp_adjM (rows : List (List SatSym)) : adjM (ufp_M rows) = adjM (ufRows rows) := by
  funext u v
  unfold adjM
  rw [ufp_getD_iff, ufp_getD_iff]

theorem ufp_sep_sym (c : Bool) : dp_sym c ≠ sep := by cases c <;> simp [dp_sym]

theorem ufp_sep_M (rows : List (List SatSym)) : ∀ c ∈ ufp_M rows, sep ∉ c := by
  intro c hc
  simp only [ufp_M, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨u, -, rfl⟩ | ⟨p, -, rfl⟩
  · simp [ufp_oRow, ufp_sep_sym]
  · unfold ufp_tRow; split_ifs <;> simp [ufp_sep_sym]

theorem ufp_sep_uf (rows : List (List SatSym)) (h : ∀ c ∈ rows, sep ∉ c) :
    ∀ c ∈ ufRows rows, sep ∉ c := by
  intro c hc
  simp only [ufRows, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨r, hr, rfl⟩ | ⟨p, -, rfl⟩
  · exact fun hs => h r hr (List.mem_of_mem_take hs)
  · unfold triRow; split_ifs
    · simp only [tRow, List.mem_map, List.mem_range, not_exists, not_and]
      intro k _; split_ifs <;> simp
    · simp

theorem ufp_length_M (rows : List (List SatSym)) :
    (ufp_M rows).length = (ufRows rows).length := by
  simp [ufp_M, ufRows]

/-- **The printed word is equivalent to the reduction instance.** -/
theorem ufp_lang (x : List SatSym) : UFLang (ufp_T x) ↔ UFLang (UFI x) := by
  unfold ufp_T UFI
  rcases hc : clauses x with _ | ⟨kr, rows⟩
  · exact Iff.rfl
  · have hrs : ∀ c ∈ rows, sep ∉ c := fun c h => sep_not_mem_clauses x c (by simp [hc, h])
    have hkr : sep ∉ kr := sep_not_mem_clauses x kr (by simp [hc])
    have e1 : clauses ((List.replicate kr.length zero ++ [sep]) ++
        (ufp_M rows).flatMap (· ++ [sep])) = List.replicate kr.length zero :: ufp_M rows := by
      have := clauses_flatMap (List.replicate kr.length zero :: ufp_M rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp
        · exact ufp_sep_M rows c h)
      simpa using this
    have e2 : clauses ((kr ++ [sep]) ++ (ufRows rows).flatMap (· ++ [sep])) =
        kr :: ufRows rows := by
      have := clauses_flatMap (kr :: ufRows rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact hkr
        · exact ufp_sep_uf rows hrs c h)
      simpa using this
    unfold UFLang
    rw [e1, e2]
    simp only [List.length_replicate, ufp_adjM, ufp_length_M]
