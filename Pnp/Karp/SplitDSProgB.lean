import Pnp.Karp.SplitDSProgA

/-!
# Split DOMINATING SET, the reduction program (part B): the printed word

The program prints, for `clauses w = kr :: rows` (`n = |rows|`), the rows
`zero ^ (|kr| + 1)`; `pos ^ u` for `u ≤ n` (the clique on `[0, n]`, lower triangle); the pair rows
`sdp_P rows p` (`pos` at `p / n`, `p % n` iff `tE rows p`, `pos` at `n` otherwise); the row
`zero ^ n ++ [pos]` of `z'`.  Its adjacency `dAdj` is that of `SDI w` (`sdp_dAdj`), hence the
printed word is in `SDSLang` iff `SDI w` is (`sdp_lang`).  For `clauses w = []` the program
prints `[sep, sep, pos, sep]` (bound `0`, two vertices), a no-instance as `SDI w = []`.
-/

namespace Pnp.Karp.SplitDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap Pnp.Karp.TFIS Pnp.Karp.DomSet

/-- The printed row of the pair vertex `n + 1 + p` (without the separator). -/
def sdp_P (rows : List (List SatSym)) (p : ℕ) : List SatSym :=
  pkp_xr rows.length
      (if tfp_e rows (p / rows.length) (p % rows.length) then dp_oh (p / rows.length) else [])
      (if tfp_e rows (p / rows.length) (p % rows.length) then dp_oh (p % rows.length) else []) ++
    [if tfp_e rows (p / rows.length) (p % rows.length) then zero else pos]

theorem sdp_item_eq (rows : List (List SatSym)) (p : ℕ) :
    sdp_item rows rows.length (p / rows.length) (p % rows.length) = sdp_P rows p ++ [sep] := by
  simp [sdp_item, sdp_P]

/-- The printed rows after the bound row. -/
def sdp_M (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range (rows.length + 1)).map (fun u => List.replicate u pos) ++
    (List.range (rows.length * rows.length)).map (sdp_P rows) ++
    [List.replicate rows.length zero ++ [pos]]

/-- The printed word of the rows. -/
def sdp_W : List (List SatSym) → List SatSym
  | [] => [sep] ++ (sdp_M []).flatMap (· ++ [sep])
  | kr :: rows => (List.replicate (kr.length + 1) zero ++ [sep]) ++
      (sdp_M rows).flatMap (· ++ [sep])

/-! ## Entries -/

theorem sdp_getD_app (l l' : List SatSym) (b : ℕ) :
    (l ++ l').getD b zero = if b < l.length then l.getD b zero else l'.getD (b - l.length) zero := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

theorem sdp_P_iff (rows : List (List SatSym)) (p b : ℕ) :
    (sdp_P rows p).getD b zero = pos ↔
      (b < rows.length ∧ tE rows p ∧ (b = p / rows.length ∨ b = p % rows.length)) ∨
      (b = rows.length ∧ ¬ tE rows p) := by
  unfold sdp_P
  rw [sdp_getD_app, pkp_xr_eq]
  simp only [List.length_map, List.length_range, tfp_e_iff]
  by_cases hb : b < rows.length
  · rw [if_pos hb, UFVS.ufp_map_range, if_pos hb]
    by_cases ht : tE rows p
    · simp [ht, UFVS.ufp_oh_get, dp_sym]
      constructor <;> intro h <;> omega
    · simp [ht, dp_sym]; omega
  · rw [if_neg hb]
    by_cases hb' : b = rows.length
    · subst hb'; by_cases ht : tE rows p <;> simp [ht]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp; omega

theorem sdp_rep_iff (u b : ℕ) : (List.replicate u pos).getD b zero = pos ↔ b < u := by
  by_cases hb : b < u
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hb)]; simp [hb]
  · rw [List.getD_eq_default _ _ (by simpa using hb)]; simp [hb]

theorem sdp_zp_iff (n b : ℕ) : (List.replicate n zero ++ [pos]).getD b zero = pos ↔ b = n := by
  rw [sdp_getD_app]
  simp only [List.length_replicate]
  by_cases hb : b < n
  · rw [if_pos hb, List.getD_eq_getElem _ _ (by simpa using hb)]; simp; omega
  · rw [if_neg hb]
    by_cases hb' : b = n
    · subst hb'; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp; omega

theorem sdp_M_iff (rows : List (List SatSym)) (a b : ℕ) :
    ((sdp_M rows).getD a []).getD b zero = pos ↔
      (a ≤ rows.length ∧ b < a) ∨
      (rows.length + 1 ≤ a ∧ a < rows.length + 1 + rows.length * rows.length ∧
        ((b < rows.length ∧ tE rows (a - (rows.length + 1)) ∧
          (b = (a - (rows.length + 1)) / rows.length ∨ b = (a - (rows.length + 1)) % rows.length)) ∨
        (b = rows.length ∧ ¬ tE rows (a - (rows.length + 1))))) ∨
      (a = rows.length + 1 + rows.length * rows.length ∧ b = rows.length) := by
  unfold sdp_M
  rw [UFVS.ufp_getD_append, UFVS.ufp_getD_append]
  simp only [List.length_append, List.length_map, List.length_range]
  by_cases h1 : a < rows.length + 1
  · rw [if_pos (by omega), if_pos h1, UFVS.ufp_map_rangeL, if_pos h1, sdp_rep_iff]
    constructor
    · intro h; left; exact ⟨by omega, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · omega
      · omega
  · rw [if_neg h1]
    by_cases h2 : a < rows.length + 1 + rows.length * rows.length
    · rw [if_pos h2, UFVS.ufp_map_rangeL, if_pos (by omega), sdp_P_iff]
      constructor
      · intro h; right; left; exact ⟨by omega, h2, by
          rw [show a - (rows.length + 1) = a - (rows.length + 1) from rfl]; exact h⟩
      · rintro (⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
        · omega
        · exact h
        · omega
    · rw [if_neg h2]
      by_cases h3 : a = rows.length + 1 + rows.length * rows.length
      · rw [show a - (rows.length + 1 + rows.length * rows.length) = 0 by omega]
        simp only [List.getD_cons_zero, sdp_zp_iff]
        constructor
        · intro h; right; right; exact ⟨h3, h⟩
        · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩)
          · omega
          · omega
          · exact h
      · rw [List.getD_eq_default (l := [List.replicate rows.length zero ++ [pos]]) _
          (by simp only [List.length_singleton]; omega)]
        constructor
        · intro h; simp at h
        · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩) <;> omega

theorem sdp_SDI_iff (rows : List (List SatSym)) (a b : ℕ) :
    ((((List.range rows.length).map (sdRow rows.length) ++ [sdZ rows] ++
        (List.range (rows.length * rows.length)).map (sdP rows) ++ [[]])).getD a []).getD b zero
        = pos ↔
      (a < rows.length ∧ b ≤ rows.length ∧ b ≠ a) ∨
      (a = rows.length ∧ (b = rows.length + 1 + rows.length * rows.length ∨
        (rows.length + 1 ≤ b ∧ b < rows.length + 1 + rows.length * rows.length ∧
          ¬ tE rows (b - (rows.length + 1))))) ∨
      (rows.length + 1 ≤ a ∧ a < rows.length + 1 + rows.length * rows.length ∧
        b < rows.length ∧ tE rows (a - (rows.length + 1)) ∧
          (b = (a - (rows.length + 1)) / rows.length ∨
            b = (a - (rows.length + 1)) % rows.length)) := by
  rw [UFVS.ufp_getD_append, UFVS.ufp_getD_append, UFVS.ufp_getD_append]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  by_cases h1 : a < rows.length
  · rw [if_pos (by omega), if_pos (by omega), if_pos h1, UFVS.ufp_map_rangeL, if_pos h1]
    unfold sdRow
    rw [UFVS.ufp_map_range]
    by_cases hb : b < rows.length + 1
    · rw [if_pos hb]
      by_cases hba : b = a
      · subst hba
        simp only [if_true, reduceCtorEq, false_iff]
        rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h rfl
        · omega
        · omega
      · simp only [hba, if_false, true_iff]; left; exact ⟨h1, by omega, hba⟩
    · rw [if_neg hb]
      simp only [reduceCtorEq, false_iff]
      rintro (⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> omega
  · by_cases h2 : a = rows.length
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), show a - rows.length = 0 by omega]
      simp only [List.getD_cons_zero]
      unfold sdZ
      rw [UFVS.ufp_map_range]
      by_cases hb : b < rows.length + 2 + rows.length * rows.length
      · rw [if_pos hb]
        split_ifs with hc
        · simp only [true_iff]; right; left; exact ⟨h2, by omega⟩
        · simp only [reduceCtorEq, false_iff]
          rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
          · omega
          · exact hc (by omega)
          · omega
      · rw [if_neg hb]
        simp only [reduceCtorEq, false_iff]
        rintro (⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩ | ⟨-, -, h, -⟩) <;> omega
    · by_cases h3 : a < rows.length + 1 + rows.length * rows.length
      · rw [if_pos (by omega), if_neg (by omega), UFVS.ufp_map_rangeL, if_pos (by omega)]
        unfold sdP
        rw [UFVS.ufp_map_range]
        by_cases hb : b < rows.length
        · rw [if_pos hb]
          split_ifs with hc
          · simp only [true_iff]; right; right
            exact ⟨by omega, h3, hb, hc⟩
          · simp only [reduceCtorEq, false_iff]
            rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩)
            · omega
            · omega
            · exact hc h
        · rw [if_neg hb]
          simp only [reduceCtorEq, false_iff]
          rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩) <;> omega
      · by_cases h4 : a = rows.length + 1 + rows.length * rows.length
        · rw [if_neg (by omega), show a - (rows.length + 1 + rows.length * rows.length) = 0 by omega]
          simp only [List.getD_cons_zero, List.getD_nil, reduceCtorEq, false_iff]
          rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩) <;> omega
        · rw [if_neg (by omega), List.getD_eq_default (l := [([] : List SatSym)]) _
            (by simp only [List.length_singleton]; omega)]
          simp only [List.getD_nil, reduceCtorEq, false_iff]
          rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩) <;> omega

/-! ## The adjacency and the language -/

/-- The adjacency rows of `SDI`. -/
def sdp_R (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (sdRow rows.length) ++ [sdZ rows] ++
    (List.range (rows.length * rows.length)).map (sdP rows) ++ [[]]

theorem sdp_taut (C2uv C2vu C1uv C1vu A1u A2u A1v A2v vn un Tu Tv Duv Dvu vq uq uM vM : Prop)
    (hC : (C2uv ∨ C2vu) ↔ (C1uv ∨ C1vu)) :
    ((C2uv ∨ (A1u ∧ A2u ∧ ((vn ∧ Tu ∧ Duv) ∨ (vq ∧ ¬Tu))) ∨ (uM ∧ vq)) ∨
      (C2vu ∨ (A1v ∧ A2v ∧ ((un ∧ Tv ∧ Dvu) ∨ (uq ∧ ¬Tv))) ∨ (vM ∧ uq))) ↔
    ((C1uv ∨ (uq ∧ (vM ∨ (A1v ∧ A2v ∧ ¬Tv))) ∨ (A1u ∧ A2u ∧ vn ∧ Tu ∧ Duv)) ∨
      (C1vu ∨ (vq ∧ (uM ∨ (A1u ∧ A2u ∧ ¬Tu))) ∨ (A1v ∧ A2v ∧ un ∧ Tv ∧ Dvu))) := by
  constructor
  · rintro ((h | ⟨a1, a2, (⟨hn, ht, hd⟩ | ⟨hq, ht⟩)⟩ | ⟨hm, hq⟩) |
      (h | ⟨a1, a2, (⟨hn, ht, hd⟩ | ⟨hq, ht⟩)⟩ | ⟨hm, hq⟩))
    · rcases hC.1 (Or.inl h) with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr (Or.inr ⟨a1, a2, hn, ht, hd⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hq, Or.inr ⟨a1, a2, ht⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hq, Or.inl hm⟩))
    · rcases hC.1 (Or.inr h) with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr ⟨a1, a2, hn, ht, hd⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hq, Or.inr ⟨a1, a2, ht⟩⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hq, Or.inl hm⟩))
  · rintro ((h | ⟨hq, (hm | ⟨a1, a2, ht⟩)⟩ | ⟨a1, a2, hn, ht, hd⟩) |
      (h | ⟨hq, (hm | ⟨a1, a2, ht⟩)⟩ | ⟨a1, a2, hn, ht, hd⟩))
    · rcases hC.2 (Or.inl h) with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr ⟨hm, hq⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, Or.inr ⟨hq, ht⟩⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨a1, a2, Or.inl ⟨hn, ht, hd⟩⟩))
    · rcases hC.2 (Or.inr h) with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr (Or.inr ⟨hm, hq⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨a1, a2, Or.inr ⟨hq, ht⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, Or.inl ⟨hn, ht, hd⟩⟩))

theorem sdp_dAdj (rows : List (List SatSym)) (u v : ℕ) :
    dAdj (sdp_M rows) u v ↔ dAdj (sdp_R rows) u v := by
  unfold dAdj sdp_R
  rw [sdp_M_iff, sdp_M_iff, sdp_SDI_iff, sdp_SDI_iff]
  exact sdp_taut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)

theorem sdp_length (rows : List (List SatSym)) :
    (sdp_M rows).length = (sdp_R rows).length := by
  simp [sdp_M, sdp_R]; omega

theorem sdp_sep_sym (c : Bool) : dp_sym c ≠ sep := by cases c <;> simp [dp_sym]

theorem sdp_sep_M (rows : List (List SatSym)) : ∀ c ∈ sdp_M rows, sep ∉ c := by
  intro c hc
  simp only [sdp_M, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hc
  rcases hc with (⟨u, -, rfl⟩ | ⟨p, -, rfl⟩) | rfl
  · simp [List.mem_replicate]
  · simp only [sdp_P, pkp_xr_eq, List.mem_append, List.mem_map, List.mem_singleton, not_or]
    refine ⟨?_, by split_ifs <;> simp⟩
    rintro ⟨t, -, h⟩; exact sdp_sep_sym _ h
  · simp [List.mem_replicate]

theorem sdp_sep_R (rows : List (List SatSym)) : ∀ c ∈ sdp_R rows, sep ∉ c := by
  intro c hc
  simp only [sdp_R, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hc
  rcases hc with ((⟨u, -, rfl⟩ | rfl) | ⟨p, -, rfl⟩) | rfl
  · simp only [sdRow, List.mem_map, not_exists, not_and]; intro t _; split_ifs <;> simp
  · simp only [sdZ, List.mem_map, not_exists, not_and]; intro t _; split_ifs <;> simp
  · simp only [sdP, List.mem_map, not_exists, not_and]; intro t _; split_ifs <;> simp
  · simp

theorem sdp_SDS_iff (w kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) :
    SDSLang w ↔ (∃ c : ℕ → Bool,
        (∀ u < rows.length, ∀ v < rows.length, u ≠ v → c u = true → c v = true → dAdj rows u v) ∧
        (∀ u < rows.length, ∀ v < rows.length, c u = false → c v = false → ¬ dAdj rows u v)) ∧
      ∃ D : Finset ℕ, D.card ≤ kr.length ∧ (∀ u ∈ D, u < rows.length) ∧
        ∀ v < rows.length, v ∈ D ∨ ∃ u ∈ D, dAdj rows u v := by
  unfold SDSLang DSLang
  rw [h]
  constructor
  · rintro ⟨h1, kr', rows', h', hD⟩
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨h1, hD⟩
  · rintro ⟨h1, hD⟩
    exact ⟨h1, kr, rows, rfl, hD⟩

/-- The printed word. -/
def sdp_T (w : List SatSym) : List SatSym := sdp_W (clauses w)

/-- **The printed word is equivalent to the reduction instance.** -/
theorem sdp_lang (w : List SatSym) : SDSLang (sdp_T w) ↔ SDSLang (SDI w) := by
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · have e1 : sdp_T w = [sep, sep, pos, sep] := by
      simp [sdp_T, hc, sdp_W, sdp_M]
    have e2 : SDI w = [] := by simp [SDI, hc]
    rw [e1, e2]
    have c1 : clauses [sep, sep, pos, sep] = [[], [], [pos]] := rfl
    rw [sdp_SDS_iff _ _ _ c1]
    constructor
    · rintro ⟨-, D, hD, -, hv⟩
      have hD0 : D = ∅ := Finset.card_eq_zero.1 (by simpa using hD)
      rcases hv 0 (by simp) with h | ⟨u, hu, -⟩
      · simp [hD0] at h
      · simp [hD0] at hu
    · intro h
      exact absurd h.2 (by
        unfold DSLang
        rintro ⟨kr, rows, h, -⟩
        exact absurd h (by simp [clauses, clausesAux]))
  · have hrs : ∀ c ∈ rows, sep ∉ c := fun c h => sep_not_mem_clauses w c (by simp [hc, h])
    have e1 : clauses (sdp_T w) = List.replicate (kr.length + 1) zero :: sdp_M rows := by
      have := clauses_flatMap (List.replicate (kr.length + 1) zero :: sdp_M rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp [List.mem_replicate]
        · exact sdp_sep_M rows c h)
      simpa [sdp_T, hc, sdp_W] using this
    have e2 : clauses (SDI w) = List.replicate (kr.length + 1) zero :: sdp_R rows := by
      have := clauses_flatMap (List.replicate (kr.length + 1) zero :: sdp_R rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp [List.mem_replicate]
        · exact sdp_sep_R rows c h)
      simpa [SDI, hc, sdp_R] using this
    rw [sdp_SDS_iff _ _ _ e1, sdp_SDS_iff _ _ _ e2, sdp_length]
    simp only [sdp_dAdj]

end Pnp.Karp.SplitDS
