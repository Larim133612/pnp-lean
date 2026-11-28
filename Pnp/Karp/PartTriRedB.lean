import Pnp.Karp.PartTriRedA

/-! Helpers for `PartTriRed`: rows and entries of `ptRows N rs`. -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

theorem ptr_gZ (l : List SatSym) (n b : ℕ) : (l ++ zr n).getD b zero = l.getD b zero := by
  by_cases hb : b < l.length
  · rw [List.getD_append _ _ _ _ hb]
  · have h1 : l[b]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show l.length ≤ b by omega),
      h1, zr, List.getElem?_replicate]
    split <;> rfl

theorem ptr_gZP (l : List SatSym) (n b : ℕ) :
    (l ++ zr n ++ [pos]).getD b zero = pos ↔ l.getD b zero = pos ∨ b = l.length + n := by
  by_cases hb : b < (l ++ zr n).length
  · rw [List.getD_append _ _ _ _ hb, ptr_gZ]
    simp [zr] at hb; constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [zr] at hb ⊢
    rcases Nat.lt_or_ge (b - (l.length + n)) 1 with h | h
    · have : b - (l.length + n) = 0 := by omega
      rw [this]; simp; omega
    · have h1 : l[b]? = none := List.getElem?_eq_none (by omega)
      have h2 : [pos][b - (l.length + n)]? = none := List.getElem?_eq_none (by simp; omega)
      simp only [List.getD_eq_getElem?_getD, h1, h2, Option.getD_none]; simp; omega

theorem ptr_gZL (n b : ℕ) (t : List SatSym) :
    (zr n ++ t).getD b zero = if n ≤ b then t.getD (b - n) zero else zero := by
  by_cases hb : b < n
  · rw [List.getD_append _ _ _ _ (by simp [zr]; omega)]
    simp [zr, List.getD_eq_getElem?_getD, List.getElem?_replicate, hb]
  · rw [List.getD_append_right _ _ _ _ (by simp [zr]; omega)]
    simp [zr, show n ≤ b by omega]

theorem ptr_lit2 (j : ℕ) : [pos, pos].getD j zero = pos ↔ j = 0 ∨ j = 1 := by
  rcases j with _ | _ | j <;> simp

theorem ptr_lit5 (j : ℕ) : [zero, zero, pos, pos, pos].getD j zero = pos ↔ j = 2 ∨ j = 3 ∨ j = 4 := by
  rcases j with _ | _ | _ | _ | _ | j <;> simp

theorem ptr_lit8 (j : ℕ) : [zero, zero, pos, zero, zero, pos, pos, pos].getD j zero = pos ↔
    j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp

theorem ptr_flat_len (f : ℕ → List (List SatSym)) (hf : ∀ j, (f j).length = 9) :
    ∀ m, ((List.range m).flatMap f).length = 9 * m
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, ptr_flat_len f hf m]
    simp [hf]; ring

theorem ptr_flat (f : ℕ → List (List SatSym)) (hf : ∀ j, (f j).length = 9) :
    ∀ (m i k : ℕ), i < m → k < 9 → ((List.range m).flatMap f).getD (9 * i + k) [] = (f i).getD k []
  | 0, _, _, h, _ => by omega
  | m + 1, i, k, hi, hk => by
    have hlen := ptr_flat_len f hf m
    rw [List.range_succ, List.flatMap_append]
    by_cases him : i < m
    · rw [List.getD_append _ _ _ _ (by omega), ptr_flat f hf m i k him hk]
    · have : i = m := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]

theorem ptr_gad_len (N i : ℕ) (r : List SatSym) : (gad N i r).length = 9 := by simp [gad]

theorem ptr_len (N : ℕ) (rs : List (List SatSym)) :
    (ptRows N rs).length = N + 9 * rs.length := by
  unfold ptRows
  rw [List.length_append, List.length_replicate]
  congr 1
  induction rs.length with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append]; simp [ptr_gad_len] at ih ⊢; rw [ih]; ring

theorem ptr_row_lo (N : ℕ) (rs : List (List SatSym)) (a : ℕ) (ha : a < N) :
    (ptRows N rs).getD a [] = [] := by
  unfold ptRows
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, ha]

theorem ptr_row_hi (N : ℕ) (rs : List (List SatSym)) (i k : ℕ) (hi : i < rs.length) (hk : k < 9) :
    (ptRows N rs).getD (N + 9 * i + k) [] = (gad N i (rs.getD i [])).getD k [] := by
  unfold ptRows
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_replicate, show N + 9 * i + k - N = 9 * i + k by omega]
  exact ptr_flat _ (fun j => ptr_gad_len _ _ _) _ _ _ hi hk

theorem ptr_row_out (N : ℕ) (rs : List (List SatSym)) (a : ℕ) (ha : N + 9 * rs.length ≤ a) :
    (ptRows N rs).getD a [] = [] := by
  rw [List.getD_eq_default _ _ (by rw [ptr_len]; omega)]

/-- The entries `pos` of row `k` of gadget `i`. -/
def ptr_R (N i : ℕ) (r : List SatSym) : ℕ → ℕ → Prop
  | 0, b => b < N ∧ ptr_S r 0 b
  | 1, b => (b < N ∧ ptr_S r 0 b) ∨ b = N + 9 * i
  | 2, b => b = N + 9 * i ∨ b = N + 9 * i + 1
  | 3, b => b < N ∧ ptr_S r 1 b
  | 4, b => (b < N ∧ ptr_S r 1 b) ∨ b = N + 9 * i + 3
  | 5, b => b = N + 9 * i + 2 ∨ b = N + 9 * i + 3 ∨ b = N + 9 * i + 4
  | 6, b => b < N ∧ ptr_S r 2 b
  | 7, b => (b < N ∧ ptr_S r 2 b) ∨ b = N + 9 * i + 6
  | 8, b => b = N + 9 * i + 2 ∨ b = N + 9 * i + 5 ∨ b = N + 9 * i + 6 ∨ b = N + 9 * i + 7
  | _, _ => False

theorem ptr_selS (N c : ℕ) (r : List SatSym) (hr : r.length = N) (b : ℕ) :
    (selP c r).getD b zero = pos ↔ b < N ∧ ptr_S r c b := by
  rw [ptr_selP]
  exact ⟨fun h => ⟨hr ▸ ptr_S_lt h, h⟩, fun h => h.2⟩

theorem ptr_gad_ent (N i : ℕ) (r : List SatSym) (hr : r.length = N) (k b : ℕ) (hk : k < 9) :
    ((gad N i r).getD k []).getD b zero = pos ↔ ptr_R N i r k b := by
  have hl : ∀ c, (selP c r).length = N := fun c => (ptr_selP_len c r).trans hr
  interval_cases k <;> simp only [gad, List.getD_cons_zero, List.getD_cons_succ, ptr_R]
  · rw [ptr_gZ, ptr_selS N 0 r hr]
  · rw [ptr_gZP, ptr_selS N 0 r hr, hl]
  · rw [ptr_gZL]; split
    · rw [ptr_lit2]; omega
    · simp; omega
  · rw [ptr_gZ, ptr_selS N 1 r hr]
  · rw [ptr_gZP, ptr_selS N 1 r hr, hl]; simp only [Nat.add_assoc]
  · rw [ptr_gZL]; split
    · rw [ptr_lit5]; omega
    · simp; omega
  · rw [ptr_gZ, ptr_selS N 2 r hr]
  · rw [ptr_gZP, ptr_selS N 2 r hr, hl]; simp only [Nat.add_assoc]
  · rw [ptr_gZL]; split
    · rw [ptr_lit8]; omega
    · simp; omega

/-- The relation `ent = pos` of the instance. -/
def ptr_E (N : ℕ) (rs : List (List SatSym)) (a b : ℕ) : Prop :=
  ∃ i < rs.length, ∃ k < 9, a = N + 9 * i + k ∧ ptr_R N i (rs.getD i []) k b

theorem ptr_ent (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N) (a b : ℕ) :
    ent (ptRows N rs) a b = pos ↔ ptr_E N rs a b := by
  unfold ent
  by_cases ha : a < N
  · rw [ptr_row_lo N rs a ha]
    simp only [List.getD_nil, reduceCtorEq, false_iff]
    rintro ⟨i, -, k, -, h, -⟩; omega
  by_cases ha' : N + 9 * rs.length ≤ a
  · rw [ptr_row_out N rs a ha']
    simp only [List.getD_nil, reduceCtorEq, false_iff]
    rintro ⟨i, hi, k, hk, h, -⟩; omega
  obtain ⟨i, k, hi, hk, rfl⟩ : ∃ i k, i < rs.length ∧ k < 9 ∧ a = N + 9 * i + k :=
    ⟨(a - N) / 9, (a - N) % 9, by omega, by omega, by omega⟩
  rw [ptr_row_hi N rs i k hi hk,
    ptr_gad_ent N i _ (hrs _ (Steiner.str_mem rs i hi)) k b hk]
  constructor
  · intro h; exact ⟨i, hi, k, hk, rfl, h⟩
  · rintro ⟨i', hi', k', hk', he, h⟩
    obtain ⟨rfl, rfl⟩ : i' = i ∧ k' = k := by omega
    exact h

end Pnp.Karp.PartTri
