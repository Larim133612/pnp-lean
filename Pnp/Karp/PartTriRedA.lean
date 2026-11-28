import Pnp.Karp.PartTri
import Pnp.Karp.SteinerRed

/-! Helpers for `PartTriRed`: the entries of the PARTITION INTO TRIANGLES matrix. -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

/-- `b` is the `c`-th `pos` of `r`. -/
def ptr_S (r : List SatSym) (c b : ℕ) : Prop := r.getD b zero = pos ∧ (r.take b).count pos = c

theorem ptr_selP_len : ∀ (c : ℕ) (r : List SatSym), (selP c r).length = r.length
  | _, [] => rfl
  | 0, pos :: r => by simp [selP]
  | c + 1, pos :: r => by simp [selP, ptr_selP_len c r]
  | c, zero :: r => by cases c <;> simp [selP, ptr_selP_len _ r]
  | c, neg :: r => by cases c <;> simp [selP, ptr_selP_len _ r]
  | c, sep :: r => by cases c <;> simp [selP, ptr_selP_len _ r]

theorem ptr_selP_sep : ∀ (c : ℕ) (r : List SatSym), sep ∉ selP c r
  | _, [] => by simp [selP]
  | 0, pos :: r => by simp [selP]
  | c + 1, pos :: r => by simp [selP, ptr_selP_sep c r]
  | c, zero :: r => by cases c <;> simp [selP, ptr_selP_sep _ r]
  | c, neg :: r => by cases c <;> simp [selP, ptr_selP_sep _ r]
  | c, sep :: r => by cases c <;> simp [selP, ptr_selP_sep _ r]

theorem ptr_selP : ∀ (c : ℕ) (r : List SatSym) (b : ℕ),
    (selP c r).getD b zero = pos ↔ ptr_S r c b
  | _, [], b => by simp [selP, ptr_S]
  | 0, pos :: r, b => by
    cases b with
    | zero => simp [selP, ptr_S]
    | succ b =>
      simp only [selP, ptr_S, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
      simp [List.getD_eq_getElem?_getD]
  | c + 1, pos :: r, b => by
    cases b with
    | zero => simp [selP, ptr_S]
    | succ b =>
      simp only [selP, ptr_S, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
      rw [ptr_selP c r b, ptr_S]; simp
  | c, zero :: r, b => by
    cases b with
    | zero => cases c <;> simp [selP, ptr_S]
    | succ b =>
      cases c <;>
      · simp only [selP, ptr_S, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
        rw [ptr_selP _ r b, ptr_S]; simp
  | c, neg :: r, b => by
    cases b with
    | zero => cases c <;> simp [selP, ptr_S]
    | succ b =>
      cases c <;>
      · simp only [selP, ptr_S, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
        rw [ptr_selP _ r b, ptr_S]; simp
  | c, sep :: r, b => by
    cases b with
    | zero => cases c <;> simp [selP, ptr_S]
    | succ b =>
      cases c <;>
      · simp only [selP, ptr_S, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
        rw [ptr_selP _ r b, ptr_S]; simp

theorem ptr_S_lt {r : List SatSym} {c b : ℕ} (h : ptr_S r c b) : b < r.length := by
  by_contra h'
  have := h.1
  rw [List.getD_eq_default _ _ (by omega)] at this
  cases this

theorem ptr_S_uniq : ∀ (r : List SatSym) (c b b' : ℕ), ptr_S r c b → ptr_S r c b' → b = b'
  | [], _, _, _, h, _ => by simp [ptr_S] at h
  | a :: r, c, b, b', h, h' => by
    cases b with
    | zero =>
      cases b' with
      | zero => rfl
      | succ b' =>
        obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
        simp at h1 h2; subst h1; subst h2
        simp [List.count_cons] at h2'
    | succ b =>
      cases b' with
      | zero =>
        obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
        simp at h1' h2'; subst h1'; subst h2'
        simp [List.count_cons] at h2
      | succ b' =>
        obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
        simp only [List.getD_cons_succ, List.take_succ_cons, List.count_cons] at h1 h2 h1' h2'
        have := ptr_S_uniq r (c - (if a = pos then 1 else 0)) b b'
          ⟨h1, by split at h2 <;> simp_all <;> omega⟩ ⟨h1', by split at h2' <;> simp_all <;> omega⟩
        omega

theorem ptr_S_exists : ∀ (r : List SatSym) (c : ℕ), c < r.count pos → ∃ b, ptr_S r c b
  | [], _, h => by simp at h
  | a :: r, c, h => by
    by_cases ha : a = pos
    · subst ha
      cases c with
      | zero => exact ⟨0, by simp [ptr_S]⟩
      | succ c =>
        obtain ⟨b, h1, h2⟩ := ptr_S_exists r c (by simp [List.count_cons] at h; omega)
        exact ⟨b + 1, by simpa using h1, by simp [List.count_cons, h2]⟩
    · obtain ⟨b, h1, h2⟩ := ptr_S_exists r c (by simp [List.count_cons, ha] at h; omega)
      exact ⟨b + 1, by simpa using h1, by simp [List.count_cons, h2, ha]⟩

theorem ptr_count_lt : ∀ (r : List SatSym) (b : ℕ), r.getD b zero = pos →
    (r.take b).count pos < r.count pos
  | [], _, h => by simp at h
  | a :: r, 0, h => by simp at h; subst h; simp [List.count_cons]
  | a :: r, b + 1, h => by
    have := ptr_count_lt r b (by simpa using h)
    simp [List.count_cons]; omega

end Pnp.Karp.PartTri
