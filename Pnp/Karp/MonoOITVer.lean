import Pnp.Karp.MonoOIT
import Pnp.Karp.OneInThreeVer

/-!
# MONOTONE ONE-IN-THREE 3SAT is in NP: the language side

`mov_ev a w j k m` is `oiv_ev` (`Pnp/Karp/OneInThreeVer.lean`) except that a `neg` adds `4` to
the literal counter `m`; at a `sep` it requires `k = 1` and `m = 3`, i.e. exactly three literals,
none negated, exactly one true.  The checking relation is `mov_R w y := mov_ev (y.getD · false)
w 0 0 0`.
-/

namespace Pnp.Karp.MonoOIT

open Pnp.CookLevin SatSym Pnp.Karp.OneInThree

/-- One-pass evaluation of the MONOTONE ONE-IN-THREE condition. -/
def mov_ev (a : ℕ → Bool) : List SatSym → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | sep :: w, _, k, m => (k == 1 && m == 3) && mov_ev a w 0 0 0
  | zero :: w, j, k, m => mov_ev a w (j + 1) k m
  | pos :: w, j, k, m => mov_ev a w (j + 1) (if a j then k + 1 else k) (m + 1)
  | neg :: w, j, k, m => mov_ev a w (j + 1) (if a j then k else k + 1) (m + 4)

theorem mov_ev_congr {a b : ℕ → Bool} : ∀ (w : List SatSym) (j k m : ℕ),
    (∀ i, i < j + w.length → a i = b i) → mov_ev a w j k m = mov_ev b w j k m
  | [], _, _, _, _ => rfl
  | sep :: w, j, k, m, h => by
    simp only [mov_ev]
    rw [mov_ev_congr w 0 0 0 (fun i hi => h i (by simp; omega))]
  | zero :: w, j, k, m, h => by
    simp only [mov_ev]
    exact mov_ev_congr w (j + 1) k m (fun i hi => h i (by simp; omega))
  | pos :: w, j, k, m, h => by
    simp only [mov_ev]
    rw [h j (by simp), mov_ev_congr w (j + 1) _ _ (fun i hi => h i (by simp; omega))]
  | neg :: w, j, k, m, h => by
    simp only [mov_ev]
    rw [h j (by simp), mov_ev_congr w (j + 1) _ _ (fun i hi => h i (by simp; omega))]

/-- The literal counter of `mov_ev`. -/
def mov_cnt (c : List SatSym) : ℕ := (c.filter (· ≠ zero)).length + 3 * c.count neg

theorem mov_count_le : ∀ c : List SatSym, c.count neg ≤ (c.filter (· ≠ zero)).length
  | [] => by simp
  | s :: c => by
    have := mov_count_le c
    cases s <;> simp at this ⊢ <;> omega

theorem mov_cnt_eq3 (c : List SatSym) :
    mov_cnt c = 3 ↔ (c.filter (· ≠ zero)).length = 3 ∧ neg ∉ c := by
  have := mov_count_le c
  rw [← List.count_eq_zero]
  unfold mov_cnt
  omega

theorem mov_ev_iff (a : ℕ → Bool) : ∀ (w cur : List SatSym) (k m : ℕ),
    k = nTrue a cur.reverse → m = mov_cnt cur →
      (mov_ev a w cur.length k m = true ↔
        ∀ c ∈ clausesAux w cur, ((c.filter (· ≠ zero)).length = 3 ∧ neg ∉ c) ∧ nTrue a c = 1)
  | [], cur, _, _, _, _ => by simp [mov_ev, clausesAux]
  | sep :: w, cur, k, m, hk, hm => by
    have ih := mov_ev_iff a w [] 0 0 (by simp [nTrue]) (by simp [mov_cnt])
    simp only [List.length_nil] at ih
    have h3 := mov_cnt_eq3 cur
    simp only [mov_ev, clausesAux, Bool.and_eq_true, beq_iff_eq, ih, List.mem_cons,
      forall_eq_or_imp, List.filter_reverse, List.length_reverse, List.mem_reverse, hk, hm, h3]
    tauto
  | zero :: w, cur, k, m, hk, hm => by
    have ih := mov_ev_iff a w (zero :: cur) k m
      (by rw [hk, List.reverse_cons, oiv_nTrue_snoc]; simp [litV]) (by simp [hm, mov_cnt])
    simp only [List.length_cons] at ih
    simp only [mov_ev, clausesAux, ih]
  | pos :: w, cur, k, m, hk, hm => by
    have ih := mov_ev_iff a w (pos :: cur) (if a cur.length then k + 1 else k) (m + 1)
      (by rw [hk, List.reverse_cons, oiv_nTrue_snoc, List.length_reverse]
          cases h : a cur.length <;> simp [litV, h])
      (by simp [hm, mov_cnt]; omega)
    simp only [List.length_cons] at ih
    simp only [mov_ev, clausesAux, ih]
  | neg :: w, cur, k, m, hk, hm => by
    have ih := mov_ev_iff a w (neg :: cur) (if a cur.length then k else k + 1) (m + 4)
      (by rw [hk, List.reverse_cons, oiv_nTrue_snoc, List.length_reverse]
          cases h : a cur.length <;> simp [litV, h])
      (by simp [hm, mov_cnt]; omega)
    simp only [List.length_cons] at ih
    simp only [mov_ev, clausesAux, ih]

theorem mov_ev_clauses (a : ℕ → Bool) (w : List SatSym) :
    mov_ev a w 0 0 0 = true ↔
      ∀ c ∈ clauses w, ((c.filter (· ≠ zero)).length = 3 ∧ neg ∉ c) ∧ nTrue a c = 1 := by
  have := mov_ev_iff a w [] 0 0 (by simp [nTrue]) (by simp [mov_cnt])
  simpa [clauses] using this

/-- The checking relation of MONOTONE ONE-IN-THREE 3SAT. -/
def mov_R (w : List SatSym) (y : List Bool) : Prop :=
  mov_ev (fun j => y.getD j false) w 0 0 0 = true

theorem mov_lang_iff (w : List SatSym) :
    MOILang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ mov_R w y := by
  unfold MOILang OILang mov_R
  constructor
  · rintro ⟨⟨h3, a, ha⟩, hn⟩
    refine ⟨(List.range w.length).map a, by simp, ?_⟩
    have hA : mov_ev a w 0 0 0 = true :=
      (mov_ev_clauses a w).2 fun c hc => ⟨⟨h3 c hc, hn c hc⟩, ha c hc⟩
    rw [← hA]
    refine mov_ev_congr w 0 0 0 (fun i hi => ?_)
    simp only [zero_add] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · rintro ⟨y, -, hy⟩
    have h := (mov_ev_clauses _ w).1 hy
    exact ⟨⟨fun c hc => (h c hc).1.1, _, fun c hc => (h c hc).2⟩, fun c hc => (h c hc).1.2⟩

end Pnp.Karp.MonoOIT
