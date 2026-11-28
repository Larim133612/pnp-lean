import Pnp.Karp.OneInThree
import Pnp.Karp.ThreeSATNP

/-!
# ONE-IN-THREE 3SAT is in NP: the language side

`oiv_ev a w j k m` evaluates the dense formula `w` in one pass (`j`: position inside the current
clause, `k`: number of true literals of the current clause, `m`: number of its literals); at
every `sep` it requires `k = 1` and `m = 3`.  `oiv_ev_clauses`: this says that every clause has
exactly three literals, exactly one of them true.  The checking relation is
`oiv_R w y := oiv_ev (y.getD · false) w 0 0 0`.
-/

namespace Pnp.Karp.OneInThree

open Pnp.CookLevin SatSym

/-- One-pass evaluation of the ONE-IN-THREE condition. -/
def oiv_ev (a : ℕ → Bool) : List SatSym → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | sep :: w, _, k, m => (k == 1 && m == 3) && oiv_ev a w 0 0 0
  | zero :: w, j, k, m => oiv_ev a w (j + 1) k m
  | pos :: w, j, k, m => oiv_ev a w (j + 1) (if a j then k + 1 else k) (m + 1)
  | neg :: w, j, k, m => oiv_ev a w (j + 1) (if a j then k else k + 1) (m + 1)

theorem oiv_ev_congr {a b : ℕ → Bool} : ∀ (w : List SatSym) (j k m : ℕ),
    (∀ i, i < j + w.length → a i = b i) → oiv_ev a w j k m = oiv_ev b w j k m
  | [], _, _, _, _ => rfl
  | sep :: w, j, k, m, h => by
    simp only [oiv_ev]
    rw [oiv_ev_congr w 0 0 0 (fun i hi => h i (by simp; omega))]
  | zero :: w, j, k, m, h => by
    simp only [oiv_ev]
    exact oiv_ev_congr w (j + 1) k m (fun i hi => h i (by simp; omega))
  | pos :: w, j, k, m, h => by
    simp only [oiv_ev]
    rw [h j (by simp), oiv_ev_congr w (j + 1) _ _ (fun i hi => h i (by simp; omega))]
  | neg :: w, j, k, m, h => by
    simp only [oiv_ev]
    rw [h j (by simp), oiv_ev_congr w (j + 1) _ _ (fun i hi => h i (by simp; omega))]

theorem oiv_nTrue_snoc (a : ℕ → Bool) (c : List SatSym) (s : SatSym) :
    nTrue a (c ++ [s]) = nTrue a c + if litV a c.length s then 1 else 0 := by
  unfold nTrue
  rw [List.length_append, List.length_singleton, List.range_succ, List.countP_append]
  congr 1
  · apply List.countP_congr
    intro j hj
    rw [List.mem_range] at hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · by_cases h : litV a c.length s = true <;> simp [List.getD_eq_getElem?_getD, h]

theorem oiv_ev_iff (a : ℕ → Bool) : ∀ (w cur : List SatSym) (k m : ℕ),
    k = nTrue a cur.reverse → m = (cur.filter (· ≠ zero)).length →
      (oiv_ev a w cur.length k m = true ↔
        ∀ c ∈ clausesAux w cur, (c.filter (· ≠ zero)).length = 3 ∧ nTrue a c = 1)
  | [], cur, _, _, _, _ => by simp [oiv_ev, clausesAux]
  | sep :: w, cur, k, m, hk, hm => by
    have ih := oiv_ev_iff a w [] 0 0 (by simp [nTrue]) (by simp)
    simp only [List.length_nil] at ih
    simp only [oiv_ev, clausesAux, Bool.and_eq_true, beq_iff_eq, ih, List.mem_cons,
      forall_eq_or_imp, List.filter_reverse, List.length_reverse, hk, hm]
    tauto
  | zero :: w, cur, k, m, hk, hm => by
    have ih := oiv_ev_iff a w (zero :: cur) k m
      (by rw [hk, List.reverse_cons, oiv_nTrue_snoc]; simp [litV]) (by simp [hm])
    simp only [List.length_cons] at ih
    simp only [oiv_ev, clausesAux, ih]
  | pos :: w, cur, k, m, hk, hm => by
    have ih := oiv_ev_iff a w (pos :: cur) (if a cur.length then k + 1 else k) (m + 1)
      (by rw [hk, List.reverse_cons, oiv_nTrue_snoc, List.length_reverse]
          cases h : a cur.length <;> simp [litV, h])
      (by simp [hm])
    simp only [List.length_cons] at ih
    simp only [oiv_ev, clausesAux, ih]
  | neg :: w, cur, k, m, hk, hm => by
    have ih := oiv_ev_iff a w (neg :: cur) (if a cur.length then k else k + 1) (m + 1)
      (by rw [hk, List.reverse_cons, oiv_nTrue_snoc, List.length_reverse]
          cases h : a cur.length <;> simp [litV, h])
      (by simp [hm])
    simp only [List.length_cons] at ih
    simp only [oiv_ev, clausesAux, ih]

theorem oiv_ev_clauses (a : ℕ → Bool) (w : List SatSym) :
    oiv_ev a w 0 0 0 = true ↔
      ∀ c ∈ clauses w, (c.filter (· ≠ zero)).length = 3 ∧ nTrue a c = 1 := by
  have := oiv_ev_iff a w [] 0 0 (by simp [nTrue]) (by simp)
  simpa [clauses] using this

/-- The checking relation of ONE-IN-THREE 3SAT. -/
def oiv_R (w : List SatSym) (y : List Bool) : Prop :=
  oiv_ev (fun j => y.getD j false) w 0 0 0 = true

theorem oiv_lang_iff (w : List SatSym) :
    OILang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ oiv_R w y := by
  unfold OILang oiv_R
  constructor
  · rintro ⟨h3, a, ha⟩
    refine ⟨(List.range w.length).map a, by simp, ?_⟩
    have hA : oiv_ev a w 0 0 0 = true := (oiv_ev_clauses a w).2 fun c hc => ⟨h3 c hc, ha c hc⟩
    rw [← hA]
    refine oiv_ev_congr w 0 0 0 (fun i hi => ?_)
    simp only [zero_add] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · rintro ⟨y, -, hy⟩
    have h := (oiv_ev_clauses _ w).1 hy
    exact ⟨fun c hc => (h c hc).1, _, fun c hc => (h c hc).2⟩

end Pnp.Karp.OneInThree
