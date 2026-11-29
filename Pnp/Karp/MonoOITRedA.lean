import Pnp.Karp.MonoOIT
import Pnp.Karp.OneInThreeRedRow

/-!
# MONOTONE ONE-IN-THREE 3SAT reduction: counting lemmas

`mor_cntF F c` counts the positions `j` of `c` with `F j c_j`; both `nTrue a c` and the number
of literals of `c` are of this form.  The clause row `mor_R L c = posPart L c ++ negPart L c ++
zero⁴` has as many literals as `c` and (for `b j = a j`, `b (L + j) = !a j`) as many true ones
(`mor_R_lits`, `mor_R_nTrue`); a row `onesRow n {p, q, r}` has three literals
(`mor_ones3`).
-/

namespace Pnp.Karp.MonoOIT

open Pnp.CookLevin SatSym Pnp.Karp.OneInThree

/-- The number of positions `j` of `c` with `F j c_j`. -/
def mor_cntF (F : ℕ → SatSym → Bool) (c : List SatSym) : ℕ :=
  (List.range c.length).countP fun j => F j (c.getD j zero)

theorem mor_nTrue_eq (a : ℕ → Bool) (c : List SatSym) : nTrue a c = mor_cntF (litV a) c := rfl

theorem mor_map_getD (c : List SatSym) : (List.range c.length).map (fun j => c.getD j zero) = c :=
  List.ext_getElem (by simp) (fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2])

theorem mor_lits_eq (c : List SatSym) :
    (c.filter (· ≠ zero)).length = mor_cntF (fun _ s => decide (s ≠ zero)) c := by
  unfold mor_cntF
  conv_lhs => rw [← mor_map_getD c]
  rw [← List.countP_eq_length_filter, List.countP_map]
  rfl

theorem mor_cntF_append (F : ℕ → SatSym → Bool) (u v : List SatSym) :
    mor_cntF F (u ++ v) = mor_cntF F u + mor_cntF (fun j => F (u.length + j)) v := by
  unfold mor_cntF
  rw [List.length_append, List.range_add, List.countP_append, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro j hj
    rw [List.mem_range] at hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · apply List.countP_congr
    intro j _
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem mor_cntF_map (F : ℕ → SatSym → Bool) (n : ℕ) (f : ℕ → SatSym) :
    mor_cntF F ((List.range n).map f) = (List.range n).countP fun j => F j (f j) := by
  unfold mor_cntF
  rw [List.length_map, List.length_range]
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  simp [List.getD_eq_getElem?_getD, hj]

theorem mor_countP_zero (n : ℕ) (p : ℕ → Bool) (h : ∀ j, p j = false) :
    (List.range n).countP p = 0 := by
  rw [List.countP_eq_zero]; simp [h]

theorem mor_cntF_rep (F : ℕ → SatSym → Bool) (hF : ∀ j, F j zero = false) (n : ℕ) :
    mor_cntF F (List.replicate n zero) = 0 := by
  unfold mor_cntF
  rw [List.countP_eq_zero]
  intro j hj
  rw [List.length_replicate, List.mem_range] at hj
  simp [List.getD_eq_getElem?_getD, hj, hF]

theorem mor_cntF_ext (F : ℕ → SatSym → Bool) (hF : ∀ j, F j zero = false) (c : List SatSym)
    (L : ℕ) (hL : c.length ≤ L) :
    mor_cntF F c = (List.range L).countP fun j => F j (c.getD j zero) := by
  unfold mor_cntF
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.countP_append, List.countP_map]
  rw [mor_countP_zero d _ (fun j => by
    simp [List.getD_eq_getElem?_getD, hF])]
  rfl

theorem mor_countP_or (p q : ℕ → Bool) : ∀ l : List ℕ, (∀ j ∈ l, ¬ (p j ∧ q j)) →
    l.countP p + l.countP q = l.countP fun j => p j || q j
  | [], _ => rfl
  | j :: l, h => by
    have ih := mor_countP_or p q l (fun i hi => h i (by simp [hi]))
    have hj := h j (by simp)
    simp only [List.countP_cons]
    cases hp : p j <;> cases hq : q j <;> simp_all <;> omega

/-- The clause row of `c`. -/
def mor_R (L : ℕ) (c : List SatSym) : List SatSym :=
  posPart L c ++ negPart L c ++ List.replicate 4 zero

theorem mor_getD_ne_sep {c : List SatSym} (hc : sep ∉ c) (j : ℕ) : c.getD j zero ≠ sep := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < c.length
  · rw [List.getElem?_eq_getElem hj]
    exact fun e => hc (e ▸ List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega)]; simp

/-- Counting over the clause row. -/
theorem mor_cntF_R (F : ℕ → SatSym → Bool) (hF : ∀ j, F j zero = false) (L : ℕ)
    (c : List SatSym) :
    mor_cntF F (mor_R L c) = (List.range L).countP (fun j =>
      (c.getD j zero == pos && F j pos) || (c.getD j zero == neg && F (L + j) pos)) := by
  unfold mor_R posPart negPart
  rw [mor_cntF_append, mor_cntF_append, mor_cntF_rep _ (fun _ => hF _), mor_cntF_map,
    List.length_map, List.length_range, mor_cntF_map, ← mor_countP_or]
  · simp only [add_zero]
    congr 1 <;> apply List.countP_congr <;> intro j _ <;>
      cases h : c.getD j zero <;> simp [hF]
  · intro j _
    cases c.getD j zero <;> simp

theorem mor_R_lits (L : ℕ) (c : List SatSym) (hc : sep ∉ c) (hL : c.length ≤ L) :
    ((mor_R L c).filter (· ≠ zero)).length = (c.filter (· ≠ zero)).length := by
  rw [mor_lits_eq, mor_lits_eq, mor_cntF_R _ (fun _ => by simp),
    mor_cntF_ext _ (fun _ => by simp) c L hL]
  apply List.countP_congr
  intro j _
  have := mor_getD_ne_sep hc j
  cases h : c.getD j zero <;> simp_all

theorem mor_R_nTrue (a b : ℕ → Bool) (L : ℕ) (c : List SatSym) (hL : c.length ≤ L)
    (hb : ∀ j < L, b j = a j ∧ b (L + j) = !a j) : nTrue b (mor_R L c) = nTrue a c := by
  rw [mor_nTrue_eq, mor_nTrue_eq, mor_cntF_R _ (fun _ => rfl),
    mor_cntF_ext _ (fun _ => rfl) c L hL]
  apply List.countP_congr
  intro j hj
  obtain ⟨h1, h2⟩ := hb j (List.mem_range.1 hj)
  cases h : c.getD j zero <;> simp [litV, h1, h2]

theorem mor_neg_not_mem_R (L : ℕ) (c : List SatSym) : neg ∉ mor_R L c := by
  unfold mor_R posPart negPart
  simp only [List.mem_append, List.mem_map, List.mem_replicate, not_or]
  refine ⟨⟨?_, ?_⟩, by simp⟩ <;> rintro ⟨j, -, e⟩ <;> split_ifs at e

theorem mor_sep_not_mem_R (L : ℕ) (c : List SatSym) : sep ∉ mor_R L c := by
  unfold mor_R posPart negPart
  simp only [List.mem_append, List.mem_map, List.mem_replicate, not_or]
  refine ⟨⟨?_, ?_⟩, by simp⟩ <;> rintro ⟨j, -, e⟩ <;> split_ifs at e

theorem mor_onesRow_mem (n : ℕ) (S : ℕ → Prop) [DecidablePred S] {s : SatSym}
    (h : s ∈ onesRow n S) : s = pos ∨ s = zero := by
  unfold onesRow at h
  simp only [List.mem_map] at h
  obtain ⟨k, -, rfl⟩ := h
  split_ifs <;> simp

/-- A row with `pos` at three distinct columns `< n`. -/
theorem mor_ones3 (a : ℕ → Bool) (n p q r : ℕ) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : p < n) (hq : q < n) (hr : r < n) :
    ((onesRow n fun k => k = p ∨ k = q ∨ k = r).filter (· ≠ zero)).length = 3 ∧
      nTrue a (onesRow n fun k => k = p ∨ k = q ∨ k = r) =
        (a p).toNat + (a q).toNat + (a r).toNat := by
  have e : (onesRow n fun k => k = p ∨ k = q ∨ k = r) =
      litRow n [(p, false), (q, false), (r, false)] := by
    rw [oir_litRow_eq]
    unfold onesRow
    apply List.map_congr_left
    intro k _
    rw [oir_sym3 p q r false false false hpq hpr hqr k]
    by_cases e1 : k = p <;> by_cases e2 : k = q <;> by_cases e3 : k = r <;>
      simp [e1, e2, e3, oir_lsym]
  rw [e]
  have := oir_row a n p q r false false false hpq hpr hqr hp hq hr
  simpa [oir_lv] using this

end Pnp.Karp.MonoOIT
