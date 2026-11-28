import Pnp.Karp.OneInThreeRedRow

/-!
# ONE-IN-THREE 3SAT: correctness of the reduction

`sat_iff_oi : SATLang w ↔ OILang (oiI w)`.  For a word `x` with `Is3 x` (`oir_main`):

* every output clause is a row of three literals on distinct variables (`oir_three`);
* forward: extend a satisfying assignment `a` on the fresh variables of clause `k` by the explicit
  gadget solution `oir_F` of the slot values (pads false, `g = true`, `h = false`);
* backward: the pad clauses force the pads false, the gadget forces a true slot, which is then a
  true literal of the clause.
-/

namespace Pnp.Karp.OneInThree

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-! ## Literal positions and slots -/

theorem oir_mem_litPos {c : List SatSym} {j : ℕ} :
    j ∈ litPos c ↔ j < c.length ∧ c.getD j zero ≠ zero := by
  simp [litPos]

theorem oir_length_litPos (c : List SatSym) :
    (litPos c).length = (c.filter (· ≠ zero)).length := by
  have e : (List.range c.length).map (fun j => c.getD j zero) = c :=
    List.ext_getElem (by simp) (fun i h1 h2 => by simp [h2])
  conv_rhs => rw [← e]
  rw [List.filter_map, List.length_map]
  rfl

theorem oir_slot_lit (L k : ℕ) (c : List SatSym) (t : ℕ) (ht : t < (litPos c).length) :
    slot L k c t = ((litPos c)[t], decide (c.getD (litPos c)[t] zero = neg)) := by
  simp [slot, ht]

theorem oir_slot_pad (L k : ℕ) (c : List SatSym) (t : ℕ) (ht : ¬ t < (litPos c).length) :
    slot L k c t = (L + 13 * k + 4 + 3 * t, false) := by
  simp [slot, ht]

theorem oir_slot_var (L k : ℕ) (c : List SatSym) (t : ℕ) (hc : c.length < L) :
    (slot L k c t).1 < L ∨ (slot L k c t).1 = L + 13 * k + 4 + 3 * t := by
  by_cases ht : t < (litPos c).length
  · left
    rw [oir_slot_lit L k c t ht]
    have := (oir_mem_litPos.1 (List.getElem_mem ht)).1
    simp only; omega
  · right; rw [oir_slot_pad L k c t ht]

/-- A literal slot is true iff its symbol is a true literal of the clause. -/
theorem oir_lv_slot_lit (a : ℕ → Bool) (L k : ℕ) (c : List SatSym) (hc : sep ∉ c) (t : ℕ)
    (ht : t < (litPos c).length) :
    (oir_lv a (slot L k c t) = true ↔ litTrue a (litPos c)[t] (c.getD (litPos c)[t] zero)) := by
  rw [oir_slot_lit L k c t ht]
  have hm := oir_mem_litPos.1 (List.getElem_mem ht)
  generalize (litPos c)[t] = p at hm ⊢
  have hs : c.getD p zero ≠ sep := by
    rw [List.getD_eq_getElem _ _ hm.1]
    intro e; exact hc (e ▸ List.getElem_mem hm.1)
  have hz := hm.2
  generalize c.getD p zero = s at hs hz ⊢
  cases s <;> simp_all [oir_lv, litTrue]

/-! ## Clauses of `oiT x` -/

theorem oir_clauses_oiT (x : List SatSym) :
    clauses (oiT x) = (List.range (clauses x).length).flatMap fun k =>
      (gadget (Pnp.Karp.Ham.NV x) k ((clauses x).getD k [])).map
        (litRow (Pnp.Karp.Ham.NV x + 13 * (clauses x).length)) := by
  unfold oiT
  refine clauses_flatMap _ ?_
  intro c hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨k, -, ls, -, rfl⟩ := hc
  exact oir_sep_not_mem _ _

theorem oir_len_lt : ∀ (C : List (List SatSym)) (c : List SatSym), c ∈ C →
    c.length < (C.flatMap (· ++ [sep])).length + 1
  | [], c, h => absurd h (by simp)
  | d :: C, c, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.length_append, List.length_singleton]; omega
    · have := oir_len_lt C c h; omega

theorem oir_getD_len (x : List SatSym) (k : ℕ) :
    ((clauses x).getD k []).length < Pnp.Karp.Ham.NV x := by
  unfold Pnp.Karp.Ham.NV Pnp.Karp.Clique.trunc
  by_cases hk : k < (clauses x).length
  · rw [List.getD_eq_getElem _ _ hk]
    exact oir_len_lt _ _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

/-! ## The gadget rows -/

/-- First pad clause of slot `t`. -/
def oir_p1 (L k t : ℕ) : List Lit :=
  [(L + 13 * k + 4 + 3 * t, false), (L + 13 * k + 4 + 3 * t + 1, false),
    (L + 13 * k + 4 + 3 * t + 2, false)]

/-- Second pad clause of slot `t`. -/
def oir_p2 (L k t : ℕ) : List Lit :=
  [(L + 13 * k + 4 + 3 * t, false), (L + 13 * k + 4 + 3 * t + 1, true),
    (L + 13 * k + 4 + 3 * t + 2, true)]

theorem oir_mem_padCl {L k : ℕ} {c : List SatSym} {t : ℕ} {ls : List Lit} :
    ls ∈ padCl L k c t ↔ ¬ t < (litPos c).length ∧ (ls = oir_p1 L k t ∨ ls = oir_p2 L k t) := by
  unfold padCl
  split_ifs with h
  · simp [h]
  · simp [h, oir_p1, oir_p2]

theorem oir_mem_gadget {L k : ℕ} {c : List SatSym} {ls : List Lit} :
    ls ∈ gadget L k c ↔ ls ∈ padCl L k c 0 ∨ ls ∈ padCl L k c 1 ∨ ls ∈ padCl L k c 2 ∨
      ls = [nLit (slot L k c 0), (L + 13 * k, false), (L + 13 * k + 1, false)] ∨
      ls = [(L + 13 * k + 1, false), slot L k c 1, (L + 13 * k + 2, false)] ∨
      ls = [(L + 13 * k + 2, false), (L + 13 * k + 3, false), nLit (slot L k c 2)] := by
  simp [gadget]

section rows

variable (a : ℕ → Bool) {L M k : ℕ} (hk : k < M)
include hk

theorem oir_p1_spec {t : ℕ} (ht : t < 3) :
    ((litRow (L + 13 * M) (oir_p1 L k t)).filter (· ≠ zero)).length = 3 ∧
      nTrue a (litRow (L + 13 * M) (oir_p1 L k t)) =
        (a (L + 13 * k + 4 + 3 * t)).toNat + (a (L + 13 * k + 4 + 3 * t + 1)).toNat +
          (a (L + 13 * k + 4 + 3 * t + 2)).toNat := by
  have := oir_row a (L + 13 * M) (L + 13 * k + 4 + 3 * t) (L + 13 * k + 4 + 3 * t + 1) (L + 13 * k + 4 + 3 * t + 2) false false false (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simpa [oir_lv, oir_p1] using this

theorem oir_p2_spec {t : ℕ} (ht : t < 3) :
    ((litRow (L + 13 * M) (oir_p2 L k t)).filter (· ≠ zero)).length = 3 ∧
      nTrue a (litRow (L + 13 * M) (oir_p2 L k t)) =
        (a (L + 13 * k + 4 + 3 * t)).toNat + (!a (L + 13 * k + 4 + 3 * t + 1)).toNat +
          (!a (L + 13 * k + 4 + 3 * t + 2)).toNat := by
  have := oir_row a (L + 13 * M) (L + 13 * k + 4 + 3 * t) (L + 13 * k + 4 + 3 * t + 1) (L + 13 * k + 4 + 3 * t + 2) false true true (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simpa [oir_lv, oir_p2] using this

variable {c : List SatSym} (hc : c.length < L)
include hc

theorem oir_g1_spec :
    ((litRow (L + 13 * M) [nLit (slot L k c 0), (L + 13 * k, false),
        (L + 13 * k + 1, false)]).filter (· ≠ zero)).length = 3 ∧
      nTrue a (litRow (L + 13 * M) [nLit (slot L k c 0), (L + 13 * k, false),
        (L + 13 * k + 1, false)]) =
        (!oir_lv a (slot L k c 0)).toNat + (a (L + 13 * k)).toNat +
          (a (L + 13 * k + 1)).toNat := by
  rw [← oir_lv_nLit]
  have hv : (nLit (slot L k c 0)).1 < L ∨ (nLit (slot L k c 0)).1 = L + 13 * k + 4 + 3 * 0 :=
    oir_slot_var L k c 0 hc
  generalize nLit (slot L k c 0) = s at hv ⊢
  obtain ⟨v, b⟩ := s
  simp only at hv
  have := oir_row a (L + 13 * M) v (L + 13 * k) (L + 13 * k + 1) b false false (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simpa [oir_lv] using this

theorem oir_g2_spec :
    ((litRow (L + 13 * M) [(L + 13 * k + 1, false), slot L k c 1,
        (L + 13 * k + 2, false)]).filter (· ≠ zero)).length = 3 ∧
      nTrue a (litRow (L + 13 * M) [(L + 13 * k + 1, false), slot L k c 1,
        (L + 13 * k + 2, false)]) =
        (a (L + 13 * k + 1)).toNat + (oir_lv a (slot L k c 1)).toNat +
          (a (L + 13 * k + 2)).toNat := by
  have hv := oir_slot_var L k c 1 hc
  generalize slot L k c 1 = s at hv ⊢
  obtain ⟨v, b⟩ := s
  simp only at hv
  have := oir_row a (L + 13 * M) (L + 13 * k + 1) v (L + 13 * k + 2) false b false (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simpa [oir_lv] using this

theorem oir_g3_spec :
    ((litRow (L + 13 * M) [(L + 13 * k + 2, false), (L + 13 * k + 3, false),
        nLit (slot L k c 2)]).filter (· ≠ zero)).length = 3 ∧
      nTrue a (litRow (L + 13 * M) [(L + 13 * k + 2, false), (L + 13 * k + 3, false),
        nLit (slot L k c 2)]) =
        (a (L + 13 * k + 2)).toNat + (a (L + 13 * k + 3)).toNat +
          (!oir_lv a (slot L k c 2)).toNat := by
  rw [← oir_lv_nLit]
  have hv : (nLit (slot L k c 2)).1 < L ∨ (nLit (slot L k c 2)).1 = L + 13 * k + 4 + 3 * 2 :=
    oir_slot_var L k c 2 hc
  generalize nLit (slot L k c 2) = s at hv ⊢
  obtain ⟨v, b⟩ := s
  simp only at hv
  have := oir_row a (L + 13 * M) (L + 13 * k + 2) (L + 13 * k + 3) v false false b (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simpa [oir_lv] using this

/-- Every gadget row has exactly three literals. -/
theorem oir_three (ls : List Lit) (hls : ls ∈ gadget L k c) :
    ((litRow (L + 13 * M) ls).filter (· ≠ zero)).length = 3 := by
  rw [oir_mem_gadget] at hls
  rcases hls with h | h | h | rfl | rfl | rfl
  all_goals first
    | exact (oir_g1_spec (fun _ => false) hk hc).1
    | exact (oir_g2_spec (fun _ => false) hk hc).1
    | exact (oir_g3_spec (fun _ => false) hk hc).1
    | (obtain ⟨-, rfl | rfl⟩ := oir_mem_padCl.1 h
       · exact (oir_p1_spec (fun _ => false) hk (by norm_num)).1
       · exact (oir_p2_spec (fun _ => false) hk (by norm_num)).1)

end rows

/-! ## The extended assignment -/

/-- The gadget solution on the fresh variables `L + 13 k + i` from the slot values. -/
def oir_F (s0 s1 s2 : Bool) (i : ℕ) : Bool :=
  if i = 0 then s1 && s0 else if i = 1 then !s1 && s0 else if i = 2 then !s1 && !s0 && s2
  else if i = 3 then s2 && (s1 || s0) else (i == 5 || i == 8 || i == 11)

/-- `a` on the original variables, the gadget solution of the slot values `sv k` elsewhere. -/
def oir_ext (a : ℕ → Bool) (L : ℕ) (sv : ℕ → ℕ → Bool) (v : ℕ) : Bool :=
  if v < L then a v
  else oir_F (sv ((v - L) / 13) 0) (sv ((v - L) / 13) 1) (sv ((v - L) / 13) 2) ((v - L) % 13)

theorem oir_ext_fresh (a : ℕ → Bool) (L : ℕ) (sv : ℕ → ℕ → Bool) {v k i : ℕ}
    (hv : v = L + 13 * k + i) (hi : i < 13) :
    oir_ext a L sv v = oir_F (sv k 0) (sv k 1) (sv k 2) i := by
  have e1 : (v - L) / 13 = k := by omega
  have e2 : (v - L) % 13 = i := by omega
  rw [oir_ext, if_neg (by omega), e1, e2]

/-! ## The two directions -/

theorem oir_fwd (x : List SatSym) (hx : Is3 x) (hs : SATLang x) : OILang (oiT x) := by
  obtain ⟨a, ha⟩ := (clauses_sat_iff x).1 hs
  set C := clauses x with hC
  set L := Pnp.Karp.Ham.NV x with hL
  have hcl : ∀ k, (C.getD k []).length < L := fun k => oir_getD_len x k
  let sv : ℕ → ℕ → Bool := fun k t =>
    if t < (litPos (C.getD k [])).length then oir_lv a (slot L k (C.getD k []) t) else false
  let a' := oir_ext a L sv
  have hF : ∀ k i, i < 13 → ∀ v, v = L + 13 * k + i →
      a' v = oir_F (sv k 0) (sv k 1) (sv k 2) i :=
    fun k i hi v hv => oir_ext_fresh a L sv hv hi
  have hslot : ∀ k t, t < 3 → oir_lv a' (slot L k (C.getD k []) t) = sv k t := by
    intro k t ht
    by_cases ht' : t < (litPos (C.getD k [])).length
    · simp only [sv, if_pos ht']
      have hv := oir_slot_var L k (C.getD k []) t (hcl k)
      rcases hv with hv | hv
      · generalize slot L k (C.getD k []) t = s at hv ⊢
        obtain ⟨v, b⟩ := s
        simp only at hv
        simp [oir_lv, a', oir_ext, hv]
      · have := (oir_mem_litPos.1 (List.getElem_mem ht')).1
        have := hcl k
        rw [oir_slot_lit _ _ _ _ ht'] at hv
        simp only at hv
        omega
    · simp only [sv, if_neg ht', oir_slot_pad _ _ _ _ ht', oir_lv, Bool.xor_false]
      rw [hF k (4 + 3 * t) (by omega) _ (by omega)]
      interval_cases t <;> simp [oir_F]
  have hsat : ∀ k < C.length, (sv k 0 || sv k 1 || sv k 2) = true := by
    intro k hk
    have hmem : C.getD k [] ∈ C := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨j, hj, hlt⟩ := ha _ hmem
    have hz : (C.getD k []).getD j zero ≠ zero := by
      intro e; rw [e] at hlt; exact hlt
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 (oir_mem_litPos.2 ⟨hj, hz⟩)
    have h3 : (litPos (C.getD k [])).length ≤ 3 := by
      rw [oir_length_litPos]; exact hx _ hmem
    have hsep : sep ∉ C.getD k [] := Pnp.Karp.Clique.sep_not_mem_clauses x _ hmem
    have hv : sv k t = true := by
      simp only [sv, if_pos ht]
      exact (oir_lv_slot_lit a L k _ hsep t ht).2 hlt
    have : t < 3 := by omega
    interval_cases t <;> simp [hv]
  refine ⟨?_, a', ?_⟩
  · intro row hrow
    rw [oir_clauses_oiT, ← hC, ← hL] at hrow
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
    obtain ⟨k, hk, ls, hls, rfl⟩ := hrow
    exact oir_three hk (hcl k) ls hls
  · intro row hrow
    rw [oir_clauses_oiT, ← hC, ← hL] at hrow
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
    obtain ⟨k, hk, ls, hls, rfl⟩ := hrow
    have hsk := hsat k hk
    have hp1 : ∀ t, t < 3 → nTrue a' (litRow (L + 13 * C.length) (oir_p1 L k t)) = 1 := by
      intro t ht
      rw [(oir_p1_spec a' hk ht).2, hF k (4 + 3 * t) (by omega) _ (by omega),
        hF k (5 + 3 * t) (by omega) _ (by omega), hF k (6 + 3 * t) (by omega) _ (by omega)]
      interval_cases t <;> simp [oir_F]
    have hp2 : ∀ t, t < 3 → nTrue a' (litRow (L + 13 * C.length) (oir_p2 L k t)) = 1 := by
      intro t ht
      rw [(oir_p2_spec a' hk ht).2, hF k (4 + 3 * t) (by omega) _ (by omega),
        hF k (5 + 3 * t) (by omega) _ (by omega), hF k (6 + 3 * t) (by omega) _ (by omega)]
      interval_cases t <;> simp [oir_F]
    rw [oir_mem_gadget] at hls
    rcases hls with h | h | h | rfl | rfl | rfl
    · obtain ⟨-, rfl | rfl⟩ := oir_mem_padCl.1 h
      · exact hp1 0 (by norm_num)
      · exact hp2 0 (by norm_num)
    · obtain ⟨-, rfl | rfl⟩ := oir_mem_padCl.1 h
      · exact hp1 1 (by norm_num)
      · exact hp2 1 (by norm_num)
    · obtain ⟨-, rfl | rfl⟩ := oir_mem_padCl.1 h
      · exact hp1 2 (by norm_num)
      · exact hp2 2 (by norm_num)
    · rw [(oir_g1_spec a' hk (hcl k)).2, hslot k 0 (by norm_num),
        hF k 0 (by norm_num) _ (by omega), hF k 1 (by norm_num) _ (by omega)]
      revert hsk
      cases sv k 0 <;> cases sv k 1 <;> cases sv k 2 <;> simp [oir_F]
    · rw [(oir_g2_spec a' hk (hcl k)).2, hslot k 1 (by norm_num),
        hF k 1 (by norm_num) _ (by omega), hF k 2 (by norm_num) _ (by omega)]
      revert hsk
      cases sv k 0 <;> cases sv k 1 <;> cases sv k 2 <;> simp [oir_F]
    · rw [(oir_g3_spec a' hk (hcl k)).2, hslot k 2 (by norm_num),
        hF k 2 (by norm_num) _ (by omega), hF k 3 (by norm_num) _ (by omega)]
      revert hsk
      cases sv k 0 <;> cases sv k 1 <;> cases sv k 2 <;> simp [oir_F]

theorem oir_bwd (x : List SatSym) (h : OILang (oiT x)) : SATLang x := by
  obtain ⟨-, a, ha⟩ := h
  rw [oir_clauses_oiT] at ha
  refine (clauses_sat_iff x).2 ⟨a, fun c hc => ?_⟩
  set C := clauses x with hC
  set L := Pnp.Karp.Ham.NV x with hL
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  have hck : C.getD k [] = C[k] := List.getD_eq_getElem _ _ hk
  have hcl : C[k].length < L := hck ▸ oir_getD_len x k
  have hsep : sep ∉ C[k] := Pnp.Karp.Clique.sep_not_mem_clauses x _ hc
  have hrow : ∀ ls ∈ gadget L k C[k], nTrue a (litRow (L + 13 * C.length) ls) = 1 := by
    intro ls hls
    apply ha
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, hk, ls, hck ▸ hls, rfl⟩
  have hm : ∀ t, t < 3 → ∀ ls ∈ padCl L k C[k] t, ls ∈ gadget L k C[k] := by
    intro t ht ls h
    rw [oir_mem_gadget]
    interval_cases t <;> simp [h]
  have hpad : ∀ t, t < 3 → ¬ t < (litPos C[k]).length → oir_lv a (slot L k C[k] t) = false := by
    intro t ht ht'
    have h1 := hrow _ (hm t ht _ (oir_mem_padCl.2 ⟨ht', Or.inl rfl⟩))
    have h2 := hrow _ (hm t ht _ (oir_mem_padCl.2 ⟨ht', Or.inr rfl⟩))
    rw [(oir_p1_spec a hk ht).2] at h1
    rw [(oir_p2_spec a hk ht).2] at h2
    rw [oir_slot_pad _ _ _ _ ht']
    simp only [oir_lv, Bool.xor_false]
    revert h1 h2
    cases a (L + 13 * k + 4 + 3 * t) <;> cases a (L + 13 * k + 4 + 3 * t + 1) <;>
      cases a (L + 13 * k + 4 + 3 * t + 2) <;> simp
  have e1 := hrow [nLit (slot L k C[k] 0), (L + 13 * k, false), (L + 13 * k + 1, false)]
    (by rw [oir_mem_gadget]; simp)
  rw [(oir_g1_spec a hk hcl).2] at e1
  have e2 := hrow [(L + 13 * k + 1, false), slot L k C[k] 1, (L + 13 * k + 2, false)]
    (by rw [oir_mem_gadget]; simp)
  rw [(oir_g2_spec a hk hcl).2] at e2
  have e3 := hrow [(L + 13 * k + 2, false), (L + 13 * k + 3, false), nLit (slot L k C[k] 2)]
    (by rw [oir_mem_gadget]; simp)
  rw [(oir_g3_spec a hk hcl).2] at e3
  have hex : ∃ t, t < 3 ∧ oir_lv a (slot L k C[k] t) = true := by
    revert e1 e2 e3
    cases h0 : oir_lv a (slot L k C[k] 0) <;> cases h1 : oir_lv a (slot L k C[k] 1) <;>
      cases h2 : oir_lv a (slot L k C[k] 2) <;>
      cases a (L + 13 * k) <;> cases a (L + 13 * k + 1) <;> cases a (L + 13 * k + 2) <;>
      cases a (L + 13 * k + 3) <;> simp
    all_goals first
      | exact ⟨0, by norm_num, h0⟩
      | exact ⟨1, by norm_num, h1⟩
      | exact ⟨2, by norm_num, h2⟩
  obtain ⟨t, ht, hv⟩ := hex
  by_cases ht' : t < (litPos C[k]).length
  · exact ⟨_, (oir_mem_litPos.1 (List.getElem_mem ht')).1,
      (oir_lv_slot_lit a L k _ hsep t ht').1 hv⟩
  · rw [hpad t ht ht'] at hv
    exact absurd hv (by simp)

/-- Correctness for every word with at most three literals per clause. -/
theorem oir_main (x : List SatSym) (hx : Is3 x) : SATLang x ↔ OILang (oiT x) :=
  ⟨oir_fwd x hx, oir_bwd x⟩

/-- **Correctness of the reduction** SAT → ONE-IN-THREE 3SAT. -/
theorem sat_iff_oi (w : List SatSym) : SATLang w ↔ OILang (oiI w) :=
  (sat_red_iff w).symm.trans (oir_main (red w) (is3_red w))

end Pnp.Karp.OneInThree
