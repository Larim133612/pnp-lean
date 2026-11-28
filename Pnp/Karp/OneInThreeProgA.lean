import Pnp.Karp.OneInThree

/-!
# ONE-IN-THREE 3SAT reduction program, part 1: the output in program form

`oip_out` describes the output of the program `oip_cmd` (`Pnp/Karp/OneInThreeProg.lean`): for
every clause `c` (index `k`) the rows `oip_rowO`, each one being `oip_sel f u c` (the clause
`c` with all symbols but its `u`-th literal replaced by `zero`, flipped if `f`; nothing kept for
`u = 0`), `zero^(L - |c|)`, `zero^(13 k)`, a constant pattern of length `13`, `zero^(13 (M-k-1))`
and `sep`.  `oip_oiT`: this is `oiT x`.
-/

namespace Pnp.Karp.OneInThree

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-! ## Selection of one literal of a clause -/

/-- Complement of a literal symbol. -/
def oip_sw : SatSym → SatSym
  | pos => neg
  | neg => pos
  | s => s

/-- Complement if `f`. -/
def oip_fl (f : Bool) (s : SatSym) : SatSym := if f then oip_sw s else s

/-- Keep only the `u`-th literal (counted from `1`; `u = 0`: none) of a clause. -/
def oip_sel (f : Bool) : ℕ → List SatSym → List SatSym
  | _, [] => []
  | u, s :: r => if s = zero then zero :: oip_sel f u r
      else if u = 1 then oip_fl f s :: oip_sel f 0 r else zero :: oip_sel f (u - 1) r

theorem oip_sel_zero (f : Bool) : ∀ c : List SatSym, oip_sel f 0 c = List.replicate c.length zero
  | [] => rfl
  | s :: r => by
    by_cases hs : s = zero <;> simp [oip_sel, hs, oip_sel_zero f r, List.replicate_succ]

theorem oip_litPos_cons (s : SatSym) (r : List SatSym) :
    litPos (s :: r) = (if s = zero then [] else [0]) ++ (litPos r).map (· + 1) := by
  unfold litPos
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have e : ((fun j => decide ((s :: r).getD j zero ≠ zero)) ∘ Nat.succ) =
      fun j => decide (r.getD j zero ≠ zero) := by
    funext j; simp
  rw [e]
  by_cases hs : s = zero <;> simp [hs]

theorem oip_length_litPos : ∀ c : List SatSym, (litPos c).length = c.countP (· ≠ zero)
  | [] => rfl
  | s :: r => by
    rw [oip_litPos_cons, List.countP_cons, ← oip_length_litPos r]
    by_cases hs : s = zero <;> simp [hs]

theorem oip_sel_succ (f : Bool) : ∀ (c : List SatSym) (t : ℕ), oip_sel f (t + 1) c =
    (List.range c.length).map fun p =>
      if (litPos c)[t]? = some p then oip_fl f (c.getD p zero) else zero
  | [], t => rfl
  | s :: r, t => by
    rw [oip_litPos_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    by_cases hs : s = zero
    · simp only [oip_sel, hs, if_true, List.nil_append, List.getElem?_map]
      rw [oip_sel_succ f r t]
      congr 1
      · cases (litPos r)[t]? <;> simp
      · apply List.map_congr_left; intro p _
        cases h : (litPos r)[t]? <;> simp
    · rcases t with _ | t
      · simp only [oip_sel, hs, if_false, if_true, List.singleton_append, List.getElem?_cons_zero,
          List.getD_cons_zero, oip_sel_zero]
        congr 1
        rw [show List.replicate r.length zero = (List.range r.length).map (fun _ => zero) by simp]
        apply List.map_congr_left; intro p _; simp
      · simp only [oip_sel, hs, if_false, show t + 1 + 1 ≠ 1 by omega,
          show t + 1 + 1 - 1 = t + 1 by omega, List.singleton_append,
          List.getElem?_cons_succ, List.getElem?_map]
        rw [oip_sel_succ f r t]
        congr 1
        · cases (litPos r)[t]? <;> simp
        · apply List.map_congr_left; intro p _
          cases h : (litPos r)[t]? <;> simp


/-! ## Rows of literals -/

/-- The symbol at position `p` of `litRow _ ls`. -/
def oip_sy (ls : List Lit) (p : ℕ) : SatSym :=
  if (p, false) ∈ ls then pos else if (p, true) ∈ ls then neg else zero

theorem oip_litRow_eq (n : ℕ) (ls : List Lit) : litRow n ls = (List.range n).map (oip_sy ls) :=
  rfl

theorem oip_litRow_congr {n : ℕ} {ls ls' : List Lit} (h : ∀ p < n, ∀ b, (p, b) ∈ ls ↔ (p, b) ∈ ls') :
    litRow n ls = litRow n ls' := by
  unfold litRow; apply List.map_congr_left; intro p hp
  rw [List.mem_range] at hp; simp only [h p hp false, h p hp true]

theorem oip_litRow_nil (n : ℕ) : litRow n [] = List.replicate n zero := by simp [litRow]

theorem oip_litRow_one (n v : ℕ) (g : Bool) : litRow n [(v, g)] =
    (List.range n).map fun p => if p = v then (if g then neg else pos) else zero := by
  unfold litRow; apply List.map_congr_left; intro p _
  cases g <;> by_cases hp : p = v <;> simp [hp]

theorem oip_mem_litPos {c : List SatSym} {v : ℕ} (h : v ∈ litPos c) :
    v < c.length ∧ c.getD v zero ≠ zero := by
  simpa [litPos] using h

theorem oip_slot_lt (L k : ℕ) {c : List SatSym} {t : ℕ} (ht : t < (litPos c).length) :
    (slot L k c t).1 < c.length := by
  rw [slot, dif_pos ht]; exact (oip_mem_litPos (List.getElem_mem ht)).1

theorem oip_slot_sel (L k : ℕ) {c : List SatSym} (hc : sep ∉ c) {t : ℕ}
    (ht : t < (litPos c).length) (f : Bool) :
    litRow c.length [if f then nLit (slot L k c t) else slot L k c t] = oip_sel f (t + 1) c := by
  rw [oip_sel_succ, slot, dif_pos ht]
  obtain ⟨hv, hz⟩ := oip_mem_litPos (List.getElem_mem ht)
  rw [List.getElem?_eq_getElem ht]
  set v := (litPos c)[t]
  have hsep : c.getD v zero ≠ sep := by
    rw [List.getD_eq_getElem _ _ hv]; intro e; exact hc (e ▸ List.getElem_mem hv)
  have key : ∀ g : Bool, litRow c.length [(v, g)] = (List.range c.length).map fun p =>
      if some v = some p then (if g then neg else pos) else zero := by
    intro g; rw [oip_litRow_one]; apply List.map_congr_left; intro p _
    by_cases hp : p = v
    · subst hp; simp
    · simp [hp, Ne.symm hp]
  have goal : ∀ g : Bool, (g = if f then !decide (c.getD v zero = neg)
      else decide (c.getD v zero = neg)) → litRow c.length [(v, g)] =
      (List.range c.length).map fun p =>
        if some v = some p then oip_fl f (c.getD p zero) else zero := by
    intro g hg; rw [key]; apply List.map_congr_left; intro p _
    by_cases hp : v = p
    · subst hp
      generalize c.getD v zero = s at hz hsep hg
      subst hg
      cases s <;> cases f <;> simp_all [oip_fl, oip_sw]
    · simp [hp]
  cases f <;> simp only [nLit, if_true, if_false, Bool.false_eq_true] <;> exact goal _ (by simp)

/-- `litRow` of literals `lo` (variables `< a`) and `hi` (variables in `[b, b + 13)`). -/
theorem oip_split (lo hi : List Lit) (a D P S b : ℕ) (hb : b = a + D + P)
    (hlo : ∀ l ∈ lo, l.1 < a) (hhi : ∀ l ∈ hi, b ≤ l.1 ∧ l.1 < b + 13) :
    litRow (a + D + P + 13 + S) (lo ++ hi) = litRow a lo ++ List.replicate D zero ++
      List.replicate P zero ++ litRow 13 (hi.map fun l => (l.1 - b, l.2)) ++
      List.replicate S zero := by
  have z : ∀ p, (∀ l ∈ lo ++ hi, l.1 ≠ p) → oip_sy (lo ++ hi) p = zero := by
    intro p hp
    have h1 : (p, false) ∉ lo ++ hi := fun h => hp _ h rfl
    have h2 : (p, true) ∉ lo ++ hi := fun h => hp _ h rfl
    simp only [oip_sy, if_neg h1, if_neg h2]
  have zr : ∀ (n o : ℕ), (∀ i < n, ∀ l ∈ lo ++ hi, l.1 ≠ o + i) →
      (List.range n).map (fun i => oip_sy (lo ++ hi) (o + i)) = List.replicate n zero := by
    intro n o h
    rw [show List.replicate n zero = (List.range n).map (fun _ => zero) by simp]
    apply List.map_congr_left; intro i hi'; exact z _ (h i (List.mem_range.1 hi'))
  rw [oip_litRow_eq, List.range_add, List.range_add, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  · rw [oip_litRow_eq]; apply List.map_congr_left; intro p hp
    rw [List.mem_range] at hp
    have e : ∀ g, (p, g) ∈ lo ++ hi ↔ (p, g) ∈ lo := by
      intro g; rw [List.mem_append]
      constructor
      · rintro (h | h)
        · exact h
        · have := hhi _ h; simp at this; omega
      · exact Or.inl
    simp only [oip_sy, e]
  congr 1
  · exact zr D a fun i _ l hl => by
      rcases List.mem_append.1 hl with h | h
      · have := hlo l h; omega
      · have := hhi l h; omega
  congr 1
  · exact zr P (a + D) fun i _ l hl => by
      rcases List.mem_append.1 hl with h | h
      · have := hlo l h; omega
      · have := hhi l h; omega
  congr 1
  · rw [oip_litRow_eq]; apply List.map_congr_left; intro i hi'
    rw [List.mem_range] at hi'
    have e : ∀ g, (a + D + P + i, g) ∈ lo ++ hi ↔ (i, g) ∈ hi.map fun l => (l.1 - b, l.2) := by
      intro g; rw [List.mem_append, List.mem_map]
      constructor
      · rintro (h | h)
        · have := hlo _ h; simp at this; omega
        · exact ⟨_, h, by simp; omega⟩
      · rintro ⟨l, hl, e⟩
        right
        have := hhi l hl
        obtain ⟨l1, l2⟩ := l
        simp only [Prod.mk.injEq] at e this
        obtain ⟨e1, rfl⟩ := e
        rwa [show a + D + P + i = l1 by omega]
    show oip_sy (lo ++ hi) (a + D + P + i) = oip_sy _ i
    simp only [oip_sy, e]
  · exact zr S (a + D + P + 13) fun i _ l hl => by
      rcases List.mem_append.1 hl with h | h
      · have := hlo l h; omega
      · have := hhi l h; omega


/-! ## The rows of one clause -/

/-- One output row: `oip_sel f u c`, `zero^D`, `zero^P`, the pattern `Pt`, `zero^S`, `sep`. -/
def oip_rowO (c : List SatSym) (D P S : ℕ) (r : ℕ × Bool × List SatSym) : List SatSym :=
  oip_sel r.2.1 r.1 c ++ List.replicate D zero ++ List.replicate P zero ++ r.2.2 ++
    List.replicate S zero ++ [sep]

/-- Patterns of the pad rows of slot `t`. -/
def oip_PP (t : ℕ) : List SatSym :=
  List.replicate (4 + 3 * t) zero ++ [pos, pos, pos] ++ List.replicate (6 - 3 * t) zero
def oip_PN (t : ℕ) : List SatSym :=
  List.replicate (4 + 3 * t) zero ++ [pos, neg, neg] ++ List.replicate (6 - 3 * t) zero

/-- Patterns of the three gadget rows (literal slot / pad slot). -/
def oip_PA : List SatSym := [pos, pos] ++ List.replicate 11 zero
def oip_PA' : List SatSym := [pos, pos, zero, zero, neg] ++ List.replicate 8 zero
def oip_PB : List SatSym := [zero, pos, pos] ++ List.replicate 10 zero
def oip_PB' : List SatSym := [zero, pos, pos, zero, zero, zero, zero, pos] ++ List.replicate 5 zero
def oip_PC : List SatSym := [zero, zero, pos, pos] ++ List.replicate 9 zero
def oip_PC' : List SatSym := [zero, zero, pos, pos] ++ List.replicate 6 zero ++ [neg, zero, zero]

/-- The pad rows of slot `t` (a clause with `n` literals). -/
def oip_padS (t n : ℕ) : List (ℕ × Bool × List SatSym) :=
  if t < n then [] else [(0, false, oip_PP t), (0, false, oip_PN t)]

/-- The row specifications of a clause with `n` literals. -/
def oip_spec (n : ℕ) : List (ℕ × Bool × List SatSym) :=
  oip_padS 0 n ++ oip_padS 1 n ++ oip_padS 2 n ++
    [if 0 < n then (1, true, oip_PA) else (0, false, oip_PA'),
     if 1 < n then (2, false, oip_PB) else (0, false, oip_PB'),
     if 2 < n then (3, true, oip_PC) else (0, false, oip_PC')]

theorem oip_row {c : List SatSym} {D P S NT b : ℕ} (hNT : NT = c.length + D + P + 13 + S)
    (hb : b = c.length + D + P) (ls lo hi : List Lit) (hls : ∀ x, x ∈ ls ↔ x ∈ lo ++ hi)
    (hlo : ∀ l ∈ lo, l.1 < c.length) (hhi : ∀ l ∈ hi, b ≤ l.1 ∧ l.1 < b + 13)
    (u : ℕ) (f : Bool) (Pt : List SatSym) (hsel : litRow c.length lo = oip_sel f u c)
    (hpat : litRow 13 (hi.map fun l => (l.1 - b, l.2)) = Pt) :
    litRow NT ls ++ [sep] = oip_rowO c D P S (u, f, Pt) := by
  rw [oip_litRow_congr (n := NT) (ls' := lo ++ hi) (fun p _ g => hls (p, g)), hNT,
    oip_split lo hi c.length D P S b hb hlo hhi, hsel, hpat]
  simp [oip_rowO]

theorem oip_padRows (L k M : ℕ) {c : List SatSym} (hL : c.length ≤ L) (hk : k < M) {t : ℕ}
    (ht : t < 3) :
    ((padCl L k c t).map (litRow (L + 13 * M))).flatMap (· ++ [sep]) =
      (oip_padS t (litPos c).length).flatMap
        (oip_rowO c (L - c.length) (13 * k) (13 * (M - k - 1))) := by
  have hNT : L + 13 * M = c.length + (L - c.length) + 13 * k + 13 + 13 * (M - k - 1) := by omega
  have hb : L + 13 * k = c.length + (L - c.length) + 13 * k := by omega
  unfold padCl oip_padS
  split_ifs with h
  · rfl
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlo : ∀ l ∈ ([] : List Lit), l.1 < c.length := by simp
    have hz : litRow c.length [] = oip_sel false 0 c := by rw [oip_litRow_nil, oip_sel_zero]
    congr 1
    · refine oip_row hNT hb _ [] _ (fun x => by rw [List.nil_append]) hlo ?_ 0 false _ hz ?_
      · simp; omega
      · have e : ([(L + 13 * k + 4 + 3 * t, false), (L + 13 * k + 4 + 3 * t + 1, false),
            (L + 13 * k + 4 + 3 * t + 2, false)].map fun l : Lit => (l.1 - (L + 13 * k), l.2)) =
            [(4 + 3 * t, false), (5 + 3 * t, false), (6 + 3 * t, false)] := by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
          omega
        rw [e]; interval_cases t <;> decide
    · refine oip_row hNT hb _ [] _ (fun x => by rw [List.nil_append]) hlo ?_ 0 false _ hz ?_
      · simp; omega
      · have e : ([(L + 13 * k + 4 + 3 * t, false), (L + 13 * k + 4 + 3 * t + 1, true),
            (L + 13 * k + 4 + 3 * t + 2, true)].map fun l : Lit => (l.1 - (L + 13 * k), l.2)) =
            [(4 + 3 * t, false), (5 + 3 * t, true), (6 + 3 * t, true)] := by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
          omega
        rw [e]; interval_cases t <;> decide


section Gad
variable (L k M : ℕ) {c : List SatSym} (hc : sep ∉ c) (hL : c.length ≤ L) (hk : k < M)
include hc hL hk

theorem oip_rowA : litRow (L + 13 * M) [nLit (slot L k c 0), (L + 13 * k, false),
      (L + 13 * k + 1, false)] ++ [sep] =
    oip_rowO c (L - c.length) (13 * k) (13 * (M - k - 1))
      (if 0 < (litPos c).length then (1, true, oip_PA) else (0, false, oip_PA')) := by
  have hNT : L + 13 * M = c.length + (L - c.length) + 13 * k + 13 + 13 * (M - k - 1) := by omega
  have hb : L + 13 * k = c.length + (L - c.length) + 13 * k := by omega
  split_ifs with h
  · refine oip_row hNT hb _ [nLit (slot L k c 0)] [(L + 13 * k, false), (L + 13 * k + 1, false)]
      (fun x => Iff.rfl) ?_ ?_ 1 true _ ?_ ?_
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact oip_slot_lt L k h
    · simp
    · simpa using oip_slot_sel L k hc h true
    · have e : ([(L + 13 * k, false), (L + 13 * k + 1, false)].map
          fun l : Lit => (l.1 - (L + 13 * k), l.2)) = [(0, false), (1, false)] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]; omega
      rw [e]; decide
  · have hs : slot L k c 0 = (L + 13 * k + 4 + 3 * 0, false) := by rw [slot, dif_neg h]
    rw [hs]
    refine oip_row hNT hb _ [] _ (fun x => by rw [List.nil_append]) (by simp) ?_ 0 false _
      (by rw [oip_litRow_nil, oip_sel_zero]) ?_
    · simp [nLit]
    · have e : ([nLit (L + 13 * k + 4 + 3 * 0, false), (L + 13 * k, false),
          (L + 13 * k + 1, false)].map fun l : Lit => (l.1 - (L + 13 * k), l.2)) =
          [(4, true), (0, false), (1, false)] := by
        simp only [nLit, Bool.not_false, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
          and_true]
        omega
      rw [e]; decide

theorem oip_rowB : litRow (L + 13 * M) [(L + 13 * k + 1, false), slot L k c 1,
      (L + 13 * k + 2, false)] ++ [sep] =
    oip_rowO c (L - c.length) (13 * k) (13 * (M - k - 1))
      (if 1 < (litPos c).length then (2, false, oip_PB) else (0, false, oip_PB')) := by
  have hNT : L + 13 * M = c.length + (L - c.length) + 13 * k + 13 + 13 * (M - k - 1) := by omega
  have hb : L + 13 * k = c.length + (L - c.length) + 13 * k := by omega
  split_ifs with h
  · refine oip_row hNT hb _ [slot L k c 1] [(L + 13 * k + 1, false), (L + 13 * k + 2, false)]
      (fun x => by simp only [List.mem_cons, List.mem_append, List.not_mem_nil]; tauto) ?_ ?_
      2 false _ ?_ ?_
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact oip_slot_lt L k h
    · simp
    · simpa using oip_slot_sel L k hc h false
    · have e : ([(L + 13 * k + 1, false), (L + 13 * k + 2, false)].map
          fun l : Lit => (l.1 - (L + 13 * k), l.2)) = [(1, false), (2, false)] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]; omega
      rw [e]; decide
  · have hs : slot L k c 1 = (L + 13 * k + 4 + 3 * 1, false) := by rw [slot, dif_neg h]
    rw [hs]
    refine oip_row hNT hb _ [] _ (fun x => by rw [List.nil_append]) (by simp) ?_ 0 false _
      (by rw [oip_litRow_nil, oip_sel_zero]) ?_
    · simp; omega
    · have e : ([(L + 13 * k + 1, false), (L + 13 * k + 4 + 3 * 1, false),
          (L + 13 * k + 2, false)].map fun l : Lit => (l.1 - (L + 13 * k), l.2)) =
          [(1, false), (7, false), (2, false)] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
        omega
      rw [e]; decide

theorem oip_rowC : litRow (L + 13 * M) [(L + 13 * k + 2, false), (L + 13 * k + 3, false),
      nLit (slot L k c 2)] ++ [sep] =
    oip_rowO c (L - c.length) (13 * k) (13 * (M - k - 1))
      (if 2 < (litPos c).length then (3, true, oip_PC) else (0, false, oip_PC')) := by
  have hNT : L + 13 * M = c.length + (L - c.length) + 13 * k + 13 + 13 * (M - k - 1) := by omega
  have hb : L + 13 * k = c.length + (L - c.length) + 13 * k := by omega
  split_ifs with h
  · refine oip_row hNT hb _ [nLit (slot L k c 2)] [(L + 13 * k + 2, false), (L + 13 * k + 3, false)]
      (fun x => by simp only [List.mem_cons, List.mem_append, List.not_mem_nil]; tauto) ?_ ?_
      3 true _ ?_ ?_
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact oip_slot_lt L k h
    · simp
    · simpa using oip_slot_sel L k hc h true
    · have e : ([(L + 13 * k + 2, false), (L + 13 * k + 3, false)].map
          fun l : Lit => (l.1 - (L + 13 * k), l.2)) = [(2, false), (3, false)] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]; omega
      rw [e]; decide
  · have hs : slot L k c 2 = (L + 13 * k + 4 + 3 * 2, false) := by rw [slot, dif_neg h]
    rw [hs]
    refine oip_row hNT hb _ [] _ (fun x => by rw [List.nil_append]) (by simp) ?_ 0 false _
      (by rw [oip_litRow_nil, oip_sel_zero]) ?_
    · simp [nLit]; omega
    · have e : ([(L + 13 * k + 2, false), (L + 13 * k + 3, false),
          nLit (L + 13 * k + 4 + 3 * 2, false)].map fun l : Lit => (l.1 - (L + 13 * k), l.2)) =
          [(2, false), (3, false), (10, true)] := by
        simp only [nLit, Bool.not_false, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
          and_true]
        omega
      rw [e]; decide

theorem oip_gadget :
    ((gadget L k c).map (litRow (L + 13 * M))).flatMap (· ++ [sep]) =
      (oip_spec (litPos c).length).flatMap
        (oip_rowO c (L - c.length) (13 * k) (13 * (M - k - 1))) := by
  unfold gadget oip_spec
  simp only [List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [oip_padRows L k M hL hk (by norm_num), oip_padRows L k M hL hk (by norm_num),
    oip_padRows L k M hL hk (by norm_num), oip_rowA L k M hc hL hk, oip_rowB L k M hc hL hk,
    oip_rowC L k M hc hL hk]

end Gad


/-! ## The whole output -/

/-- The output rows of clause `c` (index `k`). -/
def oip_clO (L M k : ℕ) (c : List SatSym) : List SatSym :=
  (oip_spec (c.countP (· ≠ zero))).flatMap (oip_rowO c (L - c.length) (13 * k) (13 * (M - k - 1)))

/-- The output for the clauses `cs`, the first one with index `k`. -/
def oip_out (L M : ℕ) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | k, c :: cs => oip_clO L M k c ++ oip_out L M (k + 1) cs

theorem oip_out_eq (L M : ℕ) : ∀ (cs : List (List SatSym)) (k : ℕ), oip_out L M k cs =
    (List.range cs.length).flatMap fun i => oip_clO L M (k + i) (cs.getD i [])
  | [], k => rfl
  | c :: cs, k => by
    rw [oip_out, oip_out_eq L M cs (k + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.succ_eq_add_one]
    congr 1
    congr 1; funext i; rw [show k + (i + 1) = k + 1 + i by omega]

theorem oip_len_le : ∀ (L : List (List SatSym)), ∀ r ∈ L,
    r.length + 1 ≤ (L.flatMap (· ++ [sep])).length
  | [], r, h => by simp at h
  | c :: L, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := oip_len_le L r h; simp only [List.flatMap_cons, List.length_append] at this ⊢
      omega

/-- **The ONE-IN-THREE instance in program form.** -/
theorem oip_oiT (x : List SatSym) :
    oiT x = oip_out (Pnp.Karp.Ham.NV x) (clauses x).length 0 (clauses x) := by
  rw [oip_out_eq]
  unfold oiT
  simp only [List.flatMap_assoc, Nat.zero_add]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  have hm : (clauses x).getD i [] ∈ clauses x := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hc := Pnp.Karp.Clique.sep_not_mem_clauses x _ hm
  have hL : ((clauses x).getD i []).length ≤ Pnp.Karp.Ham.NV x := by
    have := oip_len_le _ _ hm
    unfold Pnp.Karp.Ham.NV Pnp.Karp.Clique.trunc; omega
  rw [oip_gadget _ i _ hc hL hi, oip_clO, oip_length_litPos]

end Pnp.Karp.OneInThree
