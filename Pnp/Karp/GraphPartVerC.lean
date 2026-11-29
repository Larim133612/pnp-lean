import Pnp.Karp.GraphPartVerB

/-!
# GRAPH PARTITIONING ∈ NP: the edge loop

The second half of a pass of the verifier of `GPLang` (`Pnp/Karp/GraphPartVer.lean`) walks
along the edge rows (stack `3`, saved on `4`) in groups of three, missing rows read as empty.
For an edge `u, v, ℓ` it looks up the bits of `u` and `v` in the class vector `P` (stack `16`,
`gpv_look`: walk along `P` by the symbols of the row, moving the bits to `17`; the next bit, if
any, is the answer, recorded on `18` resp. `19`; then walk back).  If both ends are vertices
and exactly one lies in the class, the edge is cut and its length is spent from the global
budget `2 J` (stack `9`).  Summed over the classes, every cut edge is counted twice.

* `gpv_cnt`, `gpv_ecost`: the counted edges and their total length;
* `gpv_ex_look`, `gpv_ex_len`, `gpv_ex_edge`, `gpv_ex_eL`.
-/

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Semantics -/

/-- Exactly one of two looked-up bits is set (both must exist). -/
def gpv_cntO : Option Bool → Option Bool → Bool
  | some a, some b => a != b
  | _, _ => false

/-- The edge `u v` is cut by the class vector `P`. -/
def gpv_cnt (P : Str) (u v : ℕ) : Bool := gpv_cntO (P.drop u).head? (P.drop v).head?

/-- The total length of the edges cut by the class vector `P` (rows in groups of three). -/
def gpv_ecost (P : Str) : List (List SatSym) → ℕ
  | [] => 0
  | a :: t => (if gpv_cnt P a.length (t.headD []).length then (t.tail.headD []).length else 0) +
      gpv_ecost P t.tail.tail
termination_by l => l.length
decreasing_by simp; omega

theorem gpv_take_one (L : Str) : L.take 1 = L.head?.toList := by cases L <;> rfl

/-! ## Commands -/

/-- Look up the bit of the vertex given by the next row, record it on `k`. -/
def gpv_look (k : ℕ) : Cmd :=
  .seq (gpv_rowL 3 4 (gpv_mv1 16 17))
    (.seq (.pop 16 .skip (.seq (.push 16 false) (.push k false))
      (.seq (.push 16 true) (.push k true))) (move 17 16))

def gpv_lenX : Cmd := gpv_rowL 3 4 (pushList 20 [])

def gpv_lenY : Cmd := gpv_rowL 3 4 (gpv_bud 9)

/-- Read the length row, spending it iff the edge is cut. -/
def gpv_len : Cmd :=
  .pop 18 (.pop 19 gpv_lenX gpv_lenX gpv_lenX) (.pop 19 gpv_lenX gpv_lenX gpv_lenY)
    (.pop 19 gpv_lenX gpv_lenY gpv_lenX)

def gpv_edge : Cmd := .seq (gpv_look 18) (.seq (gpv_look 19) gpv_len)

def gpv_eB : Cmd := .pop 3 .brk (.seq (.push 3 false) gpv_edge) (.seq (.push 3 true) gpv_edge)

/-- The edge loop. -/
def gpv_eL : Cmd := .loop gpv_eB

/-! ## The look-up -/

theorem gpv_ex_look (k : ℕ) (h3 : k ≠ 3) (h4 : k ≠ 4) (h16 : k ≠ 16) (h17 : k ≠ 17)
    (rows : List (List SatSym)) (σ : ℕ → Str) (hs : ∀ r ∈ rows, sep ∉ r)
    (hE : σ 3 = enc rows) (hQ : σ 17 = []) :
    ExecLe (gpv_look k) σ
      (.norm (update (update (update σ 3 (enc rows.tail)) 4 ((enc (rows.take 1)).reverse ++ σ 4))
        k (((σ 16).drop (rows.headD []).length).take 1 ++ σ k)))
      (8 * (rows.headD []).length + 12) := by
  set u := (rows.headD []).length
  set P := σ 16
  have h1 := gpv_ex_rowsM 3 4 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rows σ hs hE
  set σ1 := update (update (update (update σ 3 (enc rows.tail)) 4
    ((enc (rows.take 1)).reverse ++ σ 4)) 16 (P.drop u)) 17 ((P.take u).reverse ++ σ 17)
  have hl : (P.take u).length ≤ u := List.length_take_le _ _
  set σ3 := update (update σ 3 (enc rows.tail)) 4 ((enc (rows.take 1)).reverse ++ σ 4)
  have hfin : ∀ σ2 : ℕ → Str, σ2 16 = P.drop u → σ2 17 = (P.take u).reverse →
      (∀ j, j ≠ 16 → j ≠ 17 → σ2 j = update σ3 k ((P.drop u).take 1 ++ σ k) j) →
      ExecLe (move 17 16) σ2 (.norm (update σ3 k ((P.drop u).take 1 ++ σ k)))
        (2 * u + 2) := by
    intro σ2 e16 e17 eo
    refine (ExecLe.of (exec_move (by decide) _ σ2 e17)).cast ?_ (by simp only [List.length_reverse]; omega)
    congr 1; funext j
    by_cases j16 : j = 16
    · subst j16; simp [e16, σ3, update_of_ne (Ne.symm h16), P]
    · by_cases j17 : j = 17
      · subst j17; simp [σ3, update_of_ne (Ne.symm h17), hQ]
      · rw [update_of_ne j16, update_of_ne j17, eo j j16 j17]
  rcases hd : P.drop u with _ | ⟨b, L⟩
  · have h2 : ExecLe (.pop 16 .skip (.seq (.push 16 false) (.push k false))
        (.seq (.push 16 true) (.push k true))) σ1 (.norm σ1) 2 :=
      ExecLe.pop_nil (by simp [σ1, hd]) (ExecLe.skip _)
    refine ((h1.seq_norm (h2.seq_norm (hfin σ1 (by simp [σ1, hd]) (by simp [σ1, hQ])
      ?_)))).cast (by simp [hd]) (by omega)
    intro j j16 j17
    simp only [σ1, σ3, update_apply]
    split_ifs <;> simp_all
  · set σ2 := update (update σ1 16 (b :: L)) k (b :: σ1 k)
    have h2 : ExecLe (.pop 16 .skip (.seq (.push 16 false) (.push k false))
        (.seq (.push 16 true) (.push k true))) σ1 (.norm σ2) 3 := by
      refine ExecLe.pop_cons (b := b) (s := L) (by simp [σ1, hd]) ?_
      have e : update σ1 16 L = update σ1 16 L := rfl
      cases b
      · refine ((ExecLe.push 16 false _).seq_norm (ExecLe.push k false _)).cast ?_ le_rfl
        congr 1; funext j; simp only [σ2, update_apply]; split_ifs <;> simp_all
      · refine ((ExecLe.push 16 true _).seq_norm (ExecLe.push k true _)).cast ?_ le_rfl
        congr 1; funext j; simp only [σ2, update_apply]; split_ifs <;> simp_all
    have e1k : σ1 k = σ k := by
      simp [σ1, update_of_ne h17, update_of_ne h16, update_of_ne h4, update_of_ne h3]
    refine ((h1.seq_norm (h2.seq_norm (hfin σ2 ?_ ?_ ?_)))).cast (by simp [hd]) (by omega)
    · simp [σ2, update_of_ne (Ne.symm h16), hd]
    · simp [σ2, update_of_ne (Ne.symm h17), σ1, hQ]
    · intro j j16 j17
      simp only [σ2, σ1, σ3, update_apply, e1k, hd]
      split_ifs <;> simp_all

/-! ## The length row -/

/-- The length spent for an edge with looked-up bits `oa`, `ob` and length row `r`. -/
def gpv_lc (oa ob : Option Bool) (r : List SatSym) : ℕ := if gpv_cntO oa ob then r.length else 0

theorem gpv_ex_lenX (s : GS) (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r)
    (hE : s.E = enc rows) :
    ExecLe gpv_lenX s.st
      (.norm {s with E := enc rows.tail, Es := (enc (rows.take 1)).reverse ++ s.Es}.st)
      (6 * (rows.headD []).length + 5) :=
  (gpv_ex_rowsP 3 4 20 [] (by decide) (by decide) (by decide) rows s.st hs
    (by simpa using hE)).cast (by simp) (by simp; omega)

theorem gpv_ex_lenY (s : GS) (rows : List (List SatSym)) (b : ℕ) (hs : ∀ r ∈ rows, sep ∉ r)
    (hE : s.E = enc rows) (hJ : s.J = List.replicate b true) :
    ExecLe gpv_lenY s.st
      (if (rows.headD []).length ≤ b then
        .norm { s with E := enc rows.tail, Es := (enc (rows.take 1)).reverse ++ s.Es,
                       J := List.replicate (b - (rows.headD []).length) true }.st
      else .halt false)
      (6 * (rows.headD []).length + 5) :=
  (gpv_ex_rowsBud 3 4 9 (by decide) (by decide) (by decide) rows s.st b hs
    (by simpa using hE) (by simpa using hJ)).cast (by split_ifs <;> simp) le_rfl

theorem gpv_ex_len (s : GS) (rows : List (List SatSym)) (b : ℕ) (oa ob : Option Bool)
    (hs : ∀ r ∈ rows, sep ∉ r) (hE : s.E = enc rows) (hJ : s.J = List.replicate b true)
    (hA : s.A = oa.toList) (hF : s.F = ob.toList) :
    ExecLe gpv_len s.st
      (if gpv_lc oa ob (rows.headD []) ≤ b then
        .norm { s with A := [], F := [], E := enc rows.tail,
                       Es := (enc (rows.take 1)).reverse ++ s.Es,
                       J := List.replicate (b - gpv_lc oa ob (rows.headD [])) true }.st
      else .halt false)
      (6 * (rows.headD []).length + 7) := by
  have hX := fun s' : GS => fun h : s'.E = enc rows => gpv_ex_lenX s' rows hs h
  have hY := fun s' : GS => fun h : s'.E = enc rows => fun h' : s'.J = List.replicate b true =>
    gpv_ex_lenY s' rows b hs h h'
  unfold gpv_len
  rcases oa with _ | a <;> rcases ob with _ | c
  · refine (ExecLe.pop_nil (by simpa using hA) (ExecLe.pop_nil (by simpa using hF)
      (hX s hE))).cast ?_ (by omega)
    simp only [gpv_lc, gpv_cntO, Bool.false_eq_true, if_false, Nat.zero_le, if_true, Nat.sub_zero]
    cases s; simp_all
  · refine (ExecLe.pop_nil (by simpa using hA) (ExecLe.pop_same (b := c) (s := [])
      (by simpa using hF) (gpv_cast_st (hX {s with F := []} hE) (by simp)))).cast ?_ (by omega)
    simp only [gpv_lc, gpv_cntO, Bool.false_eq_true, if_false, Nat.zero_le, if_true, Nat.sub_zero]
    cases s; simp_all
  · cases a
    · refine (ExecLe.pop_cons (b := false) (s := []) (by simpa using hA)
        (ExecLe.pop_nil (by simpa using hF) (gpv_cast_st (hX {s with A := []} hE)
          (by simp)))).cast ?_ (by omega)
      simp only [gpv_lc, gpv_cntO, Bool.false_eq_true, if_false, Nat.zero_le, if_true,
        Nat.sub_zero]
      cases s; simp_all
    · refine (ExecLe.pop_cons (b := true) (s := []) (by simpa using hA)
        (ExecLe.pop_nil (by simpa using hF) (gpv_cast_st (hX {s with A := []} hE)
          (by simp)))).cast ?_ (by omega)
      simp only [gpv_lc, gpv_cntO, Bool.false_eq_true, if_false, Nat.zero_le, if_true,
        Nat.sub_zero]
      cases s; simp_all
  · cases a <;> cases c
    · refine (ExecLe.pop_cons (b := false) (s := []) (by simpa using hA)
        (ExecLe.pop_cons (b := false) (s := []) (by simpa using hF)
          (gpv_cast_st (hX {s with A := [], F := []} hE) (by simp)))).cast ?_ (by omega)
      simp only [gpv_lc, gpv_cntO, bne_self_eq_false, Bool.false_eq_true, if_false, Nat.zero_le,
        if_true, Nat.sub_zero]
      cases s; simp_all
    · refine (ExecLe.pop_cons (b := false) (s := []) (by simpa using hA)
        (ExecLe.pop_cons (b := true) (s := []) (by simpa using hF)
          (gpv_cast_st (hY {s with A := [], F := []} hE hJ) (by simp)))).cast ?_ (by omega)
      simp only [gpv_lc, gpv_cntO]
      split_ifs <;> simp_all
    · refine (ExecLe.pop_cons (b := true) (s := []) (by simpa using hA)
        (ExecLe.pop_cons (b := false) (s := []) (by simpa using hF)
          (gpv_cast_st (hY {s with A := [], F := []} hE hJ) (by simp)))).cast ?_ (by omega)
      simp only [gpv_lc, gpv_cntO]
      split_ifs <;> simp_all
    · refine (ExecLe.pop_cons (b := true) (s := []) (by simpa using hA)
        (ExecLe.pop_cons (b := true) (s := []) (by simpa using hF)
          (gpv_cast_st (hX {s with A := [], F := []} hE) (by simp)))).cast ?_ (by omega)
      simp only [gpv_lc, gpv_cntO, bne_self_eq_false, Bool.false_eq_true, if_false, Nat.zero_le,
        if_true, Nat.sub_zero]
      cases s; simp_all

/-! ## One edge -/

/-- The length spent on the first edge of `rows`. -/
def gpv_ec (P : Str) (rows : List (List SatSym)) : ℕ :=
  if gpv_cnt P (rows.headD []).length (rows.tail.headD []).length then
    (rows.tail.tail.headD []).length else 0

/-- The state after the first edge of `rows`. -/
def gpv_eS (s : GS) (rows : List (List SatSym)) (b : ℕ) : GS :=
  { s with E := enc rows.tail.tail.tail,
           Es := (enc (rows.take 3)).reverse ++ s.Es,
           J := List.replicate (b - gpv_ec s.P rows) true }

theorem gpv_mem_tail {rows : List (List SatSym)} (hs : ∀ r ∈ rows, sep ∉ r) :
    ∀ r ∈ rows.tail, sep ∉ r := fun r hr => hs r (List.mem_of_mem_tail hr)

theorem gpv_ex_edge (s : GS) (rows : List (List SatSym)) (b : ℕ) (hs : ∀ r ∈ rows, sep ∉ r)
    (hE : s.E = enc rows) (hQ : s.Q = []) (hA : s.A = []) (hF : s.F = [])
    (hJ : s.J = List.replicate b true) :
    ExecLe gpv_edge s.st
      (if gpv_ec s.P rows ≤ b then .norm (gpv_eS s rows b).st else .halt false)
      (8 * ((rows.headD []).length + (rows.tail.headD []).length +
        (rows.tail.tail.headD []).length) + 38) := by
  set s1 : GS := { s with E := enc rows.tail,
                          Es := (enc (rows.take 1)).reverse ++ s.Es,
                          A := (s.P.drop (rows.headD []).length).take 1 }
  set s2 : GS := { s1 with E := enc rows.tail.tail,
                           Es := (enc (rows.tail.take 1)).reverse ++ s1.Es,
                           F := (s.P.drop (rows.tail.headD []).length).take 1 }
  have h1 : ExecLe (gpv_look 18) s.st (.norm s1.st) (8 * (rows.headD []).length + 12) :=
    (gpv_ex_look 18 (by decide) (by decide) (by decide) (by decide) rows s.st hs
      (by simpa using hE) (by simpa using hQ)).cast (by simp [s1, hA]) le_rfl
  have h2 : ExecLe (gpv_look 19) s1.st (.norm s2.st) (8 * (rows.tail.headD []).length + 12) :=
    (gpv_ex_look 19 (by decide) (by decide) (by decide) (by decide) rows.tail s1.st
      (gpv_mem_tail hs) (by simp [s1]) (by simpa [s1] using hQ)).cast
      (by simp [s1, s2, hF]) le_rfl
  have h3 := gpv_ex_len s2 rows.tail.tail b (s.P.drop (rows.headD []).length).head?
    (s.P.drop (rows.tail.headD []).length).head?
    (gpv_mem_tail (gpv_mem_tail hs)) (by simp [s2]) (by simpa [s2, s1] using hJ)
    (by simp [s2, s1, gpv_take_one]) (by simp [s2, gpv_take_one])
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  have ec : gpv_lc (s.P.drop (rows.headD []).length).head?
      (s.P.drop (rows.tail.headD []).length).head? (rows.tail.tail.headD []) =
      gpv_ec s.P rows := rfl
  rw [ec]
  split_ifs
  · congr 1
    have e3 : rows.take 3 = rows.take 1 ++ (rows.tail.take 1 ++ rows.tail.tail.take 1) := by
      rw [gpv_take_succ rows 2, gpv_take_succ rows.tail 1]
    simp only [gpv_eS, s2, s1, e3, gpv_enc_append, List.reverse_append, List.append_assoc]
    cases s; simp_all
  · rfl

theorem gpv_enc_cons_ne (r : List SatSym) (t : List (List SatSym)) :
    ∃ x l, enc (r :: t) = x :: l := by
  rw [enc_cons]
  cases h : r.flatMap ic with
  | nil => exact ⟨false, _, rfl⟩
  | cons x l => exact ⟨x, _, rfl⟩

theorem gpv_ex_eB (s : GS) (x : Bool) (l : Str) (hE : s.E = x :: l) {r : Res} {T : ℕ}
    (h : ExecLe gpv_edge s.st r T) : ExecLe gpv_eB s.st r (T + 2) := by
  have e : update (update s.st 3 l) 3 (x :: (update s.st 3 l) 3) = s.st := by
    rw [update_idem, update_self, ← hE]; simp
  refine ExecLe.pop_cons (b := x) (s := l) (by simpa using hE) ?_
  cases x
  · exact ((ExecLe.push 3 false _).seq_norm (gpv_cast_st h e)).cast rfl (by omega)
  · exact ((ExecLe.push 3 true _).seq_norm (gpv_cast_st h e)).cast rfl (by omega)

/-! ## The edge loop -/

theorem gpv_ecost_cons (P : Str) (a : List SatSym) (t : List (List SatSym)) :
    gpv_ecost P (a :: t) = gpv_ec P (a :: t) + gpv_ecost P t.tail.tail := by
  rw [gpv_ecost]; rfl

theorem gpv_ex_eL : ∀ (fuel : ℕ) (rows : List (List SatSym)) (s : GS) (b : ℕ),
    rows.length ≤ fuel → (∀ r ∈ rows, sep ∉ r) → s.E = enc rows → s.Q = [] → s.A = [] →
    s.F = [] → s.J = List.replicate b true →
    ExecLe gpv_eL s.st
      (if gpv_ecost s.P rows ≤ b then
        .norm { s with E := [], Es := (enc rows).reverse ++ s.Es,
                       J := List.replicate (b - gpv_ecost s.P rows) true }.st
      else .halt false)
      (8 * (rows.map List.length).sum + 40 * rows.length + 2)
  | fuel, [], s, b, _, _, hE, _, _, _, hJ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hE) (ExecLe.brk _))).cast ?_
      (by simp)
    rw [gpv_ecost, if_pos (Nat.zero_le _)]
    congr 1; cases s; simp_all
  | fuel + 1, a :: t, s, b, hl, hs, hE, hQ, hA, hF, hJ => by
    obtain ⟨x, l, hxl⟩ := gpv_enc_cons_ne a t
    have he := gpv_ex_edge s (a :: t) b hs hE hQ hA hF hJ
    have hb := gpv_ex_eB s x l (hE.trans hxl) he
    have hsum : ((a :: t).map List.length).sum = ((a :: t).headD []).length +
        ((a :: t).tail.headD []).length + ((a :: t).tail.tail.headD []).length +
        (t.tail.tail.map List.length).sum := by
      simp only [List.map_cons, List.sum_cons, List.headD_cons, List.tail_cons]
      rw [gpv_sum_headD t, gpv_sum_headD t.tail]; ring
    have hlen : t.tail.tail.length + 1 ≤ (a :: t).length := by
      simp only [List.length_tail, List.length_cons]; omega
    simp only [List.length_cons] at hl
    rw [gpv_ecost_cons]
    by_cases hc : gpv_ec s.P (a :: t) ≤ b
    · rw [if_pos hc] at hb
      have ih := gpv_ex_eL fuel t.tail.tail (gpv_eS s (a :: t) b) (b - gpv_ec s.P (a :: t))
        (by simp only [List.length_tail]; omega) (gpv_mem_tail (gpv_mem_tail (gpv_mem_tail hs))) rfl
        (by simpa [gpv_eS] using hQ) (by simpa [gpv_eS] using hA) (by simpa [gpv_eS] using hF)
        rfl
      have eP : (gpv_eS s (a :: t) b).P = s.P := rfl
      rw [eP] at ih
      refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [hsum]; omega)
      have e3 : enc (a :: t) = enc ((a :: t).take 3) ++ enc t.tail.tail := by
        rw [← gpv_enc_append]
        congr 1
        rcases t with _ | ⟨b1, _ | ⟨b2, t⟩⟩ <;> rfl
      by_cases hc2 : gpv_ecost s.P t.tail.tail ≤ b - gpv_ec s.P (a :: t)
      · rw [if_pos hc2, if_pos (by omega)]
        congr 1
        simp only [gpv_eS, e3, List.reverse_append, List.append_assoc, Nat.sub_sub]
      · rw [if_neg hc2, if_neg (by omega)]
    · rw [if_neg hc] at hb
      refine (ExecLe.loop_halt hb).cast ?_ (by rw [hsum]; omega)
      rw [if_neg (by omega)]
  | 0, _ :: _, _, _, hl, _, _, _, _, _, _ => by simp at hl

end Pnp.Karp.GraphPart
