import Pnp.Karp.PCS
import Pnp.Karp.POKnapVerA

/-!
# PRECEDENCE CONSTRAINED SCHEDULING ∈ NP: the verifier program, part A

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `mv :: dv :: tasks`, `Pnp/Karp/PCS.lean`) and a certificate `y : List Bool`.

The certificate is read in `D = |dv|` passes (one per time slot) of `N = |tasks|` bits: bit `j`
of pass `s` puts task `j` into slot `s`.  The verifier keeps the *done vector* `A` (stack `11`):
`N` bits (task `j` was selected in an earlier pass) followed by a padding of `Σ |tasks[j]|`
`true` bits, so that `pos` columns `≥ N` of a predecessor row never matter.  In a pass, the
predecessor row of every selected task is checked against the done vector of the start of the
pass (`pkv_cl`, a copy on stack `13`), the selected tasks are counted (stack `14`) and the new
done vector is built (reversed) on stack `12`; at the end of the pass the count is compared with
`m` (stack `15`).  After the last pass all of `A` must be `true`.

Stack layout (`pv_st`): `0`: certificate `R`; `3`: the code of the remaining rows; `7`: the
column bits `Y` of `pkv_clR`; `8`: temporary; `10`: the code of all task rows; `11`: `A`;
`12`: `B`; `13`: `C`; `14`: count; `15`: `m`; `16`: temporary; `17`: remaining passes.
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## Semantics -/

/-- One pass over the task rows (`C`: done vector of the start of the pass). -/
def pv_pass (C : Str) : List (List SatSym) → Str → Str → Str → ℕ → Option (Str × Str × Str × ℕ)
  | [], R, A, B, k => some (R, A, B, k)
  | r :: rows, R, A, B, k =>
    if R.headD false then
      (if pkv_cl r C then pv_pass C rows R.tail A.tail (true :: B) (k + 1) else none)
    else pv_pass C rows R.tail A.tail (A.headD false :: B) k

/-- All bits `true`. -/
def pv_allT : Str → Bool
  | [] => true
  | b :: A => b && pv_allT A

/-- The main loop (`d` passes left). -/
def pv_main (m : ℕ) (rows : List (List SatSym)) : ℕ → Str → Str → Bool
  | 0, _, A => pv_allT A
  | d + 1, R, A => match pv_pass A rows R A [] 0 with
    | none => false
    | some (R', A', B, k) => decide (k ≤ m) && pv_main m rows d R' (B.reverse ++ A')

/-- The initial done vector. -/
def pv_A0 (rows : List (List SatSym)) : Str :=
  List.replicate rows.length false ++ List.replicate (rows.map List.length).sum true

/-- The answer of the verifier on `(w, y)`. -/
def pv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | mv :: dv :: tasks => pv_main mv.length tasks dv.length y (pv_A0 tasks)
  | _ => false

/-- The number of set bits among the first `n` bits of `R`. -/
def pv_cnt (R : Str) (n : ℕ) : ℕ := ((List.range n).filter fun j => R.getD j false).length

theorem pv_getD_tail (R : Str) (j : ℕ) : R.tail.getD j false = R.getD (j + 1) false := by
  cases R <;> simp

theorem pv_headD (R : Str) : R.headD false = R.getD 0 false := by
  cases R <;> simp

theorem pv_cnt_succ (R : Str) (n : ℕ) :
    pv_cnt R (n + 1) = (if R.headD false then 1 else 0) + pv_cnt R.tail n := by
  unfold pv_cnt
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, pv_headD]
  have e : ((fun j => R.getD j false) ∘ Nat.succ) = fun j => R.tail.getD j false := by
    funext j; simp [pv_getD_tail]
  rw [e]
  split_ifs <;> simp_all <;> omega

theorem pv_cnt_le (R : Str) (n : ℕ) : pv_cnt R n ≤ n := by
  unfold pv_cnt
  exact (List.length_filter_le _ _).trans (by simp)

/-- The condition of a pass: every selected task has its predecessors in `C`. -/
def pv_ok (C : Str) (rows : List (List SatSym)) (R : Str) : Prop :=
  ∀ j < rows.length, R.getD j false = true → pkv_cl (rows.getD j []) C = true

/-- The new bits of a pass. -/
def pv_nb (R A : Str) (n : ℕ) : Str := (List.range n).map fun j => R.getD j false || A.getD j false

theorem pv_nb_succ (R A : Str) (n : ℕ) :
    pv_nb R A (n + 1) = (R.headD false || A.headD false) :: pv_nb R.tail A.tail n := by
  unfold pv_nb
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, pv_headD, pv_headD]
  congr 1
  refine List.map_congr_left (fun j _ => ?_)
  simp [pv_getD_tail]

theorem pv_ok_cons (C : Str) (r : List SatSym) (rows : List (List SatSym)) (R : Str) :
    pv_ok C (r :: rows) R ↔ (R.headD false = true → pkv_cl r C = true) ∧ pv_ok C rows R.tail := by
  unfold pv_ok
  constructor
  · intro h
    refine ⟨fun h0 => by simpa using h 0 (by simp) (by rw [← pv_headD]; exact h0), ?_⟩
    intro j hj hR
    have := h (j + 1) (by simp; omega) (by rw [← pv_getD_tail]; exact hR)
    simpa using this
  · rintro ⟨h0, h⟩ j hj hR
    rcases j with _ | j
    · simpa using h0 (by rw [pv_headD]; exact hR)
    · have := h j (by simp at hj; omega) (by rw [pv_getD_tail]; exact hR)
      simpa using this

theorem pv_pass_some (C : Str) : ∀ (rows : List (List SatSym)) (R A B : Str) (k : ℕ),
    pv_ok C rows R → pv_pass C rows R A B k =
      some (R.drop rows.length, A.drop rows.length, (pv_nb R A rows.length).reverse ++ B,
        k + pv_cnt R rows.length)
  | [], R, A, B, k, _ => by simp [pv_pass, pv_nb, pv_cnt]
  | r :: rows, R, A, B, k, h => by
    rw [pv_ok_cons] at h
    have e1 : ∀ X : Str, X.drop (rows.length + 1) = X.tail.drop rows.length := by
      intro X; cases X <;> simp
    simp only [pv_pass, List.length_cons, pv_nb_succ, pv_cnt_succ, e1, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    cases hR : R.headD false
    · simp only [Bool.false_eq_true, if_false, Bool.false_or]
      rw [pv_pass_some C rows R.tail A.tail _ k h.2]; simp
    · simp only [if_true, h.1 hR, Bool.true_or]
      rw [pv_pass_some C rows R.tail A.tail _ (k + 1) h.2]; simp; omega

theorem pv_pass_none (C : Str) : ∀ (rows : List (List SatSym)) (R A B : Str) (k : ℕ),
    ¬ pv_ok C rows R → pv_pass C rows R A B k = none
  | [], R, A, B, k, h => absurd (fun j hj => by simp at hj) h
  | r :: rows, R, A, B, k, h => by
    rw [pv_ok_cons] at h
    simp only [pv_pass]
    cases hR : R.headD false
    · simp only [Bool.false_eq_true, if_false]
      exact pv_pass_none C rows _ _ _ _ (fun h' => h ⟨fun e => absurd (hR.symm.trans e) (by decide), h'⟩)
    · simp only [if_true]
      cases hc : pkv_cl r C
      · rfl
      · exact pv_pass_none C rows _ _ _ _ (fun h' => h ⟨fun _ => hc, h'⟩)

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
def pv_st (R Q Y Qm A B C : Str) (k m t d : ℕ) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 7 then Y else if j = 10 then Qm else
  if j = 11 then A else if j = 12 then B else if j = 13 then C else
  if j = 14 then List.replicate k true else if j = 15 then List.replicate m true else
  if j = 16 then List.replicate t true else if j = 17 then List.replicate d true else []

macro "pvx" : tactic =>
  `(tactic| (funext j; rw [update_apply]; split_ifs <;> (try subst_vars) <;> simp_all [pv_st]))

section Lay

variable {R Q Y Qm A B C : Str} {k m t d : ℕ}

@[simp] theorem pv_s0 : pv_st R Q Y Qm A B C k m t d 0 = R := rfl
@[simp] theorem pv_s3 : pv_st R Q Y Qm A B C k m t d 3 = Q := rfl
@[simp] theorem pv_s7 : pv_st R Q Y Qm A B C k m t d 7 = Y := rfl
@[simp] theorem pv_s8 : pv_st R Q Y Qm A B C k m t d 8 = [] := rfl
@[simp] theorem pv_s10 : pv_st R Q Y Qm A B C k m t d 10 = Qm := rfl
@[simp] theorem pv_s11 : pv_st R Q Y Qm A B C k m t d 11 = A := rfl
@[simp] theorem pv_s12 : pv_st R Q Y Qm A B C k m t d 12 = B := rfl
@[simp] theorem pv_s13 : pv_st R Q Y Qm A B C k m t d 13 = C := rfl
@[simp] theorem pv_s14 : pv_st R Q Y Qm A B C k m t d 14 = List.replicate k true := rfl
@[simp] theorem pv_s15 : pv_st R Q Y Qm A B C k m t d 15 = List.replicate m true := rfl
@[simp] theorem pv_s16 : pv_st R Q Y Qm A B C k m t d 16 = List.replicate t true := rfl
@[simp] theorem pv_s17 : pv_st R Q Y Qm A B C k m t d 17 = List.replicate d true := rfl

theorem pv_u0 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 0 X =
    pv_st X Q Y Qm A B C k m t d := by pvx
theorem pv_u3 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 3 X =
    pv_st R X Y Qm A B C k m t d := by pvx
theorem pv_u7 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 7 X =
    pv_st R Q X Qm A B C k m t d := by pvx
theorem pv_u8 : update (pv_st R Q Y Qm A B C k m t d) 8 [] = pv_st R Q Y Qm A B C k m t d := by
  pvx
theorem pv_u10 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 10 X =
    pv_st R Q Y X A B C k m t d := by pvx
theorem pv_u11 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 11 X =
    pv_st R Q Y Qm X B C k m t d := by pvx
theorem pv_u12 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 12 X =
    pv_st R Q Y Qm A X C k m t d := by pvx
theorem pv_u13 (X : Str) : update (pv_st R Q Y Qm A B C k m t d) 13 X =
    pv_st R Q Y Qm A B X k m t d := by pvx
theorem pv_u14 (x : ℕ) : update (pv_st R Q Y Qm A B C k m t d) 14 (List.replicate x true) =
    pv_st R Q Y Qm A B C x m t d := by pvx
theorem pv_u15 (x : ℕ) : update (pv_st R Q Y Qm A B C k m t d) 15 (List.replicate x true) =
    pv_st R Q Y Qm A B C k x t d := by pvx
theorem pv_u16 (x : ℕ) : update (pv_st R Q Y Qm A B C k m t d) 16 (List.replicate x true) =
    pv_st R Q Y Qm A B C k m x d := by pvx
theorem pv_u17 (x : ℕ) : update (pv_st R Q Y Qm A B C k m t d) 17 (List.replicate x true) =
    pv_st R Q Y Qm A B C k m t x := by pvx

/-! ## Basic commands on the layout -/

/-- Peek at the code: at its end leave the enclosing loop. -/
def pv_peek : Cmd := .pop 3 .brk (.push 3 false) (.push 3 true)

theorem pv_ex_peekC (σ : ℕ → Str) (h3 : σ 3 ≠ []) : ExecLe pv_peek σ (.norm σ) 2 := by
  obtain ⟨x, s, hx⟩ := List.exists_cons_of_ne_nil h3
  refine ExecLe.pop_cons hx ?_
  have e : update (update σ 3 s) 3 (x :: update σ 3 s 3) = σ := by
    rw [update_idem, update_self, ← hx, update_eq_self]
  cases x
  · exact (ExecLe.push 3 false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push 3 true _).cast (by rw [e]) le_rfl

theorem pv_ex_peekN {c : Cmd} (σ : ℕ → Str) (h3 : σ 3 = []) :
    ExecLe (.seq pv_peek c) σ (.brk σ) 2 :=
  ExecLe.seq_brk (ExecLe.pop_nil h3 (ExecLe.brk _))

theorem pv_peekC {r : List SatSym} {L : List (List SatSym)} :
    ExecLe pv_peek (pv_st R (enc (r :: L)) Y Qm A B C k m t d)
      (.norm (pv_st R (enc (r :: L)) Y Qm A B C k m t d)) 2 :=
  pv_ex_peekC _ (by rw [pv_s3, enc_cons]; simp)

theorem pv_e3 {r : List SatSym} {L : List (List SatSym)} :
    pv_st R (enc (r :: L)) Y Qm A B C k m t d 3 = r.flatMap ic ++ false :: false :: enc L := by
  rw [pv_s3, enc_cons]

theorem pv_sk {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe pkv_skR (pv_st R (enc (r :: L)) Y Qm A B C k m t d)
      (.norm (pv_st R (enc L) Y Qm A B C k m t d)) (3 * r.length + 3) :=
  (pkv_ex_skR r _ (enc L) hr pv_e3).cast (by rw [pv_u3]) le_rfl

theorem pv_cl {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe pkv_clR (pv_st R (enc (r :: L)) Y Qm A B C k m t d)
      (if pkv_cl r Y then .norm (pv_st R (enc L) (Y.drop r.length) Qm A B C k m t d)
        else .halt false) (4 * r.length + 3) := by
  have h := pkv_ex_clR r (pv_st R (enc (r :: L)) Y Qm A B C k m t d) (enc L) hr pv_e3
  rw [pv_s7, pv_u3, pv_u7] at h
  exact h

theorem pv_cnR {i : ℕ} (hi : i ≠ 3) {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r)
    (σ : ℕ → Str) (h3 : σ 3 = enc (r :: L)) :
    ExecLe (pkv_cnR i) σ (.norm (update (update σ 3 (enc L)) i
      (List.replicate r.length true ++ σ i))) (3 * r.length + 3) :=
  pkv_ex_cnR hi r σ (enc L) hr (by rw [h3, enc_cons])

/-- Pop the done bit: push it (`F`) or `true` (`T`) onto the new vector. -/
def pv_aF : Cmd := .pop 11 (.push 12 false) (.push 12 false) (.push 12 true)
def pv_aT : Cmd := .pop 11 (.push 12 true) (.push 12 true) (.push 12 true)

theorem pv_ex_aF : ExecLe pv_aF (pv_st R Q Y Qm A B C k m t d)
    (.norm (pv_st R Q Y Qm A.tail (A.headD false :: B) C k m t d)) 2 := by
  rcases A with _ | ⟨_ | _, A⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.push 12 false _)).cast (by rw [pv_s12, pv_u12]; rfl) le_rfl
  · exact (ExecLe.pop_cons (b := false) (s := A) rfl (ExecLe.push 12 false _)).cast
      (by rw [pv_u11, pv_s12, pv_u12]; rfl) le_rfl
  · exact (ExecLe.pop_cons (b := true) (s := A) rfl (ExecLe.push 12 true _)).cast
      (by rw [pv_u11, pv_s12, pv_u12]; rfl) le_rfl

theorem pv_ex_aT : ExecLe pv_aT (pv_st R Q Y Qm A B C k m t d)
    (.norm (pv_st R Q Y Qm A.tail (true :: B) C k m t d)) 2 := by
  rcases A with _ | ⟨_ | _, A⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.push 12 true _)).cast (by rw [pv_s12, pv_u12]; rfl) le_rfl
  · exact (ExecLe.pop_same (b := false) (s := A) rfl (ExecLe.push 12 true _)).cast
      (by rw [pv_u11, pv_s12, pv_u12]; rfl) le_rfl
  · exact (ExecLe.pop_same (b := true) (s := A) rfl (ExecLe.push 12 true _)).cast
      (by rw [pv_u11, pv_s12, pv_u12]; rfl) le_rfl

end Lay

/-! ## The row loop -/

/-- An unselected task. -/
def pv_bF : Cmd := .seq pv_aF pkv_skR

/-- A selected task: count it and check its predecessor row against `C`. -/
def pv_bT : Cmd :=
  .seq pv_aT (.seq (.push 14 true) (.seq (copyVia 13 7 8) (.seq pkv_clR (drain 7))))

def pv_rowB : Cmd := .seq pv_peek (.pop 0 pv_bF pv_bF pv_bT)

def pv_rowL : Cmd := .loop pv_rowB

section Rows

variable {Qm C : Str} {m t d : ℕ}

theorem pv_ex_bF {R A B : Str} {k : ℕ} {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe pv_bF (pv_st R (enc (r :: L)) [] Qm A B C k m t d)
      (.norm (pv_st R (enc L) [] Qm A.tail (A.headD false :: B) C k m t d)) (3 * r.length + 5) :=
  (pv_ex_aF.seq_norm (pv_sk hr)).cast rfl (by omega)

theorem pv_ex_bT {R A B : Str} {k : ℕ} {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe pv_bT (pv_st R (enc (r :: L)) [] Qm A B C k m t d)
      (if pkv_cl r C then .norm (pv_st R (enc L) [] Qm A.tail (true :: B) C (k + 1) m t d)
        else .halt false) (4 * r.length + 7 * C.length + 15) := by
  have h1 := pv_ex_aT (R := R) (Q := enc (r :: L)) (Y := []) (Qm := Qm) (A := A) (B := B) (C := C)
    (k := k) (m := m) (t := t) (d := d)
  have h2 : ExecLe (.push 14 true) (pv_st R (enc (r :: L)) [] Qm A.tail (true :: B) C k m t d)
      (.norm (pv_st R (enc (r :: L)) [] Qm A.tail (true :: B) C (k + 1) m t d)) 1 :=
    (ExecLe.push 14 true _).cast (by rw [pv_s14, ← List.replicate_succ, pv_u14]) le_rfl
  have h3 := exec_copyVia (a := 13) (b := 7) (t := 8) (by decide) (by decide) (by decide)
    (pv_st R (enc (r :: L)) [] Qm A.tail (true :: B) C (k + 1) m t d) rfl
  rw [pv_s13, pv_s7, List.append_nil, pv_u7] at h3
  have h4 := pv_cl (R := R) (L := L) (Y := C) (Qm := Qm) (A := A.tail) (B := true :: B) (C := C)
    (k := k + 1) (m := m) (t := t) (d := d) hr
  have hpre : ∀ (r' : Res) (T : ℕ), ExecLe (.seq pkv_clR (drain 7))
      (pv_st R (enc (r :: L)) C Qm A.tail (true :: B) C (k + 1) m t d) r' T →
      ExecLe pv_bT (pv_st R (enc (r :: L)) [] Qm A B C k m t d) r' (2 + (1 + (5 * C.length + 4 + T))) :=
    fun r' T h => h1.seq_norm (h2.seq_norm ((ExecLe.of h3).seq_norm h))
  cases hc : pkv_cl r C
  · rw [hc, if_neg (by simp)] at h4
    exact (hpre _ _ (ExecLe.seq_halt h4)).cast (by simp) (by omega)
  · rw [hc, if_pos rfl] at h4
    have h5 := exec_drain 7 (C.drop r.length)
      (pv_st R (enc L) (C.drop r.length) Qm A.tail (true :: B) C (k + 1) m t d) rfl
    rw [pv_u7] at h5
    have hd : (C.drop r.length).length ≤ C.length := by simp
    exact (hpre _ _ (h4.seq_norm (ExecLe.of h5))).cast (by simp) (by omega)

/-- Cost of the row loop. -/
def pv_Tr (C : Str) (rows : List (List SatSym)) : ℕ :=
  4 * (rows.map List.length).sum + rows.length * (7 * C.length + 20) + 3

/-- The result of the row loop. -/
def pv_rres (Qm C : Str) (m t d : ℕ) : Option (Str × Str × Str × ℕ) → Res
  | some (R', A', B', k') => .norm (pv_st R' [] [] Qm A' B' C k' m t d)
  | none => .halt false

theorem pv_ex_rowL : ∀ (rows : List (List SatSym)) (R A B : Str) (k : ℕ), (∀ r ∈ rows, sep ∉ r) →
    ExecLe pv_rowL (pv_st R (enc rows) [] Qm A B C k m t d)
      (pv_rres Qm C m t d (pv_pass C rows R A B k)) (pv_Tr C rows)
  | [], R, A, B, k, _ =>
    (ExecLe.loop_brk (pv_ex_peekN _ rfl)).cast (by simp [pv_pass, pv_rres, enc]) (by simp [pv_Tr])
  | r :: rows, R, A, B, k, hs => by
    have hr := hs r (by simp)
    have hs' : ∀ r ∈ rows, sep ∉ r := fun r' h => hs r' (by simp [h])
    have hT : pv_Tr C (r :: rows) = (4 * r.length + 7 * C.length + 20) + pv_Tr C rows := by
      simp only [pv_Tr, List.map_cons, List.sum_cons, List.length_cons]; ring
    rw [hT]
    have hstep : ∀ (c : Bool) (R' : Str), R = c :: R' ∨ (R = [] ∧ c = false ∧ R' = []) →
        pv_pass C (r :: rows) R A B k = (if c then (if pkv_cl r C then
          pv_pass C rows R' A.tail (true :: B) (k + 1) else none)
          else pv_pass C rows R' A.tail (A.headD false :: B) k) := by
      rintro c R' (rfl | ⟨rfl, rfl, rfl⟩) <;> simp [pv_pass]
    rcases R with _ | ⟨_ | _, R'⟩
    · have ih := pv_ex_rowL rows [] A.tail (A.headD false :: B) k hs'
      have hb := pv_peekC.seq_norm (ExecLe.pop_nil (k := 0) (cf := pv_bF) (ct := pv_bT) rfl
        (pv_ex_bF (R := []) (A := A) (B := B) (k := k) (Qm := Qm) (C := C) (m := m) (t := t)
          (d := d) (L := rows) hr))
      refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
      rw [hstep false [] (Or.inr ⟨rfl, rfl, rfl⟩)]; rfl
    · have ih := pv_ex_rowL rows R' A.tail (A.headD false :: B) k hs'
      have hb := pv_peekC.seq_norm (ExecLe.pop_cons (k := 0) (cn := pv_bF) (cf := pv_bF)
        (ct := pv_bT) (b := false) (s := R') rfl (by
          rw [pv_u0]; exact pv_ex_bF (A := A) (B := B) (k := k) (Qm := Qm) (C := C) (m := m)
            (t := t) (d := d) (L := rows) hr))
      refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
      rw [hstep false R' (Or.inl rfl)]; rfl
    · have hg := pv_ex_bT (R := R') (A := A) (B := B) (k := k) (Qm := Qm) (C := C) (m := m)
        (t := t) (d := d) (L := rows) hr
      rw [hstep true R' (Or.inl rfl), if_pos rfl]
      cases hc : pkv_cl r C
      · rw [hc, if_neg (by simp)] at hg
        have hb := pv_peekC.seq_norm (ExecLe.pop_cons (k := 0) (cn := pv_bF) (cf := pv_bF)
          (ct := pv_bT) (b := true) (s := R') rfl (by rw [pv_u0]; exact hg))
        exact (ExecLe.loop_halt hb).cast (by simp [pv_rres]) (by omega)
      · rw [hc, if_pos rfl] at hg
        have ih := pv_ex_rowL rows R' A.tail (true :: B) (k + 1) hs'
        have hb := pv_peekC.seq_norm (ExecLe.pop_cons (k := 0) (cn := pv_bF) (cf := pv_bF)
          (ct := pv_bT) (b := true) (s := R') rfl (by rw [pv_u0]; exact hg))
        exact (ExecLe.loop_norm hb ih).cast (by simp) (by omega)

end Rows

end Pnp.Karp.PCS
