import Pnp.Karp.PreSched
import Pnp.Karp.POKnapVerA

/-!
# PREEMPTIVE SCHEDULING ∈ NP: the verifier program, part A (semantics, small commands)

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `mv :: dv :: rest`, `Pnp/Karp/PreSched.lean`) and a certificate `y : List Bool`.
The task rows are read in pairs `(p, l)` (predecessor row, length row); an odd last row is
ignored.

The certificate is read in `D = |dv|` passes (one per time slot) of `N` bits: bit `j` of pass
`s` puts task `j` into slot `s`.  The verifier keeps the *remaining lengths* `cs` as blocks
`1^c 0` (stack `11`).  At the start of a pass the *done vector* (bit `j`: `cs_j = 0`) is
computed (stack `13`).  In a pass a selected task needs `cs_j ≠ 0`, a free processor (stack
`14`, a copy of `m`) and all its predecessors done (`psv_cl`, missing columns count as done);
its counter is decremented.  After the last pass all counters must be `0`.

Stack layout (`psv_st`): `0`: certificate `R`; `3`: code of the remaining rows; `7`: column
bits; `8`: temporary; `10`: the code of all task rows; `11`: `A` (blocks); `12`: `B` (new
blocks, reversed); `13`: `C`; `14`: free processors; `15`: `m`; `17`: remaining passes;
`18`, `19`: temporaries of the done vector computation.
-/

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## Semantics -/

/-- The block of a counter `c`. -/
def psv_blk (c : ℕ) : Str := List.replicate c true ++ [false]

/-- The blocks of the counters `cs`. -/
def psv_blks (cs : List ℕ) : Str := cs.flatMap psv_blk

/-- The done vector. -/
def psv_dv (cs : List ℕ) : Str := cs.map fun c => decide (c = 0)

/-- Check of a predecessor row against the done bits `Y` (missing bits count as set). -/
def psv_cl : List SatSym → Str → Bool
  | [], _ => true
  | s :: r, Y => (!isPos s || Y.headD true) && psv_cl r Y.tail

/-- One pass over the tasks (`C`: done vector; `k`: free processors). -/
def psv_pass (C : Str) : List (List SatSym × List SatSym) → List ℕ → Str → ℕ →
    Option (List ℕ × Str × ℕ)
  | t :: ts, c :: cs, R, k =>
    if R.headD false then
      (if c = 0 then none else if k = 0 then none else if psv_cl t.1 C then
        (psv_pass C ts cs R.tail (k - 1)).map (fun q => ((c - 1) :: q.1, q.2)) else none)
    else (psv_pass C ts cs R.tail k).map (fun q => (c :: q.1, q.2))
  | _, _, R, k => some ([], R, k)

/-- The passes (`d` passes left). -/
def psv_mainO (m : ℕ) (T : List (List SatSym × List SatSym)) :
    ℕ → Str → List ℕ → Option (List ℕ × Str)
  | 0, R, cs => some (cs, R)
  | d + 1, R, cs => match psv_pass (psv_dv cs) T cs R m with
    | none => none
    | some (ns, R', _) => psv_mainO m T d R' ns

/-- The rows in pairs. -/
def psv_pairs : List (List SatSym) → List (List SatSym × List SatSym)
  | a :: b :: l => (a, b) :: psv_pairs l
  | _ => []

/-- The odd last row. -/
def psv_odd : List (List SatSym) → List (List SatSym)
  | _ :: _ :: l => psv_odd l
  | l => l

/-- The rows of a list of pairs. -/
def psv_flat (T : List (List SatSym × List SatSym)) : List (List SatSym) :=
  T.flatMap fun t => [t.1, t.2]

theorem psv_flat_odd : ∀ L : List (List SatSym), psv_flat (psv_pairs L) ++ psv_odd L = L
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := psv_flat_odd l
    simp only [psv_pairs, psv_odd, psv_flat, List.flatMap_cons] at this ⊢
    simp [this]

/-- The final answer. -/
def psv_fres : Option (List ℕ × Str) → Bool
  | none => false
  | some (cs, _) => cs.all fun c => decide (c = 0)

/-- The answer of the verifier on `(w, y)`. -/
def psv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | mv :: dv :: rest => psv_fres (psv_mainO mv.length (psv_pairs rest) dv.length y
      ((psv_pairs rest).map fun t => t.2.length))
  | _ => false

theorem psv_blks_cons (c : ℕ) (cs : List ℕ) :
    psv_blks (c :: cs) = List.replicate c true ++ false :: psv_blks cs := by
  simp [psv_blks, psv_blk]

theorem psv_blks_len (cs : List ℕ) : (psv_blks cs).length = (cs.map (· + 1)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [psv_blks_cons]; simp [ih]; omega

/-! ## Generic commands -/

/-- Check a predecessor row (stack `3`) against the column bits (stack `7`). -/
def psv_clR : Cmd :=
  pkv_rowL (.pop 7 .skip .skip .skip) (.pop 7 .skip (.halt false) .skip)
    (.pop 7 .skip .skip .skip)

theorem psv_ex_chkY (σ : ℕ → Str) :
    ExecLe (.pop 7 .skip (.halt false) .skip) σ
      (if (σ 7).headD true then .norm (update σ 7 (σ 7).tail) else .halt false) 2 := by
  rcases h : σ 7 with _ | ⟨_ | _, Y⟩
  · refine (ExecLe.pop_nil h (ExecLe.skip _)).cast ?_ (by omega)
    simp only [List.headD_nil, if_true, List.tail_nil]
    rw [← h, update_eq_self]
  · exact (ExecLe.pop_cons h (ExecLe.halt false _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons h (ExecLe.skip _)).cast (by simp) le_rfl

theorem psv_ex_clR : ∀ (r : List SatSym) (σ : ℕ → Str) (Q : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q →
    ExecLe psv_clR σ (if psv_cl r (σ 7) then .norm (update (update σ 3 Q) 7 ((σ 7).drop r.length))
      else .halt false) (4 * r.length + 3)
  | [], σ, Q, _, h => (pkv_ex_end (by simpa using h)).cast
      (by simp only [psv_cl, if_true, List.length_nil, List.drop_zero]; congr 1; funext j
          simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | s :: r, σ, Q, hr, h => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    set rest := r.flatMap ic ++ false :: false :: Q with hrest
    set σ' := update (update σ 3 rest) 7 (σ 7).tail
    have ih := psv_ex_clR r σ' Q (fun e => hr (List.mem_cons_of_mem _ e)) (by simp [σ', hrest])
    have e7 : σ' 7 = (σ 7).tail := by simp [σ']
    have e3 : (update σ 3 rest) 7 = σ 7 := by simp
    rw [e7] at ih
    have hfin : update (update σ' 3 Q) 7 ((σ 7).tail.drop r.length) =
        update (update σ 3 Q) 7 ((σ 7).drop (r.length + 1)) := by
      rw [pkv_drop_tail]; funext j; simp only [σ', update_apply]; split_ifs <;> simp_all
    rw [hfin] at ih
    by_cases hp : s = pos
    · subst hp
      have hc := psv_ex_chkY (update σ 3 rest)
      rw [e3] at hc
      cases hY : (σ 7).headD true
      · rw [hY] at hc
        have e : psv_cl (pos :: r) (σ 7) = false := by simp only [psv_cl, isPos, hY]; rfl
        exact (ExecLe.loop_halt (pkv_ex_sym (aZ := .pop 7 .skip .skip .skip)
          (aN := .pop 7 .skip .skip .skip) hs (by simp [h]; exact hrest) hc)).cast
          (by rw [e]; rfl) (by simp; omega)
      · rw [hY] at hc
        have hb := pkv_ex_sym (aZ := .pop 7 .skip .skip .skip) (aN := .pop 7 .skip .skip .skip)
          hs (by simp [h]; exact hrest) hc
        have e : psv_cl (pos :: r) (σ 7) = psv_cl r (σ 7).tail := by
          simp only [psv_cl, isPos, hY]; rfl
        exact (ExecLe.loop_norm hb ih).cast (by rw [e, List.length_cons]) (by simp; omega)
    · have hc : ExecLe (pkv_act (.pop 7 .skip .skip .skip)
          (.pop 7 .skip (.halt false) .skip) (.pop 7 .skip .skip .skip) s)
          (update σ 3 rest) (.norm σ') 2 := by
        have := pkv_ex_popY (update σ 3 rest)
        rw [e3] at this
        cases s <;> first | exact absurd rfl hs | exact absurd rfl hp | exact this
      have hn : isPos s = false := by cases s <;> simp_all [isPos]
      have hb := pkv_ex_sym hs (by simp [h]; exact hrest) hc
      exact (ExecLe.loop_norm hb ih).cast (by simp [psv_cl, hn]) (by simp; omega)

/-- Move the rest of a block from `11` to `12` (including its `false`). -/
def psv_mvB : Cmd := .loop (.pop 11 .brk (.seq (.push 12 false) .brk) (.push 12 true))

theorem psv_ex_mvB : ∀ (k : ℕ) (σ : ℕ → Str) (X : Str),
    σ 11 = List.replicate k true ++ false :: X →
    ExecLe psv_mvB σ (.norm (update (update σ 11 X) 12 (false :: List.replicate k true ++ σ 12)))
      (2 * k + 3)
  | 0, σ, X, h => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := X) (by simpa using h)
      ((ExecLe.push 12 false _).seq_norm (ExecLe.brk _)))).cast (by simp) (by omega)
  | k + 1, σ, X, h => by
    have h1 : ExecLe (.pop 11 .brk (.seq (.push 12 false) .brk) (.push 12 true)) σ
        (.norm (update (update σ 11 (List.replicate k true ++ false :: X)) 12 (true :: σ 12))) 2 :=
      (ExecLe.pop_cons (b := true) (s := List.replicate k true ++ false :: X)
        (by rw [h, List.replicate_succ]; rfl) (ExecLe.push 12 true _)).cast (by simp) le_rfl
    have ih := psv_ex_mvB k (update (update σ 11 (List.replicate k true ++ false :: X)) 12 (true :: σ 12)) X (by simp)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [List.replicate_succ']

/-- Skip the rest of a block of stack `18`. -/
def psv_skB : Cmd := .loop (.pop 18 .brk .brk .skip)

theorem psv_ex_skB : ∀ (k : ℕ) (σ : ℕ → Str) (X : Str),
    σ 18 = List.replicate k true ++ false :: X →
    ExecLe psv_skB σ (.norm (update σ 18 X)) (2 * k + 2)
  | 0, σ, X, h => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := X) (by simpa using h)
      (ExecLe.brk _))).cast rfl (by omega)
  | k + 1, σ, X, h => by
    have h1 : ExecLe (.pop 18 .brk .brk .skip) σ
        (.norm (update σ 18 (List.replicate k true ++ false :: X))) 2 :=
      ExecLe.pop_cons (b := true) (s := List.replicate k true ++ false :: X)
        (by rw [h, List.replicate_succ]; rfl) (ExecLe.skip _)
    have ih := psv_ex_skB k (update σ 18 (List.replicate k true ++ false :: X)) X (by simp)
    exact (ExecLe.loop_norm h1 ih).cast (by rw [update_idem]) (by omega)

/-- The done vector of the blocks on `18`, reversed onto `19`. -/
def psv_dL : Cmd := .loop (.pop 18 .brk (.push 19 true) (.seq (.push 19 false) psv_skB))

theorem psv_ex_dL : ∀ (cs : List ℕ) (σ : ℕ → Str), σ 18 = psv_blks cs →
    ExecLe psv_dL σ (.norm (update (update σ 18 []) 19 ((psv_dv cs).reverse ++ σ 19)))
      (3 * (psv_blks cs).length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply, psv_dv]; split_ifs <;> simp_all [psv_blks])
      (by omega)
  | 0 :: cs, σ, h => by
    rw [psv_blks_cons] at h
    have h1 : ExecLe (.pop 18 .brk (.push 19 true) (.seq (.push 19 false) psv_skB)) σ
        (.norm (update (update σ 18 (psv_blks cs)) 19 (true :: σ 19))) 2 :=
      (ExecLe.pop_cons (b := false) (s := psv_blks cs) (by simpa using h)
        (ExecLe.push 19 true _)).cast (by simp) le_rfl
    have ih := psv_ex_dL cs (update (update σ 18 (psv_blks cs)) 19 (true :: σ 19)) (by simp)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by rw [psv_blks_cons]; simp; omega)
    congr 1; funext j; simp only [update_apply, psv_dv]
    split_ifs <;> simp_all
  | (c + 1) :: cs, σ, h => by
    rw [psv_blks_cons] at h
    have hs := psv_ex_skB c (update (update σ 18 (List.replicate c true ++ false :: psv_blks cs))
      19 (false :: σ 19)) (psv_blks cs) (by simp)
    have h1 : ExecLe (.pop 18 .brk (.push 19 true) (.seq (.push 19 false) psv_skB)) σ
        (.norm (update (update (update σ 18 (List.replicate c true ++ false :: psv_blks cs))
          19 (false :: σ 19)) 18 (psv_blks cs))) (2 * c + 4) :=
      (ExecLe.pop_cons (b := true) (s := List.replicate c true ++ false :: psv_blks cs)
        (by rw [h, List.replicate_succ]; rfl)
        (((ExecLe.push 19 false _).cast (by simp) le_rfl).seq_norm hs)).cast rfl (by omega)
    have ih := psv_ex_dL cs (update (update (update σ 18 (List.replicate c true ++ false ::
      psv_blks cs)) 19 (false :: σ 19)) 18 (psv_blks cs)) (by simp)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by rw [psv_blks_cons]; simp; omega)
    congr 1; funext j; simp only [update_apply, psv_dv]
    split_ifs <;> simp_all

/-- Final test: all counters `0`. -/
def psv_fL : Cmd := .loop (.pop 11 .brk .skip (.halt false))

theorem psv_ex_fL : ∀ (cs : List ℕ) (σ : ℕ → Str), σ 11 = psv_blks cs →
    ExecLe psv_fL σ (if cs.all (fun c => decide (c = 0)) then .norm (update σ 11 []) else
      .halt false) (2 * (psv_blks cs).length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by simp only [List.all_nil, if_true]; rw [show psv_blks [] = [] from rfl] at h
          rw [← h, update_eq_self]) (by omega)
  | 0 :: cs, σ, h => by
    rw [psv_blks_cons] at h
    have h1 : ExecLe (.pop 11 .brk .skip (.halt false)) σ (.norm (update σ 11 (psv_blks cs))) 2 :=
      ExecLe.pop_cons (b := false) (s := psv_blks cs) (by simpa using h) (ExecLe.skip _)
    have ih := psv_ex_fL cs (update σ 11 (psv_blks cs)) (by simp)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by rw [psv_blks_cons]; simp; omega)
    simp only [List.all_cons, decide_true, Bool.true_and, update_idem]
  | (c + 1) :: cs, σ, h => by
    rw [psv_blks_cons] at h
    exact (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate c true ++ false ::
      psv_blks cs) (by rw [h, List.replicate_succ]; rfl) (ExecLe.halt false _))).cast
      (by simp) (by omega)

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
def psv_st (R Q Y Qm A B C : Str) (k m d : ℕ) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 7 then Y else if j = 10 then Qm else
  if j = 11 then A else if j = 12 then B else if j = 13 then C else
  if j = 14 then List.replicate k true else if j = 15 then List.replicate m true else
  if j = 17 then List.replicate d true else []

macro "psx " i:term : tactic =>
  `(tactic| (funext j; unfold psv_st; rw [update_apply]; by_cases h : j = $i
             · subst h; simp
             · simp [h]))

section Lay

variable {R Q Y Qm A B C : Str} {k m d : ℕ}

@[simp] theorem psv_s0 : psv_st R Q Y Qm A B C k m d 0 = R := rfl
@[simp] theorem psv_s3 : psv_st R Q Y Qm A B C k m d 3 = Q := rfl
@[simp] theorem psv_s7 : psv_st R Q Y Qm A B C k m d 7 = Y := rfl
@[simp] theorem psv_s8 : psv_st R Q Y Qm A B C k m d 8 = [] := rfl
@[simp] theorem psv_s10 : psv_st R Q Y Qm A B C k m d 10 = Qm := rfl
@[simp] theorem psv_s11 : psv_st R Q Y Qm A B C k m d 11 = A := rfl
@[simp] theorem psv_s12 : psv_st R Q Y Qm A B C k m d 12 = B := rfl
@[simp] theorem psv_s13 : psv_st R Q Y Qm A B C k m d 13 = C := rfl
@[simp] theorem psv_s14 : psv_st R Q Y Qm A B C k m d 14 = List.replicate k true := rfl
@[simp] theorem psv_s15 : psv_st R Q Y Qm A B C k m d 15 = List.replicate m true := rfl
@[simp] theorem psv_s17 : psv_st R Q Y Qm A B C k m d 17 = List.replicate d true := rfl
@[simp] theorem psv_s18 : psv_st R Q Y Qm A B C k m d 18 = [] := rfl
@[simp] theorem psv_s19 : psv_st R Q Y Qm A B C k m d 19 = [] := rfl

theorem psv_u0 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 0 X =
    psv_st X Q Y Qm A B C k m d := by psx 0
theorem psv_u3 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 3 X =
    psv_st R X Y Qm A B C k m d := by psx 3
theorem psv_u7 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 7 X =
    psv_st R Q X Qm A B C k m d := by psx 7
theorem psv_u8 : update (psv_st R Q Y Qm A B C k m d) 8 [] = psv_st R Q Y Qm A B C k m d := by
  psx 8
theorem psv_u10 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 10 X =
    psv_st R Q Y X A B C k m d := by psx 10
theorem psv_u11 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 11 X =
    psv_st R Q Y Qm X B C k m d := by psx 11
theorem psv_u12 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 12 X =
    psv_st R Q Y Qm A X C k m d := by psx 12
theorem psv_u13 (X : Str) : update (psv_st R Q Y Qm A B C k m d) 13 X =
    psv_st R Q Y Qm A B X k m d := by psx 13
theorem psv_u14 (x : ℕ) : update (psv_st R Q Y Qm A B C k m d) 14 (List.replicate x true) =
    psv_st R Q Y Qm A B C x m d := by psx 14
theorem psv_u15 (x : ℕ) : update (psv_st R Q Y Qm A B C k m d) 15 (List.replicate x true) =
    psv_st R Q Y Qm A B C k x d := by psx 15
theorem psv_u17 (x : ℕ) : update (psv_st R Q Y Qm A B C k m d) 17 (List.replicate x true) =
    psv_st R Q Y Qm A B C k m x := by psx 17
theorem psv_u18 : update (psv_st R Q Y Qm A B C k m d) 18 [] = psv_st R Q Y Qm A B C k m d := by
  psx 18
theorem psv_u19 : update (psv_st R Q Y Qm A B C k m d) 19 [] = psv_st R Q Y Qm A B C k m d := by
  psx 19

end Lay

end Pnp.Karp.PreSched
