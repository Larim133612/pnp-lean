import Pnp.Karp.BipDS
import Pnp.Karp.DomSetNP

/-!
# Bipartite DOMINATING SET ∈ NP: the colouring check

The certificate is `y = C ++ y'`: the first `n` bits (padded: `C = hsv_pad y n`, `n` the number
of graph rows) are the colours, the rest `y'` is the DOMINATING SET certificate of
`Pnp/Karp/DomSetVer.lean`.  The colouring check `bdv_chk` runs right after the parsing phase,
on the stacks

* `0`: the certificate bits `R`;  `3`: the internal code `Q` of the rows;
* `7`: the code of the scanned rows (reversed), moved back onto `3` at the end;
* `11`: the colour vector (scan);  `12`: its scanned part (reversed);
* `13`: a second copy of the colours (pass A);  `14`: the colours to select per row.

1. `bdv_sL false`: skip the budget row (copying it to `7`);
2. `bdv_aL` (pass A): per row pop a colour bit, push it onto `12` and `13`;
3. restore `Q`, skip the budget row again, put `C` on `11` and `14`;
4. `bdv_bL` (pass B): per row `u` pop its colour `c` from `14` and scan the row against `C`,
   halting `false` on a `pos` entry at a position `v` with `C_v = c` (`bdv_sL c`);
5. restore `Q`.

`bdv_ex_chk`: the check halts `false`, or ends in the state where only `R = y.drop n` and the
vector `C` (stack `11`) differ from the parsed state of the DOMINATING SET verifier.
-/

namespace Pnp.Karp.BipDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## Semantics -/

/-- Pass B accepts: no row `u` has a `pos` entry at a position `v` with `C_v = S_u`. -/
def bdv_ok (C : Str) : List (List SatSym) → Str → Bool
  | [], _ => true
  | r :: rows, S => !hsv_hit r (C.map (· == S.headD false)) && bdv_ok C rows S.tail

/-! ## Stack layout -/

def bdv_st (R Q P V W U S : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 7 then P else if j = 11 then V else
  if j = 12 then W else if j = 13 then U else if j = 14 then S else []

local macro "bdv_stx" : tactic =>
  `(tactic| (funext j; simp only [bdv_st, update_apply]; split_ifs <;> simp_all))

section St
variable {R Q P V W U S : Str}
@[simp] theorem bdv_st_0 : bdv_st R Q P V W U S 0 = R := rfl
@[simp] theorem bdv_st_3 : bdv_st R Q P V W U S 3 = Q := rfl
@[simp] theorem bdv_st_7 : bdv_st R Q P V W U S 7 = P := rfl
@[simp] theorem bdv_st_11 : bdv_st R Q P V W U S 11 = V := rfl
@[simp] theorem bdv_st_12 : bdv_st R Q P V W U S 12 = W := rfl
@[simp] theorem bdv_st_13 : bdv_st R Q P V W U S 13 = U := rfl
@[simp] theorem bdv_st_14 : bdv_st R Q P V W U S 14 = S := rfl
@[simp] theorem bdv_u0 (X : Str) : update (bdv_st R Q P V W U S) 0 X = bdv_st X Q P V W U S := by
  bdv_stx
@[simp] theorem bdv_u3 (X : Str) : update (bdv_st R Q P V W U S) 3 X = bdv_st R X P V W U S := by
  bdv_stx
@[simp] theorem bdv_u7 (X : Str) : update (bdv_st R Q P V W U S) 7 X = bdv_st R Q X V W U S := by
  bdv_stx
@[simp] theorem bdv_u11 (X : Str) :
    update (bdv_st R Q P V W U S) 11 X = bdv_st R Q P X W U S := by bdv_stx
@[simp] theorem bdv_u12 (X : Str) :
    update (bdv_st R Q P V W U S) 12 X = bdv_st R Q P V X U S := by bdv_stx
@[simp] theorem bdv_u13 (X : Str) :
    update (bdv_st R Q P V W U S) 13 X = bdv_st R Q P V W X S := by bdv_stx
@[simp] theorem bdv_u14 (X : Str) :
    update (bdv_st R Q P V W U S) 14 X = bdv_st R Q P V W U X := by bdv_stx
end St

/-! ## The row scan -/

def bdv_cp (a b : Bool) (k : Cmd) : Cmd := .seq (.push 7 a) (.seq (.push 7 b) k)

def bdv_vZ : Cmd := .pop 11 .skip (.push 12 false) (.push 12 true)

def bdv_pf (c b : Bool) : Cmd := if b = c then .halt false else .push 12 b

def bdv_vP (c : Bool) : Cmd := .pop 11 .skip (bdv_pf c false) (bdv_pf c true)

def bdv_sB (c : Bool) : Cmd :=
  .pop 3 (.halt false)
    (.pop 3 (.halt false) (bdv_cp false false .brk) (bdv_cp false true bdv_vZ))
    (.pop 3 (.halt false) (bdv_cp true false (bdv_vP c)) (bdv_cp true true bdv_vZ))

def bdv_sL (c : Bool) : Cmd := .loop (bdv_sB c)

section Scan
variable {R Q P V W U S : Str}

theorem bdv_ex_cp (a b : Bool) {k : Cmd} {r : Res} {T : ℕ}
    (h : ExecLe k (bdv_st R Q (b :: a :: P) V W U S) r T) :
    ExecLe (bdv_cp a b k) (bdv_st R Q P V W U S) r (T + 2) := by
  have h1 := ExecLe.push 7 a (bdv_st R Q P V W U S)
  rw [bdv_st_7, bdv_u7] at h1
  have h2 := ExecLe.push 7 b (bdv_st R Q (a :: P) V W U S)
  rw [bdv_st_7, bdv_u7] at h2
  exact (h1.seq_norm (h2.seq_norm h)).cast rfl (by omega)

theorem bdv_ex_vZ :
    ExecLe bdv_vZ (bdv_st R Q P V W U S) (.norm (bdv_st R Q P V.tail (V.take 1 ++ W) U S)) 2 := by
  rcases V with _ | ⟨v, V⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp) le_rfl
  · refine ExecLe.pop_cons (b := v) (s := V) rfl ?_
    cases v
    · exact (ExecLe.push 12 false _).cast (by simp) le_rfl
    · exact (ExecLe.push 12 true _).cast (by simp) le_rfl

theorem bdv_ex_vP (c : Bool) :
    ExecLe (bdv_vP c) (bdv_st R Q P V W U S)
      (if (V.map (· == c)).headD false = true then .halt false
        else .norm (bdv_st R Q P V.tail (V.take 1 ++ W) U S)) 2 := by
  rcases V with _ | ⟨v, V⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp) le_rfl
  · refine ExecLe.pop_cons (b := v) (s := V) rfl ?_
    cases v <;> cases c <;> simp only [bdv_pf, bdv_u11, Bool.false_eq_true, if_false,
      if_true] <;>
      first
      | exact (ExecLe.halt false _).cast (by simp) le_rfl
      | exact (ExecLe.push 12 _ _).cast (by simp) le_rfl

theorem bdv_hit_cons (s : SatSym) (t : List SatSym) (L : Str) :
    hsv_hit (s :: t) L = (hsv_hit [s] L || hsv_hit t L.tail) := by
  cases L <;> simp [hsv_hit]

theorem bdv_ex_sym (c : Bool) {s : SatSym} (hs : s ≠ sep) :
    ExecLe (hsv_sel s (bdv_cp false false .brk) (bdv_cp false true bdv_vZ)
        (bdv_cp true false (bdv_vP c)) (bdv_cp true true bdv_vZ)) (bdv_st R Q P V W U S)
      (if hsv_hit [s] (V.map (· == c)) = true then .halt false
        else .norm (bdv_st R Q ((ic s).reverse ++ P) V.tail (V.take 1 ++ W) U S)) 4 := by
  cases s with
  | sep => exact absurd rfl hs
  | zero =>
    have := bdv_ex_cp (R := R) (Q := Q) (P := P) (V := V) (W := W) (U := U) (S := S) false true
      bdv_ex_vZ
    refine this.cast ?_ le_rfl
    have : hsv_hit [zero] (V.map (· == c)) = false := by cases V <;> simp [hsv_hit]
    simp [this, ic]
  | neg =>
    have := bdv_ex_cp (R := R) (Q := Q) (P := P) (V := V) (W := W) (U := U) (S := S) true true
      bdv_ex_vZ
    refine this.cast ?_ le_rfl
    have : hsv_hit [neg] (V.map (· == c)) = false := by cases V <;> simp [hsv_hit]
    simp [this, ic]
  | pos =>
    have := bdv_ex_cp (R := R) (Q := Q) (P := P) (V := V) (W := W) (U := U) (S := S) true false
      (bdv_ex_vP c)
    refine this.cast ?_ le_rfl
    have : hsv_hit [pos] (V.map (· == c)) = (V.map (· == c)).headD false := by
      cases V <;> simp [hsv_hit]
    rw [this]
    split_ifs <;> simp [ic]

theorem bdv_ex_scan (c : Bool) (Q' : Str) : ∀ (t : List SatSym) (P V W : Str), sep ∉ t →
    ExecLe (bdv_sL c) (bdv_st R (t.flatMap ic ++ false :: false :: Q') P V W U S)
      (if hsv_hit t (V.map (· == c)) = true then .halt false else
        .norm (bdv_st R Q' ((t.flatMap ic ++ [false, false]).reverse ++ P) (V.drop t.length)
          ((V.take t.length).reverse ++ W) U S))
      (6 * t.length + 5)
  | [], P, V, W, _ => by
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) (cZ := bdv_cp false true bdv_vZ)
      (cP := bdv_cp true false (bdv_vP c)) (cN := bdv_cp true true bdv_vZ)
      (cS := bdv_cp false false .brk) (Q := Q') sep
      (σ := bdv_st R (false :: false :: Q') P V W U S) rfl
      (by rw [bdv_u3]; exact bdv_ex_cp false false (ExecLe.brk _))
    exact (ExecLe.loop_brk hb).cast (by simp [hsv_hit]) (by simp)
  | s :: t, P, V, W, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hsym := bdv_ex_sym (R := R) (Q := t.flatMap ic ++ false :: false :: Q') (P := P) (V := V)
      (W := W) (U := U) (S := S) c hs
    have hq : bdv_st R ((s :: t).flatMap ic ++ false :: false :: Q') P V W U S 3 =
        ic s ++ (t.flatMap ic ++ false :: false :: Q') := by simp
    rw [bdv_hit_cons]
    by_cases hb : hsv_hit [s] (V.map (· == c)) = true
    · rw [if_pos hb] at hsym
      have := dsv_pop2 (cE := .halt false) (cX := .halt false) s hq (by rw [bdv_u3]; exact hsym)
      exact (ExecLe.loop_halt this).cast (by simp [hb]) (by simp; omega)
    · rw [if_neg hb] at hsym
      have h1 := dsv_pop2 (cE := .halt false) (cX := .halt false) s hq (by rw [bdv_u3]; exact hsym)
      have ih := bdv_ex_scan c Q' t ((ic s).reverse ++ P) V.tail (V.take 1 ++ W)
        (fun e => hr (List.mem_cons_of_mem _ e))
      refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
      rw [Bool.not_eq_true] at hb
      rw [hb, Bool.false_or, ← List.map_tail]
      split_ifs
      · rfl
      · rcases V with _ | ⟨v, V⟩ <;> simp
end Scan

/-! ## Pass A: reading the colours -/

def bdv_aRow (b : Bool) : Cmd := .seq (.push 12 b) (.seq (.push 13 b) (bdv_sL false))

def bdv_aR : Cmd := .pop 0 (bdv_aRow false) (bdv_aRow false) (bdv_aRow true)

def bdv_aB : Cmd := .pop 3 .brk (.seq (.push 3 false) bdv_aR) (.seq (.push 3 true) bdv_aR)

def bdv_aL : Cmd := .loop bdv_aB

theorem bdv_ex_aR {R Q P V W U S : Str} {res : Res} {T : ℕ}
    (h : ExecLe (bdv_aRow (R.headD false)) (bdv_st R.tail Q P V W U S) res T) :
    ExecLe bdv_aR (bdv_st R Q P V W U S) res (T + 1) := by
  rcases R with _ | ⟨b, R⟩
  · exact ExecLe.pop_nil rfl h
  · refine ExecLe.pop_cons (b := b) (s := R) rfl ?_
    rw [bdv_u0]; cases b <;> exact h

theorem bdv_ex_aRow (R Q' P W U : Str) (b : Bool) (r : List SatSym) (hr : sep ∉ r) :
    ExecLe (bdv_aRow b) (bdv_st R (r.flatMap ic ++ false :: false :: Q') P [] W U [])
      (.norm (bdv_st R Q' ((r.flatMap ic ++ [false, false]).reverse ++ P) [] (b :: W) (b :: U)
        [])) (6 * r.length + 7) := by
  have h1 := ExecLe.push 12 b (bdv_st R (r.flatMap ic ++ false :: false :: Q') P [] W U [])
  rw [bdv_st_12, bdv_u12] at h1
  have h2 := ExecLe.push 13 b (bdv_st R (r.flatMap ic ++ false :: false :: Q') P [] (b :: W) U [])
  rw [bdv_st_13, bdv_u13] at h2
  have h3 := bdv_ex_scan (R := R) (U := b :: U) (S := []) false Q' r P [] (b :: W) hr
  simp only [List.map_nil, hsv_hit_nil, Bool.false_eq_true, if_false, List.drop_nil,
    List.take_nil, List.reverse_nil, List.nil_append] at h3
  exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by omega)

theorem bdv_ex_passA : ∀ (rows : List (List SatSym)) (R P W U : Str), (∀ r ∈ rows, sep ∉ r) →
    ExecLe bdv_aL (bdv_st R (enc rows) P [] W U [])
      (.norm (bdv_st (R.drop rows.length) [] ((enc rows).reverse ++ P) []
        ((hsv_pad R rows.length).reverse ++ W) ((hsv_pad R rows.length).reverse ++ U) []))
      (6 * (rows.map List.length).sum + 12 * rows.length + 2)
  | [], R, P, W, U, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast ?_ (by simp)
    simp [hsv_pad, enc]
  | r :: rows, R, P, W, U, hrows => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r' ∈ rows, sep ∉ r' := fun r' h => hrows r' (by simp [h])
    obtain ⟨b0, s0, hbs⟩ : ∃ b s, r.flatMap ic ++ false :: false :: enc rows = b :: s :=
      List.exists_cons_of_ne_nil (by simp)
    have h1 := bdv_ex_aRow R.tail (enc rows) P W U (R.headD false) r hr
    rw [← enc_cons] at h1
    have hb := dsv_peek (by rw [bdv_st_3, enc_cons]; exact hbs) (bdv_ex_aR h1)
    have ih := bdv_ex_passA rows R.tail ((r.flatMap ic ++ [false, false]).reverse ++ P)
      (R.headD false :: W) (R.headD false :: U) hrs
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; ring_nf; omega)
    have hpad : hsv_pad R (r :: rows).length = R.headD false :: hsv_pad R.tail rows.length := rfl
    rw [hpad]
    simp [List.drop_tail, enc_cons]

/-! ## Pass B: the colour scan -/

def bdv_bRow (c : Bool) : Cmd := .seq (bdv_sL c) (move 12 11)

def bdv_bR : Cmd := .pop 14 (.halt false) (bdv_bRow false) (bdv_bRow true)

def bdv_bB : Cmd := .pop 3 .brk (.seq (.push 3 false) bdv_bR) (.seq (.push 3 true) bdv_bR)

def bdv_bL : Cmd := .loop bdv_bB

theorem bdv_ex_passB (R C : Str) : ∀ (rows : List (List SatSym)) (P S : Str),
    (∀ r ∈ rows, sep ∉ r) → S.length = rows.length →
    ExecLe bdv_bL (bdv_st R (enc rows) P C [] [] S)
      (if bdv_ok C rows S = true then .norm (bdv_st R [] ((enc rows).reverse ++ P) C [] [] [])
        else .halt false)
      (8 * (rows.map List.length).sum + 12 * rows.length + 2)
  | [], P, S, _, hS => by
    rw [List.length_eq_zero_iff.1 hS]
    refine (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast ?_ (by simp)
    simp [bdv_ok, enc]
  | r :: rows, P, S, hrows, hS => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r' ∈ rows, sep ∉ r' := fun r' h => hrows r' (by simp [h])
    obtain ⟨c, S', rfl⟩ : ∃ c S', S = c :: S' := List.exists_cons_of_ne_nil
      (by rintro rfl; simp at hS)
    have hS' : S'.length = rows.length := by simpa using hS
    obtain ⟨b0, s0, hbs⟩ : ∃ b s, r.flatMap ic ++ false :: false :: enc rows = b :: s :=
      List.exists_cons_of_ne_nil (by simp)
    have hsc := bdv_ex_scan (R := R) (U := []) (S := S') c (enc rows) r P C [] hr
    have hpk : bdv_st R (enc (r :: rows)) P C [] [] (c :: S') 3 = b0 :: s0 := by
      rw [bdv_st_3, enc_cons]; exact hbs
    have hok : bdv_ok C (r :: rows) (c :: S') =
        (!hsv_hit r (C.map (· == c)) && bdv_ok C rows S') := rfl
    have hT : 8 * ((r :: rows).map List.length).sum + 12 * (r :: rows).length + 2 =
        (8 * r.length + 12) + (8 * (rows.map List.length).sum + 12 * rows.length + 2) := by
      simp; ring
    rw [hok, hT]
    by_cases hh : hsv_hit r (C.map (· == c)) = true
    · rw [if_pos hh] at hsc
      have hb : ExecLe bdv_bR (bdv_st R (enc (r :: rows)) P C [] [] (c :: S')) (.halt false)
          (6 * r.length + 5 + 1) := by
        refine ExecLe.pop_cons (b := c) (s := S') rfl ?_
        rw [bdv_u14, enc_cons]
        cases c <;> exact ExecLe.seq_halt hsc
      exact (ExecLe.loop_halt (dsv_peek hpk hb)).cast (by simp [hh]) (by omega)
    · rw [if_neg hh, List.append_nil] at hsc
      have hM := exec_move (a := 12) (b := 11) (by decide) _ _ (bdv_st_12 (R := R)
        (Q := enc rows) (P := (r.flatMap ic ++ [false, false]).reverse ++ P)
        (V := C.drop r.length) (W := (C.take r.length).reverse) (U := []) (S := S'))
      simp only [bdv_u12, bdv_u11, bdv_st_11, List.reverse_reverse, List.take_append_drop] at hM
      have hb : ExecLe bdv_bR (bdv_st R (enc (r :: rows)) P C [] [] (c :: S'))
          (.norm (bdv_st R (enc rows) ((r.flatMap ic ++ [false, false]).reverse ++ P) C [] []
            S')) (6 * r.length + 5 + (2 * r.length + 2) + 1) := by
        refine ExecLe.pop_cons (b := c) (s := S') rfl ?_
        rw [bdv_u14, enc_cons]
        have : (C.take r.length).reverse.length ≤ r.length := by simp
        have := hsc.seq_norm ((ExecLe.of hM).mono (show _ ≤ 2 * r.length + 2 by omega))
        cases c <;> exact this
      have ih := bdv_ex_passB R C rows ((r.flatMap ic ++ [false, false]).reverse ++ P) S' hrs hS'
      refine (ExecLe.loop_norm (dsv_peek hpk hb) ih).cast ?_ (by omega)
      simp only [hh, Bool.not_false, Bool.true_and]
      split_ifs <;> simp [enc_cons]

end Pnp.Karp.BipDS
