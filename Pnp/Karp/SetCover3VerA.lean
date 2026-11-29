import Pnp.Karp.SetCover3
import Pnp.Karp.SetCoverVer

/-!
# SET COVER with sets of size ≤ 3 ∈ NP: the size-check pass

`s3v_pass` scans the internal code `S.flatMap ic` of a symbol list `S` on stack `3` (copying
it, reversed, onto stack `2`), keeping a unary counter of the `pos` entries still allowed in
the current row on stack `1` (reset to `3` at each `sep`; halt `false` when a `pos` is read
with the counter empty).  At the end the counter is emptied and stack `2` moved back onto `3`,
so the stacks are restored (`s3v_ex_pass`).

`s3v_chkF_rows`: for rows without `sep`, the pass succeeds on `L.flatMap (· ++ [sep])` iff
every row has at most three `pos` entries.
-/

namespace Pnp.Karp.SetCover3

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover

/-! ## Semantics -/

/-- One symbol: the new counter (`none`: reject). -/
def s3v_st1 (c : ℕ) : SatSym → Option ℕ
  | sep => some 3
  | pos => if c = 0 then none else some (c - 1)
  | _ => some c

/-- The final counter of the pass (`none`: reject). -/
def s3v_chkF : ℕ → List SatSym → Option ℕ
  | c, [] => some c
  | c, s :: S => (s3v_st1 c s).bind (fun c' => s3v_chkF c' S)

theorem s3v_st1_le {c c' : ℕ} (s : SatSym) (hc : c ≤ 3) (h : s3v_st1 c s = some c') : c' ≤ 3 := by
  cases s <;> simp [s3v_st1] at h <;> omega

theorem s3v_chkF_le : ∀ (S : List SatSym) (c c' : ℕ), c ≤ 3 → s3v_chkF c S = some c' → c' ≤ 3
  | [], c, c', hc, h => by simp only [s3v_chkF, Option.some.injEq] at h; omega
  | s :: S, c, c', hc, h => by
    simp only [s3v_chkF] at h
    rcases hs : s3v_st1 c s with _ | c₁
    · rw [hs] at h; simp at h
    · rw [hs] at h
      exact s3v_chkF_le S c₁ c' (s3v_st1_le s hc hs) h

theorem s3v_chkF_row (S : List SatSym) : ∀ (r : List SatSym) (c : ℕ), sep ∉ r →
    s3v_chkF c (r ++ sep :: S) = if r.count pos ≤ c then s3v_chkF 3 S else none
  | [], c, _ => by simp [s3v_chkF, s3v_st1]
  | s :: r, c, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    rw [List.cons_append, s3v_chkF]
    cases s with
    | sep => exact absurd rfl hs
    | pos =>
      simp only [s3v_st1, List.count_cons_self]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, if_false, Option.bind_some, s3v_chkF_row S r (c - 1) hr']
        congr 1; apply propext; omega
    | zero => simp [s3v_st1, s3v_chkF_row S r c hr']
    | neg => simp [s3v_st1, s3v_chkF_row S r c hr']

theorem s3v_chkF_rows : ∀ L : List (List SatSym), (∀ r ∈ L, sep ∉ r) →
    ((s3v_chkF 3 (L.flatMap (· ++ [sep]))).isSome = true ↔ ∀ r ∈ L, r.count pos ≤ 3)
  | [], _ => by simp [s3v_chkF]
  | r :: L, h => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      s3v_chkF_row _ r 3 (h r (by simp)), List.forall_mem_cons]
    by_cases hc : r.count pos ≤ 3
    · rw [if_pos hc, s3v_chkF_rows L (fun r' hr' => h r' (by simp [hr']))]
      simp [hc]
    · rw [if_neg hc]; simp [hc]

/-! ## Stack layout -/

/-- The stacks during the pass: `1` the counter `C`, `2` the copy `D`, `3` the input `Q`. -/
def s3v_ps (σ : ℕ → Str) (Q D C : Str) : ℕ → Str := fun j =>
  if j = 1 then C else if j = 2 then D else if j = 3 then Q else σ j

local macro "s3v_stx" : tactic =>
  `(tactic| (funext j; simp only [s3v_ps, update_apply]; split_ifs <;> simp_all))

section St
variable {σ : ℕ → Str} {Q D C : Str}
@[simp] theorem s3v_ps_1 : s3v_ps σ Q D C 1 = C := rfl
@[simp] theorem s3v_ps_2 : s3v_ps σ Q D C 2 = D := rfl
@[simp] theorem s3v_ps_3 : s3v_ps σ Q D C 3 = Q := rfl
@[simp] theorem s3v_u1 (C' : Str) : update (s3v_ps σ Q D C) 1 C' = s3v_ps σ Q D C' := by s3v_stx
@[simp] theorem s3v_u2 (D' : Str) : update (s3v_ps σ Q D C) 2 D' = s3v_ps σ Q D' C := by s3v_stx
@[simp] theorem s3v_u3 (Q' : Str) : update (s3v_ps σ Q D C) 3 Q' = s3v_ps σ Q' D C := by s3v_stx
end St

/-! ## One symbol -/

def s3v_k3 : Cmd := .seq (.push 1 true) (.seq (.push 1 true) (.push 1 true))

theorem s3v_ex_k3 (σ : ℕ → Str) (Q D : Str) :
    ExecLe s3v_k3 (s3v_ps σ Q D []) (.norm (s3v_ps σ Q D (List.replicate 3 true))) 3 := by
  have h1 := ExecLe.push 1 true (s3v_ps σ Q D [])
  have h2 := ExecLe.push 1 true (s3v_ps σ Q D [true])
  have h3 := ExecLe.push 1 true (s3v_ps σ Q D [true, true])
  simp only [s3v_ps_1, s3v_u1] at h1 h2 h3
  exact h1.seq_norm (h2.seq_norm h3)

def s3v_act : Bool → Bool → Cmd
  | false, false => .seq (drain 1) s3v_k3
  | true, false => .pop 1 (.halt false) .skip .skip
  | _, _ => .skip

def s3v_c2 (b1 : Bool) : Cmd :=
  .seq (.push 2 b1) (.pop 3 (.halt false) (.seq (.push 2 false) (s3v_act b1 false))
    (.seq (.push 2 true) (s3v_act b1 true)))

def s3v_B : Cmd := .pop 3 .brk (s3v_c2 false) (s3v_c2 true)

def s3v_L : Cmd := .loop s3v_B

theorem s3v_pre {σ : ℕ → Str} {Q D C : Str} (b1 b2 : Bool) {r : Res} {T : ℕ}
    (h : ExecLe (s3v_act b1 b2) (s3v_ps σ Q (b2 :: b1 :: D) C) r T) :
    ExecLe s3v_B (s3v_ps σ (b1 :: b2 :: Q) D C) r (T + 4) := by
  have e1 : (if b1 then s3v_c2 true else s3v_c2 false) = s3v_c2 b1 := by cases b1 <;> rfl
  have e2 : (if b2 then Cmd.seq (.push 2 true) (s3v_act b1 true)
      else Cmd.seq (.push 2 false) (s3v_act b1 false)) = .seq (.push 2 b2) (s3v_act b1 b2) := by
    cases b2 <;> rfl
  have hq := ExecLe.push 2 b2 (s3v_ps σ Q (b1 :: D) C)
  simp only [s3v_ps_2, s3v_u2] at hq
  have hi : ExecLe (.pop 3 (.halt false) (.seq (.push 2 false) (s3v_act b1 false))
      (.seq (.push 2 true) (s3v_act b1 true))) (s3v_ps σ (b2 :: Q) (b1 :: D) C) r (1 + T + 1) :=
    ExecLe.pop_cons (b := b2) (s := Q) rfl (by rw [s3v_u3, e2]; exact hq.seq_norm h)
  have hp := ExecLe.push 2 b1 (s3v_ps σ (b2 :: Q) D C)
  simp only [s3v_ps_2, s3v_u2] at hp
  have hc : ExecLe (s3v_c2 b1) (s3v_ps σ (b2 :: Q) D C) r (1 + (1 + T + 1)) := hp.seq_norm hi
  exact (ExecLe.pop_cons (b := b1) (s := b2 :: Q) rfl (by rw [s3v_u3, e1]; exact hc)).cast rfl
    (by omega)

/-- The result of the pass (or of one step) for a counter value. -/
def s3v_res (σ : ℕ → Str) (Q D : Str) : Option ℕ → Res
  | none => .halt false
  | some c => .norm (s3v_ps σ Q D (List.replicate c true))

theorem s3v_ex_sym (σ : ℕ → Str) (Q D : Str) (c : ℕ) (hc : c ≤ 3) (s : SatSym) :
    ExecLe s3v_B (s3v_ps σ (ic s ++ Q) D (List.replicate c true))
      (s3v_res σ Q ((ic s).reverse ++ D) (s3v_st1 c s)) 17 := by
  cases s with
  | sep =>
    refine (s3v_pre false false ?_).cast rfl (le_refl 17)
    have hd := ExecLe.of (exec_drain 1 (List.replicate c true)
      (s3v_ps σ Q (false :: false :: D) (List.replicate c true)) rfl)
    rw [s3v_u1] at hd
    have hk := s3v_ex_k3 σ Q (false :: false :: D)
    exact (hd.seq_norm hk).cast (by simp [s3v_res, s3v_st1, ic]) (by simp; omega)
  | zero =>
    refine (s3v_pre (T := 13) false true ?_).cast rfl (by omega)
    exact (ExecLe.skip _).cast (by simp [s3v_res, s3v_st1, ic]) (by omega)
  | neg =>
    refine (s3v_pre (T := 13) true true ?_).cast rfl (by omega)
    exact (ExecLe.skip _).cast (by simp [s3v_res, s3v_st1, ic]) (by omega)
  | pos =>
    refine (s3v_pre (T := 13) true false ?_).cast rfl (by omega)
    show ExecLe (.pop 1 (.halt false) .skip .skip) _ _ 13
    rcases c with _ | c
    · exact (ExecLe.pop_nil rfl (ExecLe.halt false _)).cast (by simp [s3v_res, s3v_st1])
        (by omega)
    · refine (ExecLe.pop_same (b := true) (s := List.replicate c true)
        (by simp [List.replicate_succ]) (ExecLe.skip _)).cast ?_ (by omega)
      simp [s3v_res, s3v_st1, ic]

theorem s3v_ex_L (σ : ℕ → Str) : ∀ (S : List SatSym) (D : Str) (c : ℕ), c ≤ 3 →
    ExecLe s3v_L (s3v_ps σ (S.flatMap ic) D (List.replicate c true))
      (s3v_res σ [] ((S.flatMap ic).reverse ++ D) (s3v_chkF c S)) (17 * S.length + 2)
  | [], D, c, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast ?_ (by simp)
    simp [s3v_res, s3v_chkF]
  | s :: S, D, c, hc => by
    have h := s3v_ex_sym σ (S.flatMap ic) D c hc s
    rw [List.flatMap_cons]
    rcases hs : s3v_st1 c s with _ | c'
    · rw [hs] at h
      exact (ExecLe.loop_halt h).cast (by simp [s3v_res, s3v_chkF, hs]) (by simp; omega)
    · rw [hs] at h
      have ih := s3v_ex_L σ S ((ic s).reverse ++ D) c' (s3v_st1_le s hc hs)
      exact (ExecLe.loop_norm h ih).cast (by simp [s3v_chkF, hs]) (by simp; omega)

/-! ## The pass -/

def s3v_pass : Cmd := .seq s3v_k3 (.seq s3v_L (.seq (drain 1) (move 2 3)))

theorem s3v_ex_pass (σ : ℕ → Str) (S : List SatSym) (h1 : σ 1 = []) (h2 : σ 2 = [])
    (h3 : σ 3 = S.flatMap ic) :
    ExecLe s3v_pass σ (if (s3v_chkF 3 S).isSome then .norm σ else .halt false)
      (21 * S.length + 20) := by
  have e : σ = s3v_ps σ (S.flatMap ic) [] [] := by
    funext j; simp only [s3v_ps]; split_ifs <;> subst_vars <;> simp [*]
  rw [e]
  set X := S.flatMap ic
  have hX : X.length = 2 * S.length := length_flatMap_ic S
  have hk := s3v_ex_k3 σ X []
  have hL := s3v_ex_L σ S [] 3 le_rfl
  rcases hc : s3v_chkF 3 S with _ | c
  · rw [hc] at hL
    exact (hk.seq_norm (ExecLe.seq_halt hL)).cast (by simp) (by omega)
  · rw [hc] at hL
    have hc3 := s3v_chkF_le S 3 c le_rfl hc
    have hd := ExecLe.of (exec_drain 1 (List.replicate c true)
      (s3v_ps σ [] (X.reverse ++ []) (List.replicate c true)) rfl)
    rw [s3v_u1] at hd
    have hm := ExecLe.of (exec_move (a := 2) (b := 3) (by decide) (X.reverse ++ [])
      (s3v_ps σ [] (X.reverse ++ []) []) rfl)
    simp only [s3v_u2, s3v_u3, s3v_ps_3, List.append_nil, List.reverse_reverse] at hm
    simp only [List.append_nil] at hd hL
    refine (hk.seq_norm (hL.seq_norm (hd.seq_norm hm))).cast (by simp) ?_
    simp only [List.length_replicate, List.length_reverse, hX]; omega

end Pnp.Karp.SetCover3
