import Pnp.Karp.TestColl
import Pnp.Karp.SetCoverVer

/-!
# MINIMUM TEST COLLECTION ∈ NP: the stack layout and the pair update

The verifier (`Pnp/Karp/TestCollVerB.lean`) extends the stack layout `xv_st` of the X3C / SET
COVER verifiers (`Pnp/Karp/X3CVer.lean`, `Pnp/Karp/SetCoverVer.lean`) by four stacks:

* `7`: the pair vector `P` (one bit per pair `p < p'` of positions, in the triangular order
  `(0,1), …, (0,N-1), (1,2), …`; bit set: the pair is separated by a selected row so far);
* `8`: the new pair vector (reversed);  `9`: a temporary;  `10`: a vector of `false`s.

* `tcv_frame`: a command that only uses the stacks `< 7` (and no `call`) runs the same way when
  the stacks `≥ 7` hold arbitrary data; this transports the SET COVER row scan `scv_rC`;
* `tcv_U`: the pair update: with the bit vector `c` (`= ` the current selected row, length `N`)
  on stack `4`, it ORs the vector `tcv_tri c []` (bit of the pair `(p, p')`: `c p xor c p'`)
  into `P`, and leaves `false ^ N` on stack `4` (`tcv_ex_U`).
-/

namespace Pnp.Karp.TestColl

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover

/-! ## A frame lemma -/

/-- The command uses only stacks `< 7` and no `call`. -/
def tcv_okb : Cmd → Bool
  | .push k _ => decide (k < 7)
  | .pop k a b c => decide (k < 7) && tcv_okb a && tcv_okb b && tcv_okb c
  | .seq c d => tcv_okb c && tcv_okb d
  | .loop c => tcv_okb c
  | .call .. => false
  | .skip => true
  | .halt _ => true
  | .brk => true

/-- The stacks `σ` below `7`, `τ` from `7` on. -/
def tcv_lift (σ τ : ℕ → Str) : ℕ → Str := fun j => if j < 7 then σ j else τ j

/-- Lift a result. -/
def tcv_rmap (τ : ℕ → Str) : Res → Res
  | .norm σ => .norm (tcv_lift σ τ)
  | .brk σ => .brk (tcv_lift σ τ)
  | .halt b => .halt b

theorem tcv_lift_lt {σ τ : ℕ → Str} {k : ℕ} (hk : k < 7) : tcv_lift σ τ k = σ k := by
  simp [tcv_lift, hk]

theorem tcv_lift_update {σ τ : ℕ → Str} {k : ℕ} (hk : k < 7) (s : Str) :
    update (tcv_lift σ τ) k s = tcv_lift (update σ k s) τ := by
  funext j
  simp only [tcv_lift, update_apply]
  split_ifs <;> first | rfl | omega

theorem tcv_frame {c : Cmd} {σ : ℕ → Str} {r : Res} {t : ℕ} (h : Exec c σ r t) (τ : ℕ → Str) :
    tcv_okb c = true → Exec c (tcv_lift σ τ) (tcv_rmap τ r) t := by
  induction h with
  | push k b σ =>
    intro hc
    have hk : k < 7 := by simpa [tcv_okb] using hc
    refine (Exec.push k b _).cast ?_ rfl
    simp only [tcv_rmap, tcv_lift_lt hk, tcv_lift_update hk]
  | pop_nil hk _ ih =>
    intro hc
    simp only [tcv_okb, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact Exec.pop_nil (by rw [tcv_lift_lt hc.1.1.1]; exact hk) (ih hc.1.1.2)
  | @pop_cons k cn cf ct σ b s r t hk _ ih =>
    intro hc
    simp only [tcv_okb, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine Exec.pop_cons (by rw [tcv_lift_lt hc.1.1.1]; exact hk) ?_
    rw [tcv_lift_update hc.1.1.1]
    exact ih (by cases b <;> simp [hc])
  | seq_norm _ _ ih1 ih2 =>
    intro hc
    simp only [tcv_okb, Bool.and_eq_true] at hc
    exact Exec.seq_norm (ih1 hc.1) (ih2 hc.2)
  | seq_brk _ ih =>
    intro hc
    simp only [tcv_okb, Bool.and_eq_true] at hc
    exact Exec.seq_brk (ih hc.1)
  | seq_halt _ ih =>
    intro hc
    simp only [tcv_okb, Bool.and_eq_true] at hc
    exact Exec.seq_halt (ih hc.1)
  | skip σ => intro _; exact Exec.skip _
  | halt b σ => intro _; exact Exec.halt b _
  | brk σ => intro _; exact Exec.brk _
  | loop_norm _ _ ih1 ih2 =>
    intro hc
    exact Exec.loop_norm (ih1 hc) (ih2 hc)
  | loop_brk _ ih => intro hc; exact Exec.loop_brk (ih hc)
  | loop_halt _ ih => intro hc; exact Exec.loop_halt (ih hc)
  | call => intro hc; simp [tcv_okb] at hc

theorem tcv_frameLe {c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ} (h : ExecLe c σ r T)
    (τ : ℕ → Str) (hc : tcv_okb c = true) : ExecLe c (tcv_lift σ τ) (tcv_rmap τ r) T := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, tcv_frame h τ hc⟩

/-! ## Stack layout -/

/-- The extra stacks `7, 8, 9, 10`. -/
def tcv_ex (P A B Z : Str) : ℕ → Str := fun j =>
  if j = 7 then P else if j = 8 then A else if j = 9 then B else if j = 10 then Z else []

/-- The stacks of the verifier. -/
def tcv_st (R Q V W K P A B Z : Str) : ℕ → Str := tcv_lift (xv_st R Q V W K) (tcv_ex P A B Z)

local macro "tcv_stx" : tactic =>
  `(tactic| (funext j; simp only [tcv_st, tcv_lift, tcv_ex, xv_st, update_apply]; split_ifs <;> first | rfl | omega))

section St
variable {R Q V W K P A B Z : Str}
@[simp] theorem tcv_st_0 : tcv_st R Q V W K P A B Z 0 = R := rfl
@[simp] theorem tcv_st_3 : tcv_st R Q V W K P A B Z 3 = Q := rfl
@[simp] theorem tcv_st_4 : tcv_st R Q V W K P A B Z 4 = V := rfl
@[simp] theorem tcv_st_5 : tcv_st R Q V W K P A B Z 5 = W := rfl
@[simp] theorem tcv_st_6 : tcv_st R Q V W K P A B Z 6 = K := rfl
@[simp] theorem tcv_st_7 : tcv_st R Q V W K P A B Z 7 = P := rfl
@[simp] theorem tcv_st_8 : tcv_st R Q V W K P A B Z 8 = A := rfl
@[simp] theorem tcv_st_9 : tcv_st R Q V W K P A B Z 9 = B := rfl
@[simp] theorem tcv_st_10 : tcv_st R Q V W K P A B Z 10 = Z := rfl
@[simp] theorem tcv_u0 (R' : Str) :
    update (tcv_st R Q V W K P A B Z) 0 R' = tcv_st R' Q V W K P A B Z := by tcv_stx
@[simp] theorem tcv_u3 (Q' : Str) :
    update (tcv_st R Q V W K P A B Z) 3 Q' = tcv_st R Q' V W K P A B Z := by tcv_stx
@[simp] theorem tcv_u4 (V' : Str) :
    update (tcv_st R Q V W K P A B Z) 4 V' = tcv_st R Q V' W K P A B Z := by tcv_stx
@[simp] theorem tcv_u7 (P' : Str) :
    update (tcv_st R Q V W K P A B Z) 7 P' = tcv_st R Q V W K P' A B Z := by tcv_stx
@[simp] theorem tcv_u8 (A' : Str) :
    update (tcv_st R Q V W K P A B Z) 8 A' = tcv_st R Q V W K P A' B Z := by tcv_stx
@[simp] theorem tcv_u9 (B' : Str) :
    update (tcv_st R Q V W K P A B Z) 9 B' = tcv_st R Q V W K P A B' Z := by tcv_stx
@[simp] theorem tcv_u10 (Z' : Str) :
    update (tcv_st R Q V W K P A B Z) 10 Z' = tcv_st R Q V W K P A B Z' := by tcv_stx
end St

theorem tcv_st_nil (R Q V W K : Str) : tcv_st R Q V W K [] [] [] [] = xv_st R Q V W K := by
  funext j; simp only [tcv_st, tcv_lift, tcv_ex, xv_st]
  split_ifs <;> first | rfl | omega

/-- The SET COVER row scan, on the extended layout. -/
theorem tcv_ex_rC (sel : Bool) (R Q' : Str) (r : List SatSym) (V K P : Str) (hr : sep ∉ r) :
    ExecLe (scv_rC sel) (tcv_st R (r.flatMap ic ++ false :: false :: Q') V [] K P [] [] [])
      (if sel && K.isEmpty then .halt false else
        .norm (tcv_st R Q' (scv_or sel r V) [] (if sel then K.tail else K) P [] [] []))
      (4 * r.length + 4 * V.length + 8) := by
  have h := tcv_frameLe (scv_ex_rC sel R Q' r V K hr) (tcv_ex P [] [] [])
    (by cases sel <;> rfl)
  refine h.cast ?_ le_rfl
  split <;> rfl

/-! ## The pair update: semantics -/

/-- The inner scan: `X` against the head bit `a`, ORed into `P`. -/
def tcv_in (a : Bool) : Str → Str → Str
  | [], _ => []
  | x :: X, P => (P.headD false || (a ^^ x)) :: tcv_in a X P.tail

/-- The pair vector `P` ORed with the pair bits of `c` (triangular order). -/
def tcv_tri : Str → Str → Str
  | [], _ => []
  | a :: X, P => tcv_in a X P ++ tcv_tri X (P.drop X.length)

/-- The number of pairs of `n` positions. -/
def tcv_tl : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + tcv_tl n

theorem tcv_tl_le : ∀ n, tcv_tl n ≤ n * n
  | 0 => le_rfl
  | n + 1 => by have := tcv_tl_le n; simp only [tcv_tl]; nlinarith

theorem tcv_in_length (a : Bool) : ∀ (X P : Str), (tcv_in a X P).length = X.length
  | [], _ => rfl
  | _ :: X, P => by simp [tcv_in, tcv_in_length a X]

theorem tcv_tri_length : ∀ (c P : Str), (tcv_tri c P).length = tcv_tl c.length
  | [], _ => rfl
  | a :: X, P => by simp [tcv_tri, tcv_tl, tcv_in_length, tcv_tri_length X]

/-! ## The pair update: the program -/

def tcv_iB (a x : Bool) : Cmd :=
  .seq (.push 9 x) (.pop 7 (.push 8 (a ^^ x)) (.push 8 (a ^^ x)) (.push 8 true))

def tcv_iL (a : Bool) : Cmd := .loop (.pop 4 .brk (tcv_iB a false) (tcv_iB a true))

def tcv_oC (a : Bool) : Cmd := .seq (.push 10 false) (.seq (tcv_iL a) (move 9 4))

def tcv_oB : Cmd := .pop 4 .brk (tcv_oC false) (tcv_oC true)

def tcv_oL : Cmd := .loop tcv_oB

/-- The pair update. -/
def tcv_U : Cmd := .seq tcv_oL (.seq (move 8 7) (move 10 4))

theorem tcv_ex_iB (a x : Bool) (R Q X W K P A B Z : Str) :
    ExecLe (tcv_iB a x) (tcv_st R Q X W K P A B Z)
      (.norm (tcv_st R Q X W K P.tail ((P.headD false || (a ^^ x)) :: A) (x :: B) Z)) 3 := by
  have h1 := ExecLe.push 9 x (tcv_st R Q X W K P A B Z)
  rw [tcv_st_9, tcv_u9] at h1
  refine (h1.seq_norm (T₂ := 2) ?_).cast rfl le_rfl
  rcases P with _ | ⟨v, P⟩
  · refine ExecLe.pop_nil rfl ((ExecLe.push 8 _ _).cast ?_ le_rfl)
    simp
  · refine ExecLe.pop_cons (b := v) (s := P) rfl ?_
    rw [tcv_u7]
    cases v
    · exact (ExecLe.push 8 _ _).cast (by simp) le_rfl
    · exact (ExecLe.push 8 _ _).cast (by simp) le_rfl

theorem tcv_ex_iL (a : Bool) (R Q W K Z : Str) : ∀ (X P A B : Str),
    ExecLe (tcv_iL a) (tcv_st R Q X W K P A B Z)
      (.norm (tcv_st R Q [] W K (P.drop X.length) ((tcv_in a X P).reverse ++ A)
        (X.reverse ++ B) Z)) (4 * X.length + 2)
  | [], P, A, B => by
    exact (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp [tcv_in]) le_rfl
  | x :: X, P, A, B => by
    have hb : ExecLe (.pop 4 .brk (tcv_iB a false) (tcv_iB a true))
        (tcv_st R Q (x :: X) W K P A B Z)
        (.norm (tcv_st R Q X W K P.tail ((P.headD false || (a ^^ x)) :: A) (x :: B) Z)) 4 := by
      refine ExecLe.pop_cons (b := x) (s := X) rfl ?_
      rw [tcv_u4]
      cases x
      · exact tcv_ex_iB a false R Q X W K P A B Z
      · exact tcv_ex_iB a true R Q X W K P A B Z
    have ih := tcv_ex_iL a R Q W K Z X P.tail ((P.headD false || (a ^^ x)) :: A) (x :: B)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [tcv_in, List.drop_tail]

theorem tcv_ex_oL (R Q W K : Str) : ∀ (c P A Z : Str),
    ExecLe tcv_oL (tcv_st R Q c W K P A [] Z)
      (.norm (tcv_st R Q [] W K (P.drop (tcv_tl c.length)) ((tcv_tri c P).reverse ++ A) []
        (List.replicate c.length false ++ Z))) ((6 * c.length + 6) * c.length + 2)
  | [], P, A, Z => by
    exact (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [tcv_tri, tcv_tl]) le_rfl
  | a :: X, P, A, Z => by
    have hC : ExecLe (tcv_oC a) (tcv_st R Q X W K P A [] Z)
        (.norm (tcv_st R Q X W K (P.drop X.length) ((tcv_in a X P).reverse ++ A) []
          (false :: Z))) (6 * X.length + 5) := by
      have h1 := ExecLe.push 10 false (tcv_st R Q X W K P A [] Z)
      rw [tcv_st_10, tcv_u10] at h1
      have h2 := tcv_ex_iL a R Q W K (false :: Z) X P A []
      have h3 := exec_move (a := 9) (b := 4) (by decide) (X.reverse ++ [])
        (tcv_st R Q [] W K (P.drop X.length) ((tcv_in a X P).reverse ++ A) (X.reverse ++ [])
          (false :: Z)) rfl
      rw [tcv_u9, tcv_u4, tcv_st_4] at h3
      refine (h1.seq_norm (h2.seq_norm (ExecLe.of h3))).cast (by simp) (by simp; omega)
    have hb : ExecLe tcv_oB (tcv_st R Q (a :: X) W K P A [] Z)
        (.norm (tcv_st R Q X W K (P.drop X.length) ((tcv_in a X P).reverse ++ A) []
          (false :: Z))) (6 * X.length + 6) := by
      refine ExecLe.pop_cons (b := a) (s := X) rfl ?_
      rw [tcv_u4]
      cases a
      · exact hC
      · exact hC
    have ih := tcv_ex_oL R Q W K X (P.drop X.length) ((tcv_in a X P).reverse ++ A) (false :: Z)
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · simp only [tcv_tri, tcv_tl, List.length_cons, List.drop_drop, List.reverse_append,
        List.append_assoc, List.replicate_succ', List.singleton_append]

    · simp only [List.length_cons]; nlinarith

/-- Cost bound of the pair update. -/
def tcv_TU (N : ℕ) : ℕ := (6 * N + 6) * N + 2 * N * N + 2 * N + 6

theorem tcv_ex_U (R Q W K : Str) (c P : Str) (hP : P.length ≤ tcv_tl c.length) :
    ExecLe tcv_U (tcv_st R Q c W K P [] [] [])
      (.norm (tcv_st R Q (List.replicate c.length false) W K (tcv_tri c P) [] [] []))
      (tcv_TU c.length) := by
  have h1 := tcv_ex_oL R Q W K c P [] []
  rw [List.drop_eq_nil_of_le hP, List.append_nil, List.append_nil] at h1
  have h2 := exec_move (a := 8) (b := 7) (by decide) _
    (tcv_st R Q [] W K [] (tcv_tri c P).reverse [] (List.replicate c.length false)) rfl
  simp only [tcv_u8, tcv_u7, tcv_st_7, tcv_st_8, List.reverse_reverse, List.append_nil] at h2
  have h3 := exec_move (a := 10) (b := 4) (by decide) _
    (tcv_st R Q [] W K (tcv_tri c P) [] [] (List.replicate c.length false)) rfl
  simp only [tcv_u10, tcv_u4, tcv_st_4, tcv_st_10, List.reverse_replicate, List.append_nil] at h3
  have hl := tcv_tl_le c.length
  refine (h1.seq_norm ((ExecLe.of h2).seq_norm (ExecLe.of h3))).cast rfl ?_
  simp only [List.length_reverse, tcv_tri_length, List.length_replicate, tcv_TU]
  nlinarith

end Pnp.Karp.TestColl
