import Pnp.Karp.SchedID
import Pnp.Karp.POKnapVerA

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES ∈ NP: the verifier program, part A

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `mv :: rest`, `Pnp/Karp/SchedID.lean`) and a certificate `y : List Bool`.  The
certificate lists the slots `σ j` in unary, each followed by `false` (`sdv_uv`).

For every task `j < N = ⌊|rest| / 2⌋` (rows `p = rest[2j]`, `d = rest[2j+1]`) the verifier
reads `σ j`, walks the certificate once more comparing every `σ i` (`i < N`) with `σ j`
(`sdv_ok`: `pos` entries `i` of `p` need `σ i < σ j`; `sdv_cnt`: the number of `i` with
`σ i = σ j`, which must be `≤ m`), and checks `σ j < |d|`.

Stack layout (`sdv_st`): `0`: unread certificate `R`; `3`: the code of the remaining rows `Q`;
`4`: `m` (unary); `5`: the whole certificate `Y`; `6`: `N` (unary); `7`: `σ j` (unary); `8`: the
`pos` bits of `p`; `9`: the certificate copy `W` of the inner loop; `10`: the inner counter;
`11`: a temporary (unary); `12`: the count; `13`–`15`: temporaries (empty).
-/

namespace Pnp.Karp.SchedID

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## Semantics -/

/-- A unary segment: the number of leading `true`s, and the rest after the next `false`. -/
def sdv_uv : Str → ℕ × Str
  | [] => (0, [])
  | false :: r => (0, r)
  | true :: r => ((sdv_uv r).1 + 1, (sdv_uv r).2)

theorem sdv_uv_len : ∀ r : Str, (sdv_uv r).1 + (sdv_uv r).2.length ≤ r.length
  | [] => by simp [sdv_uv]
  | false :: r => by simp [sdv_uv]
  | true :: r => by have := sdv_uv_len r; simp [sdv_uv]; omega

theorem sdv_uv_len2 (r : Str) : (sdv_uv r).2.length ≤ r.length := by
  have := sdv_uv_len r; omega

theorem sdv_uv_len1 (r : Str) : (sdv_uv r).1 ≤ r.length := by
  have := sdv_uv_len r; omega

/-- The certificate after `j` segments. -/
def sdv_wd : ℕ → Str → Str
  | 0, W => W
  | k + 1, W => sdv_wd k (sdv_uv W).2

theorem sdv_wd_len : ∀ (k : ℕ) (W : Str), (sdv_wd k W).length ≤ W.length
  | 0, _ => le_rfl
  | k + 1, W => (sdv_wd_len k _).trans (sdv_uv_len2 W)

/-- The value of segment `j`. -/
def sdv_cv (Y : Str) (j : ℕ) : ℕ := (sdv_uv (sdv_wd j Y)).1

theorem sdv_cv_zero (Y : Str) : sdv_cv Y 0 = (sdv_uv Y).1 := rfl
theorem sdv_cv_succ (Y : Str) (j : ℕ) : sdv_cv Y (j + 1) = sdv_cv (sdv_uv Y).2 j := rfl

/-- Precedence check of the inner loop. -/
def sdv_ok (s : ℕ) : ℕ → Str → Str → Bool
  | 0, _, _ => true
  | k + 1, P, W => (!P.headD false || decide ((sdv_uv W).1 < s)) && sdv_ok s k P.tail (sdv_uv W).2

/-- Count of the inner loop. -/
def sdv_cnt (s : ℕ) : ℕ → Str → Str → ℕ
  | 0, _, _ => 0
  | k + 1, P, W => (if (sdv_uv W).1 = s then 1 else 0) + sdv_cnt s k P.tail (sdv_uv W).2

theorem sdv_cnt_le (s : ℕ) : ∀ (k : ℕ) (P W : Str), sdv_cnt s k P W ≤ k
  | 0, _, _ => le_rfl
  | k + 1, P, W => by
    have := sdv_cnt_le s k P.tail (sdv_uv W).2
    simp only [sdv_cnt]; split_ifs <;> omega

/-- What the main loop computes (`m` processors, `Y` the certificate, `n` tasks). -/
def sdv_go (m : ℕ) (Y : Str) (n : ℕ) : List (List SatSym) → Str → Bool
  | p :: d :: rows, R =>
    (sdv_ok (sdv_uv R).1 n (p.map isPos) Y && decide (sdv_cnt (sdv_uv R).1 n (p.map isPos) Y ≤ m)
      && decide ((sdv_uv R).1 < d.length)) && sdv_go m Y n rows (sdv_uv R).2
  | _, _ => true

/-- The answer of the verifier on `(w, y)`. -/
def sdv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | mv :: rest => sdv_go mv.length y (rest.length / 2) rest y
  | [] => false

/-! ## Stack layout -/

/-- The stacks of the main phase. -/
def sdv_st (R Q : Str) (m : ℕ) (Y : Str) (n s : ℕ) (P W : Str) (k t c : ℕ) : ℕ → Str :=
  fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 4 then List.replicate m true else
  if j = 5 then Y else if j = 6 then List.replicate n true else
  if j = 7 then List.replicate s true else if j = 8 then P else if j = 9 then W else
  if j = 10 then List.replicate k true else if j = 11 then List.replicate t true else
  if j = 12 then List.replicate c true else []

macro "sdx" : tactic =>
  `(tactic| (funext j; rw [update_apply]; split_ifs with h
             · subst h; rfl
             · simp only [sdv_st, h, if_false]))

section Lay
variable {R Q : Str} {m : ℕ} {Y : Str} {n s : ℕ} {P W : Str} {k t c : ℕ}

@[simp] theorem sdv_s0 : sdv_st R Q m Y n s P W k t c 0 = R := rfl
@[simp] theorem sdv_s3 : sdv_st R Q m Y n s P W k t c 3 = Q := rfl
@[simp] theorem sdv_s4 : sdv_st R Q m Y n s P W k t c 4 = List.replicate m true := rfl
@[simp] theorem sdv_s5 : sdv_st R Q m Y n s P W k t c 5 = Y := rfl
@[simp] theorem sdv_s6 : sdv_st R Q m Y n s P W k t c 6 = List.replicate n true := rfl
@[simp] theorem sdv_s7 : sdv_st R Q m Y n s P W k t c 7 = List.replicate s true := rfl
@[simp] theorem sdv_s8 : sdv_st R Q m Y n s P W k t c 8 = P := rfl
@[simp] theorem sdv_s9 : sdv_st R Q m Y n s P W k t c 9 = W := rfl
@[simp] theorem sdv_s10 : sdv_st R Q m Y n s P W k t c 10 = List.replicate k true := rfl
@[simp] theorem sdv_s11 : sdv_st R Q m Y n s P W k t c 11 = List.replicate t true := rfl
@[simp] theorem sdv_s12 : sdv_st R Q m Y n s P W k t c 12 = List.replicate c true := rfl
@[simp] theorem sdv_s13 : sdv_st R Q m Y n s P W k t c 13 = [] := rfl
@[simp] theorem sdv_s14 : sdv_st R Q m Y n s P W k t c 14 = [] := rfl
@[simp] theorem sdv_s15 : sdv_st R Q m Y n s P W k t c 15 = [] := rfl

theorem sdv_u0 (R' : Str) : update (sdv_st R Q m Y n s P W k t c) 0 R' =
    sdv_st R' Q m Y n s P W k t c := by sdx
theorem sdv_u3 (Q' : Str) : update (sdv_st R Q m Y n s P W k t c) 3 Q' =
    sdv_st R Q' m Y n s P W k t c := by sdx
theorem sdv_u7 (s' : ℕ) : update (sdv_st R Q m Y n s P W k t c) 7 (List.replicate s' true) =
    sdv_st R Q m Y n s' P W k t c := by sdx
theorem sdv_u8 (P' : Str) : update (sdv_st R Q m Y n s P W k t c) 8 P' =
    sdv_st R Q m Y n s P' W k t c := by sdx
theorem sdv_u9 (W' : Str) : update (sdv_st R Q m Y n s P W k t c) 9 W' =
    sdv_st R Q m Y n s P W' k t c := by sdx
theorem sdv_u10 (k' : ℕ) : update (sdv_st R Q m Y n s P W k t c) 10 (List.replicate k' true) =
    sdv_st R Q m Y n s P W k' t c := by sdx
theorem sdv_u11 (t' : ℕ) : update (sdv_st R Q m Y n s P W k t c) 11 (List.replicate t' true) =
    sdv_st R Q m Y n s P W k t' c := by sdx
theorem sdv_u12 (c' : ℕ) : update (sdv_st R Q m Y n s P W k t c) 12 (List.replicate c' true) =
    sdv_st R Q m Y n s P W k t c' := by sdx
theorem sdv_u4 (m' : ℕ) : update (sdv_st R Q m Y n s P W k t c) 4 (List.replicate m' true) =
    sdv_st R Q m' Y n s P W k t c := by sdx
theorem sdv_u5 (Y' : Str) : update (sdv_st R Q m Y n s P W k t c) 5 Y' =
    sdv_st R Q m Y' n s P W k t c := by sdx
theorem sdv_u6 (n' : ℕ) : update (sdv_st R Q m Y n s P W k t c) 6 (List.replicate n' true) =
    sdv_st R Q m Y n' s P W k t c := by sdx
theorem sdv_u7z : update (sdv_st R Q m Y n s P W k t c) 7 [] = sdv_st R Q m Y n 0 P W k t c :=
  sdv_u7 0
theorem sdv_u11z : update (sdv_st R Q m Y n s P W k t c) 11 [] = sdv_st R Q m Y n s P W k 0 c :=
  sdv_u11 0
theorem sdv_u12z : update (sdv_st R Q m Y n s P W k t c) 12 [] = sdv_st R Q m Y n s P W k t 0 :=
  sdv_u12 0
theorem sdv_u14z : update (sdv_st R Q m Y n s P W k t c) 14 [] = sdv_st R Q m Y n s P W k t c :=
  update_eq_self 14 _
theorem sdv_u15 : update (sdv_st R Q m Y n s P W k t c) 15 [] = sdv_st R Q m Y n s P W k t c := by
  sdx

end Lay

/-! ## Reading `σ j`, skipping a segment -/

/-- Read a unary segment of the certificate `R` into stack `7`. -/
def sdv_rdS : Cmd := .loop (.pop 0 .brk .brk (.push 7 true))

theorem sdv_ex_rdS {Q : Str} {m : ℕ} {Y : Str} {n : ℕ} {P W : Str} {k t c : ℕ} :
    ∀ (R : Str) (s : ℕ), ExecLe sdv_rdS (sdv_st R Q m Y n s P W k t c)
      (.norm (sdv_st (sdv_uv R).2 Q m Y n ((sdv_uv R).1 + s) P W k t c)) (2 * R.length + 2)
  | [], s => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [sdv_uv]) (by simp)
  | false :: R, s => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := R) rfl
      (ExecLe.brk _))).cast (by rw [sdv_u0]; simp [sdv_uv]) (by simp)
  | true :: R, s => by
    have h1 : ExecLe (.pop 0 .brk .brk (.push 7 true)) (sdv_st (true :: R) Q m Y n s P W k t c)
        (.norm (sdv_st R Q m Y n (s + 1) P W k t c)) 2 :=
      ExecLe.pop_cons (b := true) (s := R) rfl
        ((ExecLe.push 7 true _).cast (by
          rw [sdv_u0, sdv_s7, ← List.replicate_succ, sdv_u7]) le_rfl)
    have ih := sdv_ex_rdS (Q := Q) (m := m) (Y := Y) (n := n) (P := P) (W := W) (k := k) (t := t)
      (c := c) R (s + 1)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    simp only [sdv_uv]; congr 2; omega

/-- Skip the rest of a segment of `W`. -/
def sdv_skW : Cmd := .loop (.pop 9 .brk .brk .skip)

theorem sdv_ex_skW {R Q : Str} {m : ℕ} {Y : Str} {n s : ℕ} {P : Str} {k t c : ℕ} :
    ∀ (W : Str), ExecLe sdv_skW (sdv_st R Q m Y n s P W k t c)
      (.norm (sdv_st R Q m Y n s P (sdv_uv W).2 k t c)) (2 * W.length + 2)
  | [] => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [sdv_uv]) (by simp)
  | false :: W => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := W) rfl
      (ExecLe.brk _))).cast (by rw [sdv_u9]; simp [sdv_uv]) (by simp)
  | true :: W => by
    have h1 : ExecLe (.pop 9 .brk .brk .skip) (sdv_st R Q m Y n s P (true :: W) k t c)
        (.norm (sdv_st R Q m Y n s P W k t c)) 2 :=
      ExecLe.pop_cons (b := true) (s := W) rfl ((ExecLe.skip _).cast (by rw [sdv_u9]) le_rfl)
    exact (ExecLe.loop_norm h1 (sdv_ex_skW W)).cast (by simp [sdv_uv]) (by simp; omega)

/-! ## Comparing a segment of `W` with the unary stack `11` -/

/-- The action at equality (`e`: a `pos` entry). -/
def sdv_aE (e : Bool) : Cmd := if e then .halt false else .push 12 true

/-- The action at `σ i > σ j`. -/
def sdv_aG (e : Bool) : Cmd := if e then .halt false else .skip

/-- End of the segment. -/
def sdv_fin (e : Bool) : Cmd := .seq (.pop 11 (sdv_aE e) .skip (drain 11)) .brk

def sdv_cB (e : Bool) : Cmd :=
  .pop 9 (sdv_fin e) (sdv_fin e) (.pop 11 (.seq sdv_skW (.seq (sdv_aG e) .brk)) .skip .skip)

def sdv_cL (e : Bool) : Cmd := .loop (sdv_cB e)

/-- The result of a comparison of `v = σ i` with `t`. -/
def sdv_cres (e : Bool) (v t : ℕ) (R Q : Str) (m : ℕ) (Y : Str) (n s : ℕ) (P W : Str)
    (k c : ℕ) : Res :=
  if e && !decide (v < t) then .halt false
  else .norm (sdv_st R Q m Y n s P W k 0 (c + if v = t then 1 else 0))

section Cmp
variable {R Q : Str} {m : ℕ} {Y : Str} {n s : ℕ} {P : Str} {k c : ℕ}

/-- A normal end turned into a `brk`. -/
def sdv_toBrk : Res → Res
  | .norm σ => .brk σ
  | r => r

theorem sdv_loop_fin {c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ} (hr : ∀ σ', r ≠ .brk σ')
    (h : ExecLe c σ (sdv_toBrk r) T) : ExecLe (.loop c) σ r T := by
  rcases r with σ' | σ' | b
  · exact ExecLe.loop_brk h
  · exact absurd rfl (hr σ')
  · exact ExecLe.loop_halt h

theorem sdv_ex_fin (e : Bool) (W : Str) (t : ℕ) :
    ExecLe (sdv_fin e) (sdv_st R Q m Y n s P W k t c)
      (sdv_toBrk (sdv_cres e 0 t R Q m Y n s P W k c)) (2 * t + 5) := by
  rcases t with _ | t
  · cases e
    · have hp : ExecLe (.push 12 true) (sdv_st R Q m Y n s P W k 0 c)
          (.norm (sdv_st R Q m Y n s P W k 0 (c + 1))) 1 :=
        (ExecLe.push 12 true _).cast (by rw [sdv_s12, ← List.replicate_succ, sdv_u12]) le_rfl
      exact (ExecLe.seq_norm (ExecLe.pop_nil rfl hp) (ExecLe.brk _)).cast
        (by simp [sdv_cres, sdv_toBrk]) (by omega)
    · exact (ExecLe.seq_halt (ExecLe.pop_nil rfl (ExecLe.halt false _))).cast
        (by simp [sdv_cres, sdv_toBrk]) (by omega)
  · have hd := exec_drain 11 (List.replicate t true) (sdv_st R Q m Y n s P W k t c) rfl
    rw [← List.replicate_zero, sdv_u11] at hd
    have hd' : ExecLe (drain 11) (update (sdv_st R Q m Y n s P W k (t + 1) c) 11
        (List.replicate t true)) (.norm (sdv_st R Q m Y n s P W k 0 c)) (2 * t + 2) := by
      rw [sdv_u11]; exact (ExecLe.of hd).cast rfl (by simp)
    have h1 : ExecLe (.pop 11 (sdv_aE e) .skip (drain 11)) (sdv_st R Q m Y n s P W k (t + 1) c)
        (.norm (sdv_st R Q m Y n s P W k 0 c)) (2 * t + 3) :=
      ExecLe.pop_cons (b := true) (s := List.replicate t true) (by simp [List.replicate_succ]) hd'
    refine (ExecLe.seq_norm h1 (ExecLe.brk _)).cast ?_ (by omega)
    cases e <;> simp [sdv_cres, sdv_toBrk]

theorem sdv_cres_nb (e : Bool) (v t : ℕ) (R Q : Str) (m : ℕ) (Y : Str) (n s : ℕ) (P W : Str)
    (k c : ℕ) (σ : ℕ → Str) : sdv_cres e v t R Q m Y n s P W k c ≠ .brk σ := by
  unfold sdv_cres; split_ifs <;> simp

theorem sdv_cres_succ (e : Bool) (v t : ℕ) (R Q : Str) (m : ℕ) (Y : Str) (n s : ℕ) (P W : Str)
    (k c : ℕ) : sdv_cres e (v + 1) (t + 1) R Q m Y n s P W k c = sdv_cres e v t R Q m Y n s P W k c := by
  simp [sdv_cres]

theorem sdv_ex_cL (e : Bool) : ∀ (W : Str) (t : ℕ),
    ExecLe (sdv_cL e) (sdv_st R Q m Y n s P W k t c)
      (sdv_cres e (sdv_uv W).1 t R Q m Y n s P (sdv_uv W).2 k c)
      (3 * W.length + 2 * t + 8)
  | [], t => by
    simp only [sdv_uv]
    refine ExecLe.mono (T := 2 * t + 6) (sdv_loop_fin (fun σ' => sdv_cres_nb _ _ _ _ _ _ _ _ _ _ _ _ _ σ') ?_) (by simp)
    exact ExecLe.pop_nil rfl (sdv_ex_fin e [] t)
  | false :: W, t => by
    simp only [sdv_uv]
    refine ExecLe.mono (T := 2 * t + 6) (sdv_loop_fin (fun σ' => sdv_cres_nb _ _ _ _ _ _ _ _ _ _ _ _ _ σ') ?_)
      (by simp; omega)
    refine ExecLe.pop_cons (b := false) (s := W) rfl ?_
    rw [sdv_u9]; exact sdv_ex_fin e W t
  | true :: W, 0 => by
    refine ExecLe.mono (T := 2 * W.length + 6) (sdv_loop_fin (fun σ' => sdv_cres_nb _ _ _ _ _ _ _ _ _ _ _ _ _ σ') ?_)
      (by simp; omega)
    refine ExecLe.pop_cons (b := true) (s := W) rfl ?_
    rw [sdv_u9]
    refine ExecLe.pop_nil rfl ?_
    have hs := sdv_ex_skW (R := R) (Q := Q) (m := m) (Y := Y) (n := n) (s := s) (P := P) (k := k)
      (t := 0) (c := c) W
    cases e
    · exact (hs.seq_norm ((ExecLe.skip _).seq_norm (ExecLe.brk _))).cast
        (by simp [sdv_cres, sdv_uv, sdv_toBrk]) (by omega)
    · exact (hs.seq_norm (ExecLe.seq_halt (ExecLe.halt false _))).cast
        (by simp [sdv_cres, sdv_uv, sdv_toBrk]) (by omega)
  | true :: W, t + 1 => by
    have h1 : ExecLe (sdv_cB e) (sdv_st R Q m Y n s P (true :: W) k (t + 1) c)
        (.norm (sdv_st R Q m Y n s P W k t c)) 3 := by
      refine ExecLe.pop_cons (b := true) (s := W) rfl ?_
      rw [sdv_u9]
      refine ExecLe.pop_cons (b := true) (s := List.replicate t true)
        (by simp [List.replicate_succ]) ?_
      rw [sdv_u11]; exact ExecLe.skip _
    have ih := sdv_ex_cL e W t
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    simp only [sdv_uv, sdv_cres_succ]

/-- Compare the next segment of `W` with `σ j` (stack `7`). -/
def sdv_cmp (e : Bool) : Cmd := .seq (copyVia 7 11 15) (sdv_cL e)

theorem sdv_ex_cmp (e : Bool) (W : Str) :
    ExecLe (sdv_cmp e) (sdv_st R Q m Y n s P W k 0 c)
      (sdv_cres e (sdv_uv W).1 s R Q m Y n s P (sdv_uv W).2 k c) (3 * W.length + 7 * s + 12) := by
  have h1 := exec_copyVia (a := 7) (b := 11) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st R Q m Y n s P W k 0 c) rfl
  rw [sdv_s7, sdv_s11, List.replicate_zero, List.append_nil, sdv_u11, List.length_replicate] at h1
  exact ((ExecLe.of h1).seq_norm (sdv_ex_cL e W s)).cast rfl (by omega)

/-- One step of the inner loop: dispatch on the `pos` bit. -/
def sdv_iX : Cmd := .pop 8 (sdv_cmp false) (sdv_cmp false) (sdv_cmp true)

def sdv_iB : Cmd := .pop 10 .brk sdv_iX sdv_iX

def sdv_iL : Cmd := .loop sdv_iB

theorem sdv_ex_iX (W : Str) :
    ExecLe sdv_iX (sdv_st R Q m Y n s P W k 0 c)
      (sdv_cres (P.headD false) (sdv_uv W).1 s R Q m Y n s P.tail (sdv_uv W).2 k c)
      (3 * W.length + 7 * s + 13) := by
  rcases P with _ | ⟨b, P⟩
  · exact ExecLe.pop_nil rfl (sdv_ex_cmp false W)
  · refine ExecLe.pop_cons (b := b) (s := P) rfl ?_
    rw [sdv_u8]
    cases b <;> exact sdv_ex_cmp _ W

theorem sdv_ex_iL (Z : ℕ) (hs : s ≤ Z) : ∀ (k : ℕ) (P W : Str) (c : ℕ), W.length ≤ Z →
    ExecLe sdv_iL (sdv_st R Q m Y n s P W k 0 c)
      (if sdv_ok s k P W then
        .norm (sdv_st R Q m Y n s (P.drop k) (sdv_wd k W) 0 0 (c + sdv_cnt s k P W))
      else .halt false) (k * (10 * Z + 20) + 2)
  | 0, P, W, c, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [sdv_ok, sdv_cnt, sdv_wd]) (by simp)
  | k + 1, P, W, c, hW => by
    have hx := sdv_ex_iX (R := R) (Q := Q) (m := m) (Y := Y) (n := n) (s := s) (P := P) (k := k)
      (c := c) W
    have h1 : ExecLe sdv_iB (sdv_st R Q m Y n s P W (k + 1) 0 c)
        (sdv_cres (P.headD false) (sdv_uv W).1 s R Q m Y n s P.tail (sdv_uv W).2 k c)
        (3 * W.length + 7 * s + 14) :=
      ExecLe.pop_cons (b := true) (s := List.replicate k true) (by simp [List.replicate_succ])
        (by rw [sdv_u10]; exact hx)
    have hW' : (sdv_uv W).2.length ≤ Z := (sdv_uv_len2 W).trans hW
    unfold sdv_cres at h1
    cases hc : (P.headD false && !decide ((sdv_uv W).1 < s))
    · rw [hc] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      have ih := sdv_ex_iL Z hs k P.tail (sdv_uv W).2 (c + if (sdv_uv W).1 = s then 1 else 0) hW'
      have hok : sdv_ok s (k + 1) P W = sdv_ok s k P.tail (sdv_uv W).2 := by
        simp only [sdv_ok]
        cases hP : P.headD false <;> rw [hP] at hc <;> simp_all
      refine (ExecLe.loop_norm h1 ih).cast ?_ ?_
      · rw [hok]
        simp only [sdv_cnt, sdv_wd]
        rw [pkv_drop_tail]
        split_ifs <;> (try rfl) <;> (congr 2; omega)
      · have : k * (10 * Z + 20) + 2 + (3 * W.length + 7 * s + 14) ≤ (k + 1) * (10 * Z + 20) + 2 := by
          nlinarith
        omega
    · rw [hc] at h1
      simp only [if_true] at h1
      have hok : sdv_ok s (k + 1) P W = false := by
        simp only [sdv_ok, Bool.and_eq_false_iff]
        left
        cases hP : P.headD false <;> rw [hP] at hc <;> simp_all
      rw [hok]
      exact (ExecLe.loop_halt h1).cast (by simp) (by nlinarith)

end Cmp

/-! ## Rows -/

/-- Peek at the rows: run `e` at the end of the input. -/
def sdv_pk (e : Cmd) : Cmd := .pop 3 e (.push 3 false) (.push 3 true)

theorem sdv_ex_pkC (e : Cmd) (σ : ℕ → Str) (h3 : σ 3 ≠ []) : ExecLe (sdv_pk e) σ (.norm σ) 2 := by
  obtain ⟨x, s, hx⟩ := List.exists_cons_of_ne_nil h3
  refine ExecLe.pop_cons hx ?_
  have e : update (update σ 3 s) 3 (x :: update σ 3 s 3) = σ := by
    rw [update_idem, update_self, ← hx, update_eq_self]
  cases x
  · exact (ExecLe.push 3 false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push 3 true _).cast (by rw [e]) le_rfl

theorem sdv_enc_ne (r : List SatSym) (L : List (List SatSym)) : enc (r :: L) ≠ [] := by
  rw [enc_cons]; simp

/-- Read a row into its `pos` bits (reversed) on stack `13`. -/
def sdv_bR : Cmd := pkv_rowL (.push 13 false) (.push 13 true) (.push 13 false)

theorem sdv_ex_bR : ∀ (r : List SatSym) (σ : ℕ → Str) (Q : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q →
    ExecLe sdv_bR σ (.norm (update (update σ 3 Q) 13 ((r.map isPos).reverse ++ σ 13)))
      (3 * r.length + 3)
  | [], σ, Q, _, h => (pkv_ex_end (by simpa using h)).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: r, σ, Q, hr, h => by
    have hs : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    set rest := r.flatMap ic ++ false :: false :: Q with hrest
    have ih := sdv_ex_bR r (update (update σ 3 rest) 13 (isPos x :: (update σ 3 rest) 13)) Q
      (fun e => hr (List.mem_cons_of_mem _ e)) (by simp [hrest])
    have hp : ExecLe (pkv_act (.push 13 false) (.push 13 true) (.push 13 false) x)
        (update σ 3 rest)
        (.norm (update (update σ 3 rest) 13 (isPos x :: (update σ 3 rest) 13))) 1 := by
      cases x <;> first | exact absurd rfl hs | exact ExecLe.push 13 _ _
    have hb := pkv_ex_sym hs (by simp [h]; exact hrest) hp
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all

/-- Read the predecessor row `p` into stack `8`. -/
def sdv_rdP : Cmd := .seq sdv_bR (move 13 8)

theorem sdv_ex_rdP {R : Str} {m : ℕ} {Y : Str} {n s : ℕ} {W : Str} {k t c : ℕ}
    {p : List SatSym} {L : List (List SatSym)} (hp : sep ∉ p) :
    ExecLe sdv_rdP (sdv_st R (enc (p :: L)) m Y n s [] W k t c)
      (.norm (sdv_st R (enc L) m Y n s (p.map isPos) W k t c)) (5 * p.length + 5) := by
  have h1 := sdv_ex_bR p (sdv_st R (enc (p :: L)) m Y n s [] W k t c) (enc L) hp
    (by rw [sdv_s3, enc_cons])
  rw [sdv_u3, sdv_s13, List.append_nil] at h1
  have h2 := exec_move (a := 13) (b := 8) (by decide) _
    (update (sdv_st R (enc L) m Y n s [] W k t c) 13 (p.map isPos).reverse) (by rw [update_self])
  rw [update_idem, update_of_ne (by decide), sdv_s8, List.reverse_reverse, List.append_nil] at h2
  have e : update (update (sdv_st R (enc L) m Y n s [] W k t c) 13 []) 8 (p.map isPos) =
      sdv_st R (enc L) m Y n s (p.map isPos) W k t c := by
    have e0 : update (sdv_st R (enc L) m Y n s [] W k t c) 13 [] =
        sdv_st R (enc L) m Y n s [] W k t c := update_eq_self 13 _
    rw [e0, sdv_u8]
  rw [e] at h2
  exact (h1.seq_norm (ExecLe.of h2)).cast rfl (by simp; omega)

/-- The deadline row: one pop of stack `11` per symbol. -/
def sdv_dA : Cmd := .pop 11 .skip .skip .skip

def sdv_dR : Cmd := pkv_rowL sdv_dA sdv_dA sdv_dA

theorem sdv_ex_dR {R : Str} {m : ℕ} {Y : Str} {n s : ℕ} {P W : Str} {k c : ℕ} {Q : Str} :
    ∀ (r : List SatSym) (t : ℕ), sep ∉ r →
    ExecLe sdv_dR (sdv_st R (r.flatMap ic ++ false :: false :: Q) m Y n s P W k t c)
      (.norm (sdv_st R Q m Y n s P W k (t - r.length) c)) (4 * r.length + 3)
  | [], t, _ => (pkv_ex_end rfl).cast (by rw [sdv_u3]; simp) le_rfl
  | x :: r, t, hr => by
    have hs : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    set rest := r.flatMap ic ++ false :: false :: Q with hrest
    have ih := sdv_ex_dR (R := R) (m := m) (Y := Y) (n := n) (s := s) (P := P) (W := W) (k := k)
      (c := c) (Q := Q) r (t - 1) (fun e => hr (List.mem_cons_of_mem _ e))
    have hp : ExecLe (pkv_act sdv_dA sdv_dA sdv_dA x)
        (update (sdv_st R ((x :: r).flatMap ic ++ false :: false :: Q) m Y n s P W k t c) 3 rest)
        (.norm (sdv_st R rest m Y n s P W k (t - 1) c)) 2 := by
      have ha : pkv_act sdv_dA sdv_dA sdv_dA x = sdv_dA := by cases x <;> rfl
      rw [ha, sdv_u3]
      rcases t with _ | t
      · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast rfl (by omega)
      · exact ExecLe.pop_cons (b := true) (s := List.replicate t true)
          (by simp [List.replicate_succ]) ((ExecLe.skip _).cast (by rw [sdv_u11]; rfl) (by omega))
    have hb := pkv_ex_sym hs (by simp [hrest]) hp
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 2; simp; omega

/-- Count the pairs of rows: one mark on stack `6` per complete pair. -/
def sdv_nB : Cmd := .seq (sdv_pk .brk) (.seq pkv_skR (.seq (sdv_pk .brk) (.seq pkv_skR
  (.push 6 true))))

def sdv_nL : Cmd := .loop sdv_nB

theorem sdv_ex_nL : ∀ (rows : List (List SatSym)) (σ : ℕ → Str), (∀ r ∈ rows, sep ∉ r) →
    σ 3 = enc rows →
    ExecLe sdv_nL σ (.norm (update (update σ 3 []) 6
      (List.replicate (rows.length / 2) true ++ σ 6)))
      (3 * (rows.map List.length).sum + 8 * rows.length + 3)
  | [], σ, _, h => (ExecLe.loop_brk (ExecLe.seq_brk (ExecLe.pop_nil h (ExecLe.brk _)))).cast
      (by
        congr 1; simp only [List.length_nil, Nat.zero_div, List.replicate_zero, List.nil_append]
        funext j; simp only [update_apply]; split_ifs <;> simp_all [enc]) (by simp)
  | [r], σ, hs, h => by
    have h0 := hs r (by simp)
    have h1 := pkv_ex_skR r σ (enc []) h0 (by rw [h, enc_cons])
    refine (ExecLe.loop_brk ((sdv_ex_pkC .brk σ (by rw [h]; exact sdv_enc_ne _ _)).seq_norm
      (h1.seq_norm (ExecLe.seq_brk (ExecLe.pop_nil (by simp [enc]) (ExecLe.brk _)))))).cast ?_
      (by simp; omega)
    congr 1; simp only [List.length_singleton, Nat.reduceDiv, List.replicate_zero,
      List.nil_append]
    funext j; simp only [update_apply, enc]; split_ifs <;> simp_all
  | r0 :: r1 :: rows, σ, hs, h => by
    have h0 := hs r0 (by simp)
    have h1 := hs r1 (by simp)
    have hs' : ∀ r ∈ rows, sep ∉ r := fun r hr => hs r (by simp [hr])
    have e1 := pkv_ex_skR r0 σ (enc (r1 :: rows)) h0 (by rw [h, enc_cons])
    have e2 := pkv_ex_skR r1 (update σ 3 (enc (r1 :: rows))) (enc rows) h1 (by simp [enc_cons])
    rw [update_idem] at e2
    have hb : ExecLe sdv_nB σ (.norm (update (update σ 3 (enc rows)) 6 (true :: σ 6)))
        (3 * r0.length + 3 * r1.length + 11) := by
      refine ((sdv_ex_pkC .brk σ (by rw [h]; exact sdv_enc_ne _ _)).seq_norm (e1.seq_norm
        ((sdv_ex_pkC .brk _ (by simp; exact sdv_enc_ne _ _)).seq_norm
        (e2.seq_norm (ExecLe.push 6 true _))))).cast ?_ (by omega)
      simp
    have ih := sdv_ex_nL rows (update (update σ 3 (enc rows)) 6 (true :: σ 6)) hs'
      (by rw [update_of_ne (by decide), update_self])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1
    have : (rows.length + 2) / 2 = rows.length / 2 + 1 := by omega
    simp only [List.length_cons, this, List.replicate_succ', List.append_assoc]
    funext j; simp only [update_apply]; split_ifs <;> simp_all

end Pnp.Karp.SchedID
