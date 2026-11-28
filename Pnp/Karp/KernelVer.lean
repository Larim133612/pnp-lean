import Pnp.Karp.Kernel
import Pnp.Karp.IndSetNP

/-!
# KERNEL ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(`Pnp/Karp/Kernel.lean`, adjacency rows `clauses w`) and a certificate `y : List Bool` (bit `v`
says whether the vertex `v` is in the kernel; missing bits are `false`).  A row `v` with bit `b`
is scanned against the column bits `Y = y` with bit `v` cleared, counting the hits (`pos` entries
at set column bits); the row is fine iff (no hit) `= b`.  At the end all unread certificate bits
(including the one popped for the non-existent row `n`) must be clear.  Stack layout (`kst`):

* `0`: the unread certificate bits `R`;  `3`: the internal code of the remaining rows `Q`;
* `5`: the hit counter (unary);  `6`: the certificate bits read so far `Dn` (reversed);
* `7`: the column bits `Y` of the current row;  `8`: a temporary;  `9`: the bit of the current
  row (`[b]` inside a row).

`exec_verK`: the program halts with `vresK (dec z).1 (dec z).2` on every input `z`, within
`TverK |z|` steps.
-/

namespace Pnp.Karp.Kernel

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.IndSet (checkRowI)

/-! ## Semantics -/

/-- Number of hits of a row against its column bits. -/
def cnt : List SatSym → Str → ℕ
  | [], _ => 0
  | _ :: r, [] => cnt r []
  | s :: r, c :: Y => (if (c && isPos s) = true then 1 else 0) + cnt r Y

/-- What the main loop computes. -/
def goK : List (List SatSym) → Str → Str → Bool
  | [], R, _ => allF R
  | r :: rows, R, Dn =>
      (decide (cnt r (Dn.reverse ++ false :: R.tail) = 0) == R.headD false) &&
        goK rows R.tail (R.headD false :: Dn)

/-- The answer of the verifier on `(w, y)`. -/
def vresK (w : List SatSym) (y : Str) : Bool := goK (clauses w) y []

/-! ## Stack layout -/

def kst (R Q Dn Y : Str) (c : ℕ) (S : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 5 then List.replicate c true else
  if j = 6 then Dn else if j = 7 then Y else if j = 9 then S else []

macro "kstx" : tactic =>
  `(tactic| (funext j; simp only [kst, update_apply]; split_ifs <;> simp_all))

section St
variable {R Q Dn Y S : Str} {c : ℕ}
@[simp] theorem kst_0 : kst R Q Dn Y c S 0 = R := rfl
@[simp] theorem kst_3 : kst R Q Dn Y c S 3 = Q := rfl
@[simp] theorem kst_5 : kst R Q Dn Y c S 5 = List.replicate c true := rfl
@[simp] theorem kst_6 : kst R Q Dn Y c S 6 = Dn := rfl
@[simp] theorem kst_7 : kst R Q Dn Y c S 7 = Y := rfl
@[simp] theorem kst_8 : kst R Q Dn Y c S 8 = [] := rfl
@[simp] theorem kst_9 : kst R Q Dn Y c S 9 = S := rfl
theorem k0 (R' : Str) : update (kst R Q Dn Y c S) 0 R' = kst R' Q Dn Y c S := by kstx
theorem k3 (Q' : Str) : update (kst R Q Dn Y c S) 3 Q' = kst R Q' Dn Y c S := by kstx
theorem k5 (c' : ℕ) : update (kst R Q Dn Y c S) 5 (List.replicate c' true) =
    kst R Q Dn Y c' S := by kstx
theorem k6 (D' : Str) : update (kst R Q Dn Y c S) 6 D' = kst R Q D' Y c S := by kstx
theorem k7 (Y' : Str) : update (kst R Q Dn Y c S) 7 Y' = kst R Q Dn Y' c S := by kstx
theorem k9 (S' : Str) : update (kst R Q Dn Y c S) 9 S' = kst R Q Dn Y c S' := by kstx
end St

/-! ## Start of a row -/

def selK (b : Bool) : Cmd :=
  .seq (copyVia 0 7 8) (.seq (.push 7 false) (.seq (moveTwo 6 7 8) (.seq (move 8 6)
    (.seq (.push 6 b) (.push 9 b)))))

def srK : Cmd := .pop 0 (selK false) (selK false) (selK true)

/-- The state after `srK`. -/
def postK (R Dn Q : Str) : ℕ → Str :=
  kst R.tail Q (R.headD false :: Dn) (Dn.reverse ++ false :: R.tail) 0 [R.headD false]

theorem ex_selK (b : Bool) (R' Q Dn : Str) :
    ExecLe (selK b) (kst R' Q Dn [] 0 [])
      (.norm (kst R' Q (b :: Dn) (Dn.reverse ++ false :: R') 0 [b]))
      (5 * R'.length + 5 * Dn.length + 13) := by
  have h1 := exec_copyVia (a := 0) (b := 7) (t := 8) (by decide) (by decide) (by decide)
    (kst R' Q Dn [] 0 []) rfl
  have e1 : update (kst R' Q Dn [] 0 []) 7 (kst R' Q Dn [] 0 [] 0 ++
      kst R' Q Dn [] 0 [] 7) = kst R' Q Dn R' 0 [] := by
    rw [kst_0, kst_7, List.append_nil, k7]
  rw [e1] at h1
  have h2 : ExecLe (.push 7 false) (kst R' Q Dn R' 0 [])
      (.norm (kst R' Q Dn (false :: R') 0 [])) 1 :=
    (ExecLe.push 7 false _).cast (by rw [kst_7, k7]) le_rfl
  have h3 := exec_moveTwo (s := 6) (a := 7) (b := 8) (by decide) (by decide) (by decide) Dn
    (kst R' Q Dn (false :: R') 0 []) rfl
  have e3 : update (update (update (kst R' Q Dn (false :: R') 0 []) 6 []) 7
      (Dn.reverse ++ (kst R' Q Dn (false :: R') 0 []) 7)) 8
      (Dn.reverse ++ (kst R' Q Dn (false :: R') 0 []) 8) =
      update (kst R' Q [] (Dn.reverse ++ false :: R') 0 []) 8 Dn.reverse := by
    rw [kst_7, kst_8, List.append_nil, k6, k7]
  rw [e3] at h3
  have h4 := exec_move (a := 8) (b := 6) (by decide) Dn.reverse
    (update (kst R' Q [] (Dn.reverse ++ false :: R') 0 []) 8 Dn.reverse) (by simp)
  have e4 : update (update (update (kst R' Q [] (Dn.reverse ++ false :: R') 0 []) 8
      Dn.reverse) 8 []) 6 (Dn.reverse.reverse ++ (update (kst R' Q [] (Dn.reverse ++ false :: R')
      0 []) 8 Dn.reverse) 6) = kst R' Q Dn (Dn.reverse ++ false :: R') 0 [] := by
    kstx
  rw [e4] at h4
  have h5 : ExecLe (.seq (.push 6 b) (.push 9 b))
      (kst R' Q Dn (Dn.reverse ++ false :: R') 0 [])
      (.norm (kst R' Q (b :: Dn) (Dn.reverse ++ false :: R') 0 [b])) 2 :=
    ((ExecLe.push 6 b _).seq_norm (ExecLe.push 9 b _)).cast
      (by rw [kst_6, k6, kst_9, k9]) le_rfl
  refine ((ExecLe.of h1).seq_norm (h2.seq_norm
    ((ExecLe.of h3).seq_norm ((ExecLe.of h4).seq_norm h5)))).cast rfl ?_
  simp only [kst_0, List.length_reverse]; omega

theorem ex_srK (R Dn Q : Str) :
    ExecLe srK (kst R Q Dn [] 0 []) (.norm (postK R Dn Q))
      (5 * R.length + 5 * Dn.length + 15) := by
  rcases R with _ | ⟨b, R'⟩
  · exact (ExecLe.pop_nil rfl (ex_selK false [] Q Dn)).cast rfl (by simp)
  · have h : ExecLe (if b then selK true else selK false) (update (kst (b :: R') Q Dn [] 0 []) 0 R')
        (.norm (postK (b :: R') Dn Q)) (5 * R'.length + 5 * Dn.length + 13) := by
      rw [k0]; cases b
      · exact ex_selK false R' Q Dn
      · exact ex_selK true R' Q Dn
    exact (ExecLe.pop_cons (b := b) (s := R') rfl h).cast rfl (by simp; omega)

/-! ## One column, end of a row, final check -/

def colK (p : Bool) : Cmd := .pop 7 .skip .skip (if p then .push 5 true else .skip)

/-- The increment of the hit counter in one column. -/
def hitB (p : Bool) : Str → ℕ
  | [] => 0
  | b :: _ => if (b && p) = true then 1 else 0

theorem ex_colK (p : Bool) (R Q Dn S : Str) (c : ℕ) : ∀ Y : Str,
    ExecLe (colK p) (kst R Q Dn Y c S)
      (.norm (kst R Q Dn Y.tail (c + hitB p Y) S)) 2
  | [] => (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [hitB]) le_rfl
  | false :: Y => (ExecLe.pop_cons (b := false) rfl (ExecLe.skip _)).cast (by simp [k7, hitB])
      le_rfl
  | true :: Y => by
    refine ExecLe.pop_cons (b := true) (s := Y) rfl ?_
    rw [k7]
    cases p
    · exact (ExecLe.skip _).cast (by simp [hitB]) (by omega)
    · exact (ExecLe.push 5 true _).cast (by simp [hitB, ← List.replicate_succ, k5]) le_rfl

def endK : Cmd :=
  .seq (.pop 9 .skip (.pop 5 (.halt false) .skip .skip) (.pop 5 .skip (.halt false) (.halt false)))
    (.seq (drain 5) (drain 7))

theorem ex_endK (R Q Dn Y : Str) (c : ℕ) (b : Bool) :
    ExecLe endK (kst R Q Dn Y c [b])
      (if decide (c = 0) == b then .norm (kst R Q Dn [] 0 []) else .halt false)
      (2 * c + 2 * Y.length + 10) := by
  have hd : ∀ c' : ℕ, ExecLe (.seq (drain 5) (drain 7)) (kst R Q Dn Y c' [])
      (.norm (kst R Q Dn [] 0 [])) (2 * c' + 2 * Y.length + 4) := by
    intro c'
    have h5 := exec_drain 5 _ (kst R Q Dn Y c' []) rfl
    have e5 : update (kst R Q Dn Y c' []) 5 [] = kst R Q Dn Y 0 [] := k5 (c' := 0)
    rw [e5] at h5
    have h7 := exec_drain 7 _ (kst R Q Dn Y 0 []) rfl
    rw [k7] at h7
    exact ((ExecLe.of h5).seq_norm (ExecLe.of h7)).cast rfl (by simp; omega)
  have e9 : kst R Q Dn Y c [b] 9 = b :: [] := rfl
  rcases c with _ | c
  · cases b
    · have h1 : ExecLe (.pop 5 (.halt false) .skip .skip) (update (kst R Q Dn Y 0 [false]) 9 [])
          (.halt false) 2 := by
        rw [k9]; exact ExecLe.pop_nil rfl (ExecLe.halt false _)
      exact (ExecLe.seq_halt (ExecLe.pop_cons (cn := .skip) (ct := .pop 5 .skip (.halt false)
        (.halt false)) e9 h1)).cast (by simp) (by omega)
    · have h1 : ExecLe (.pop 5 .skip (.halt false) (.halt false))
          (update (kst R Q Dn Y 0 [true]) 9 []) (.norm (kst R Q Dn Y 0 [])) 2 := by
        rw [k9]; exact ExecLe.pop_nil rfl (ExecLe.skip _)
      exact (ExecLe.seq_norm (ExecLe.pop_cons (cn := .skip) (cf := .pop 5 (.halt false) .skip
        .skip) e9 h1) (hd 0)).cast (by simp) (by omega)
  · have e5 : kst R Q Dn Y (c + 1) [] 5 = true :: List.replicate c true := rfl
    cases b
    · have h1 : ExecLe (.pop 5 (.halt false) .skip .skip) (update (kst R Q Dn Y (c + 1) [false]) 9 [])
          (.norm (kst R Q Dn Y c [])) 2 := by
        rw [k9]; exact (ExecLe.pop_cons e5 (ExecLe.skip _)).cast (by simp [k5]) le_rfl
      exact (ExecLe.seq_norm (ExecLe.pop_cons (cn := .skip) (ct := .pop 5 .skip (.halt false)
        (.halt false)) e9 h1) (hd c)).cast (by simp) (by omega)
    · have h1 : ExecLe (.pop 5 .skip (.halt false) (.halt false))
          (update (kst R Q Dn Y (c + 1) [true]) 9 []) (.halt false) 2 := by
        rw [k9]; exact ExecLe.pop_cons e5 (ExecLe.halt false _)
      exact (ExecLe.seq_halt (ExecLe.pop_cons (cn := .skip) (cf := .pop 5 (.halt false) .skip
        .skip) e9 h1)).cast (by simp) (by omega)

def finalK : Cmd := .seq (.pop 9 .skip .skip (.halt false)) (.seq (allFC 0) (.halt true))

theorem ex_finalK (R Dn : Str) :
    ExecLe finalK (postK R Dn []) (.halt (goK [] R Dn)) (3 * R.length + 8) := by
  have hfin : ∀ R' D' Y' : Str, ExecLe (.seq (allFC 0) (.halt true)) (kst R' [] D' Y' 0 [])
      (.halt (allF R')) (3 * R'.length + 4) := by
    intro R' D' Y'
    have h := ex_allFC 0 R' (kst R' [] D' Y' 0 []) rfl
    cases hR : allF R'
    · rw [hR] at h; simp only [Bool.false_eq_true, if_false] at h
      exact (ExecLe.seq_halt h).cast rfl (by omega)
    · rw [hR] at h; simp only [if_true] at h
      exact (h.seq_norm (ExecLe.halt true _)).cast rfl (by omega)
  have hpre : ∀ R' D' Y' : Str, ExecLe finalK (kst R' [] D' Y' 0 [false]) (.halt (allF R'))
      (3 * R'.length + 6) := by
    intro R' D' Y'
    have h1 : ExecLe (.pop 9 .skip .skip (.halt false)) (kst R' [] D' Y' 0 [false])
        (.norm (kst R' [] D' Y' 0 [])) 2 :=
      (ExecLe.pop_cons (b := false) rfl (ExecLe.skip _)).cast (by rw [k9]) le_rfl
    exact (h1.seq_norm (hfin R' D' Y')).cast rfl (by omega)
  unfold postK
  rcases R with _ | ⟨_ | _, R'⟩
  · exact (hpre [] _ _).cast (by simp [goK, allF]) (by simp)
  · exact (hpre R' _ _).cast (by simp [goK, allF]) (by simp; omega)
  · exact (ExecLe.seq_halt (ExecLe.pop_cons (b := true) rfl (ExecLe.halt false _))).cast
      (by simp [goK, allF]) (by omega)

/-! ## The main loop -/

def mainK : Cmd :=
  .pop 3 finalK (.pop 3 (.halt false) (.seq endK srK) (colK false))
    (.pop 3 (.halt false) (colK true) (colK false))

def loopK : Cmd := .loop mainK

section Main

variable {R Dn Y Q S : Str} {c : ℕ}

theorem mainK_sym {s : SatSym} (hs : s ≠ sep) {r : Res} {T : ℕ}
    (h : ExecLe (colK (isPos s)) (kst R Q Dn Y c S) r T) :
    ExecLe mainK (kst R (ic s ++ Q) Dn Y c S) r (T + 2) := by
  cases s with
  | sep => exact absurd rfl hs
  | zero => exact ExecLe.pop_cons (b := false) rfl (ExecLe.pop_cons (b := true) (s := Q)
      (by simp) (by simpa [k3, isPos] using h))
  | pos => exact ExecLe.pop_cons (b := true) rfl (ExecLe.pop_cons (b := false) (s := Q)
      (by simp) (by simpa [k3, isPos] using h))
  | neg => exact ExecLe.pop_cons (b := true) rfl (ExecLe.pop_cons (b := true) (s := Q)
      (by simp) (by simpa [k3, isPos] using h))

theorem mainK_sep {r : Res} {T : ℕ}
    (h : ExecLe (.seq endK srK) (kst R Q Dn Y c S) r T) :
    ExecLe mainK (kst R (false :: false :: Q) Dn Y c S) r (T + 2) :=
  ExecLe.pop_cons (b := false) rfl (ExecLe.pop_cons (b := false) (s := Q)
      (by simp) (by simpa [k3] using h))

/-- One row. -/
theorem ex_rowK (N : ℕ) (hR : R.length ≤ N) (hD : Dn.length ≤ N) (Q' : Str) (b : Bool)
    (res : Res) (T' : ℕ) (h : ExecLe loopK (postK R Dn Q') res T') :
    ∀ (r : List SatSym) (Y : Str) (c : ℕ), sep ∉ r → Y.length ≤ 2 * N + 1 →
    ExecLe loopK (kst R (r.flatMap ic ++ false :: false :: Q') Dn Y c [b])
      (if decide (c + cnt r Y = 0) == b then res else .halt false)
      (T' + (12 * r.length + 2 * c + 20 * N + 40))
  | [], Y, c, _, hY => by
    have he := ex_endK R Q' Dn Y c b
    cases hc : decide (c = 0) == b
    · rw [hc] at he; simp only [Bool.false_eq_true, if_false] at he
      exact (ExecLe.loop_halt (mainK_sep (ExecLe.seq_halt he))).cast
        (by simp [cnt, hc]) (by omega)
    · rw [hc] at he; simp only [if_true] at he
      have hb := mainK_sep (he.seq_norm (ex_srK R Dn Q'))
      exact (ExecLe.loop_norm hb h).cast (by simp [cnt, hc]) (by simp; omega)
  | s :: r, Y, c, hr, hY => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have hb := mainK_sym (Q := r.flatMap ic ++ false :: false :: Q') hs
      (ex_colK (isPos s) R _ Dn [b] c Y)
    simp only [List.flatMap_cons, List.append_assoc]
    rcases Y with _ | ⟨y0, Y'⟩
    · have ih := ex_rowK N hR hD Q' b res T' h r [] c hr' (by simp)
      simp only [List.tail_nil] at hb
      exact (ExecLe.loop_norm hb ih).cast (by simp [cnt]) (by simp; omega)
    · simp only [List.tail_cons] at hb
      have ih := ex_rowK N hR hD Q' b res T' h r Y'
        (c + hitB (isPos s) (y0 :: Y')) hr' (by simp at hY; omega)
      have hle : hitB (isPos s) (y0 :: Y') ≤ 1 := by simp only [hitB]; split_ifs <;> omega
      have e : c + cnt (s :: r) (y0 :: Y') = c + hitB (isPos s) (y0 :: Y') + cnt r Y' := by
        simp only [cnt, hitB]; omega
      refine (ExecLe.loop_norm hb ih).cast (by rw [e]) ?_
      simp at hY ⊢; omega

/-- Cost of the main phase. -/
def TrowsK (N : ℕ) : List (List SatSym) → ℕ
  | [] => 3 * N + 10
  | r :: rows => 12 * r.length + 20 * N + 40 + TrowsK N rows

theorem ex_rowsK (N : ℕ) : ∀ (rows : List (List SatSym)) (R Dn : Str),
    (∀ r ∈ rows, sep ∉ r) → R.length ≤ N → Dn.length + rows.length ≤ N →
    ExecLe loopK (postK R Dn (enc rows)) (.halt (goK rows R Dn)) (TrowsK N rows)
  | [], R, Dn, _, hR, _ => by
    have hf := ex_finalK R Dn
    have hb : ExecLe mainK (postK R Dn []) (.halt (goK [] R Dn)) (3 * R.length + 8 + 1) :=
      ExecLe.pop_nil rfl hf
    exact (ExecLe.loop_halt hb).cast rfl (by simp [TrowsK]; omega)
  | r :: rows, R, Dn, hrows, hR, hc => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [List.length_cons] at hc
    rw [enc_cons]
    have hRt : R.tail.length ≤ N := by simp; omega
    have ih := ex_rowsK N rows R.tail (R.headD false :: Dn) hrs hRt (by simp; omega)
    have := ex_rowK (R := R.tail) (Dn := R.headD false :: Dn) N hRt (by simp; omega) (enc rows)
      (R.headD false) _ _ ih r (Dn.reverse ++ false :: R.tail) 0 hr (by simp; omega)
    refine this.cast ?_ (by simp [TrowsK]; omega)
    simp only [goK, Nat.zero_add]
    cases decide (cnt r (Dn.reverse ++ false :: R.tail) = 0) == R.headD false <;> rfl

theorem TrowsK_eq (N : ℕ) : ∀ rows : List (List SatSym),
    TrowsK N rows = 12 * (rows.map List.length).sum + rows.length * (20 * N + 40) + 3 * N + 10
  | [] => by simp [TrowsK]
  | r :: rows => by simp only [TrowsK, TrowsK_eq N rows, List.map_cons, List.sum_cons,
      List.length_cons]; ring

end Main

/-! ## The whole verifier -/

def verK : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq srK loopK)))

/-- Time bound of the verifier. -/
def TverK (n : ℕ) : ℕ := (3 * n + 4) + (4 * n + 6) + (4 * n + 2) + (10 * n + 15) +
  (12 * n + n * (20 * n + 40) + 3 * n + 10)

theorem exec_verK (z : Str) :
    ExecLe verK (init [z]).stk (.halt (vresK (dec z).1 (dec z).2)) (TverK z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      kst y (enc (clauses w)) [] [] 0 [] := by
    funext j
    simp only [σ₂, σ₁, kst, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hS := ex_srK y [] (enc (clauses w))
  have hR := ex_rowsK z.length (clauses w) y [] (sep_not_mem_clauses w) (by omega)
    (by simp; omega)
  have hall := hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hS.seq_norm hR)))
  refine hall.cast rfl ?_
  rw [TrowsK_eq]
  simp only [htl, TverK, List.length_nil]
  have h1 : (clauses w).length * (20 * z.length + 40) ≤ z.length * (20 * z.length + 40) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem TverK_le (n : ℕ) : TverK n ≤ tb 8 n := by
  unfold TverK tb
  have hm : 2 ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have e : (n + 2) ^ 8 = (n + 2) ^ 2 * (n + 2) ^ 6 := by ring
  have : 64 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 6 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by simpa using hm)
  nlinarith

end Pnp.Karp.Kernel
