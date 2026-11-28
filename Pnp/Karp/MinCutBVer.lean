import Pnp.Karp.MinCutB
import Pnp.Karp.MaxCutVer
import Pnp.Karp.SubIsoVer

/-!
# MINIMUM CUT INTO BOUNDED SETS ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(`Pnp/Karp/MinCutB.lean`) and a certificate `y : List Bool` (bit `i` is the side of vertex `i`,
missing bits are `false`).  Stack layout: the MAX CUT layout `st1` on the stacks `< 10`
(`Pnp/Karp/MaxCutVer.lean`; stack `4` holds `K`, stack `5` the number of cut edges) and, glued
on by the frame lemma `siv_frame` (`Pnp/Karp/SubIsoVer.lean`):

* `11`: `s + 1 - i` at row `i` (unary);  `12`: `t + 1 - i` at row `i`;
* `13`: the remaining budget of `true` rows (`B` minus the `true` rows so far);
* `14`: the remaining budget of `false` rows.

Program (`mbv_ver`):
1. `phaseA`, `trimC 2`, `move 2 3`: parse the code;  `mbv_rd`: read the rows `K` (into `4`),
   `B` (into `13` and `14`), `s` (into `11`, plus one) and `t` (into `12`, plus one); halt
   `false` if a row is missing;
2. `mcv_srM`: start the first row;
3. `mbv_mainLoop`: the MAX CUT main loop; at the end of each row the extra step `mbv_extra`
   checks the side constraints of the row (`s` must be `true`, `t` must be `false`, the budget
   of the row's side must be positive) and decrements the counters; at the end of the input,
   `s < n`, `t < n` (stacks `11`, `12` empty) and `cut ≤ K`.

`mbv_exec_ver`: the program halts with `mbv_vres (dec z).1 (dec z).2` on every input `z`, within
`mbv_Tver |z|` steps.
-/

namespace Pnp.Karp.MinCutB

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.MaxCut Pnp.Karp.SubIso

/-! ## Semantics -/

/-- What the main loop computes (`s, t`: the shifted indices, `p, q`: the budgets). -/
def mbv_go (K : ℕ) : List (List SatSym) → Str → Str → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, c, s, t, _, _ => decide (s = 0) && decide (t = 0) && decide (c ≤ K)
  | r :: rows, R, Dn, c, s, t, p, q =>
      if R.headD false then
        !(decide (t = 1 ∨ p = 0)) &&
          mbv_go K rows R.tail (true :: Dn) (c + mcv_rowCnt true r Dn.reverse) (s - 1) (t - 1)
            (p - 1) q
      else
        !(decide (s = 1 ∨ q = 0)) &&
          mbv_go K rows R.tail (false :: Dn) (c + mcv_rowCnt false r Dn.reverse) (s - 1) (t - 1)
            p (q - 1)

/-- The answer of the verifier on the rows `cl` and the certificate `y`. -/
def mbv_vc (cl : List (List SatSym)) (y : Str) : Bool :=
  match cl with
  | kr :: br :: sr :: tr :: rows =>
      mbv_go kr.length rows y [] 0 (sr.length + 1) (tr.length + 1) br.length br.length
  | _ => false

/-- The answer of the verifier on `(w, y)`. -/
def mbv_vres (w : List SatSym) (y : Str) : Bool := mbv_vc (clauses w) y

/-! ## Stack layout -/

/-- The extra stacks. -/
def mbv_ex (s t p q : ℕ) : ℕ → Str := fun j =>
  if j = 11 then List.replicate s true else if j = 12 then List.replicate t true else
  if j = 13 then List.replicate p true else if j = 14 then List.replicate q true else []

/-- The whole state. -/
def mbv_st (R Q Dn Y : Str) (K c : ℕ) (b : Bool) (s t p q : ℕ) : ℕ → Str :=
  siv_gl 10 (st1 R Q Dn Y K c b) (mbv_ex s t p q)

/-- The state after starting a row. -/
def mbv_post (R Dn Q : Str) (K c s t p q : ℕ) : ℕ → Str :=
  mbv_st R.tail Q (R.headD false :: Dn) Dn.reverse K c (R.headD false) s t p q

theorem mbv_gl_update_hi {k : ℕ} (hk : 10 ≤ k) (σ e : ℕ → Str) (v : Str) :
    update (siv_gl 10 σ e) k v = siv_gl 10 σ (update e k v) := by
  funext j; unfold siv_gl
  by_cases hj : j = k
  · subst hj; simp [show ¬ j < 10 by omega]
  · rw [update_of_ne hj]; split_ifs <;> simp [update_of_ne hj]

theorem mbv_liftN {c : Cmd} (hc : siv_ok 10 c = true) (e : ℕ → Str) {σ σ' : ℕ → Str} {T : ℕ}
    (h : ExecLe c σ (.norm σ') T) : ExecLe c (siv_gl 10 σ e) (.norm (siv_gl 10 σ' e)) T :=
  siv_frameLe e hc h

section St
variable {R Q Dn Y : Str} {K c : ℕ} {b : Bool} {s t p q : ℕ}

theorem mbv_u0 (R' : Str) : update (mbv_st R Q Dn Y K c b s t p q) 0 R' =
    mbv_st R' Q Dn Y K c b s t p q := by
  rw [mbv_st, siv_gl_update (by norm_num), u0]; rfl
theorem mbv_u3 (Q' : Str) : update (mbv_st R Q Dn Y K c b s t p q) 3 Q' =
    mbv_st R Q' Dn Y K c b s t p q := by
  rw [mbv_st, siv_gl_update (by norm_num), u3]; rfl
theorem mbv_u4 (K' : ℕ) : update (mbv_st R Q Dn Y K c b s t p q) 4 (List.replicate K' true) =
    mbv_st R Q Dn Y K' c b s t p q := by
  rw [mbv_st, siv_gl_update (by norm_num), u4]; rfl
theorem mbv_u9f : update (mbv_st R Q Dn Y K c b s t p q) 9 [] =
    mbv_st R Q Dn Y K c false s t p q := by
  rw [mbv_st, siv_gl_update (by norm_num), show ([] : Str) = CookLevin.fl false from rfl, u9]; rfl

theorem mbv_u11 (s' : ℕ) : update (mbv_st R Q Dn Y K c b s t p q) 11 (List.replicate s' true) =
    mbv_st R Q Dn Y K c b s' t p q := by
  rw [mbv_st, mbv_gl_update_hi (by norm_num)]; congr 1
  funext j; simp only [mbv_ex, update_apply]; split_ifs <;> simp_all
theorem mbv_u12 (t' : ℕ) : update (mbv_st R Q Dn Y K c b s t p q) 12 (List.replicate t' true) =
    mbv_st R Q Dn Y K c b s t' p q := by
  rw [mbv_st, mbv_gl_update_hi (by norm_num)]; congr 1
  funext j; simp only [mbv_ex, update_apply]; split_ifs <;> simp_all
theorem mbv_u13 (p' : ℕ) : update (mbv_st R Q Dn Y K c b s t p q) 13 (List.replicate p' true) =
    mbv_st R Q Dn Y K c b s t p' q := by
  rw [mbv_st, mbv_gl_update_hi (by norm_num)]; congr 1
  funext j; simp only [mbv_ex, update_apply]; split_ifs <;> simp_all
theorem mbv_u14 (q' : ℕ) : update (mbv_st R Q Dn Y K c b s t p q) 14 (List.replicate q' true) =
    mbv_st R Q Dn Y K c b s t p q' := by
  rw [mbv_st, mbv_gl_update_hi (by norm_num)]; congr 1
  funext j; simp only [mbv_ex, update_apply]; split_ifs <;> simp_all

end St

/-! ## Counter commands -/

/-- Decrement a unary counter; with `fail`, halt `false` when it was exactly `1`. -/
def mbv_cd (k : ℕ) (fail : Bool) : Cmd :=
  .pop k .skip .skip (.pop k (if fail then .halt false else .skip) .skip (.push k true))

theorem mbv_ex_cd (k : ℕ) (fail : Bool) (σ : ℕ → Str) (m : ℕ)
    (h : σ k = List.replicate m true) :
    ExecLe (mbv_cd k fail) σ (if fail = true ∧ m = 1 then .halt false
      else .norm (update σ k (List.replicate (m - 1) true))) 4 := by
  rcases m with _ | _ | m
  · refine (ExecLe.pop_nil h (ExecLe.skip _)).cast ?_ (by omega)
    rw [if_neg (by simp)]
    congr 1
    rw [show List.replicate (0 - 1) true = σ k by simp [h]]
    exact (Function.update_eq_self k σ).symm
  · have h' : update σ k [] k = [] := update_self ..
    cases fail
    · exact (ExecLe.pop_cons (b := true) (s := []) h (ExecLe.pop_nil h' (ExecLe.skip _))).cast
        (by simp) (by omega)
    · exact (ExecLe.pop_cons (b := true) (s := []) h
        (ExecLe.pop_nil h' (ExecLe.halt false _))).cast (by simp) (by omega)
  · have h1 : σ k = true :: (true :: List.replicate m true) := by
      rw [h]; rfl
    have h2 : update σ k (true :: List.replicate m true) k = true :: List.replicate m true :=
      update_self ..
    refine (ExecLe.pop_cons h1 (ExecLe.pop_cons h2 (ExecLe.push k true _))).cast ?_ (by omega)
    rw [if_neg (by omega)]
    simp [Function.update_idem, List.replicate_succ]

/-- Spend one unit of a budget; halt `false` if it is exhausted. -/
def mbv_bud (k : ℕ) : Cmd := .pop k (.halt false) .skip .skip

theorem mbv_ex_bud (k : ℕ) (σ : ℕ → Str) (m : ℕ) (h : σ k = List.replicate m true) :
    ExecLe (mbv_bud k) σ (if m = 0 then .halt false
      else .norm (update σ k (List.replicate (m - 1) true))) 2 := by
  rcases m with _ | m
  · exact (ExecLe.pop_nil h (ExecLe.halt false _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := true) (s := List.replicate m true) (by rw [h]; rfl)
      (ExecLe.skip _)).cast (by simp) (by omega)

/-- The extra step at the end of a row (stack `9`: the side of the row). -/
def mbv_extra : Cmd :=
  .pop 9 (.seq (mbv_cd 11 true) (.seq (mbv_cd 12 false) (mbv_bud 14))) .skip
    (.seq (mbv_cd 11 false) (.seq (mbv_cd 12 true) (mbv_bud 13)))

/-- The result of the extra step. -/
def mbv_xr (R Q Dn Y : Str) (K c : ℕ) (b : Bool) (s t p q : ℕ) : Res :=
  if b then
    (if t = 1 ∨ p = 0 then .halt false
      else .norm (mbv_st R Q Dn Y K c false (s - 1) (t - 1) (p - 1) q))
  else
    (if s = 1 ∨ q = 0 then .halt false
      else .norm (mbv_st R Q Dn Y K c false (s - 1) (t - 1) p (q - 1)))

theorem mbv_ex_extra (R Q Dn Y : Str) (K c : ℕ) (b : Bool) (s t p q : ℕ) :
    ExecLe mbv_extra (mbv_st R Q Dn Y K c b s t p q) (mbv_xr R Q Dn Y K c b s t p q) 12 := by
  cases b
  · have hc1 := mbv_ex_cd 11 true (mbv_st R Q Dn Y K c false s t p q) s rfl
    by_cases hs : s = 1
    · rw [if_pos ⟨rfl, hs⟩] at hc1
      exact (ExecLe.pop_nil rfl (ExecLe.seq_halt hc1)).cast (by simp [mbv_xr, hs]) (by omega)
    rw [if_neg (by simp [hs]), mbv_u11] at hc1
    have hc2 := mbv_ex_cd 12 false (mbv_st R Q Dn Y K c false (s - 1) t p q) t rfl
    rw [if_neg (by simp), mbv_u12] at hc2
    have hb := mbv_ex_bud 14 (mbv_st R Q Dn Y K c false (s - 1) (t - 1) p q) q rfl
    by_cases hq : q = 0
    · rw [if_pos hq] at hb
      exact (ExecLe.pop_nil rfl (hc1.seq_norm (hc2.seq_norm hb))).cast
        (by simp [mbv_xr, hs, hq]) (by omega)
    · rw [if_neg hq, mbv_u14] at hb
      exact (ExecLe.pop_nil rfl (hc1.seq_norm (hc2.seq_norm hb))).cast
        (by simp [mbv_xr, hs, hq]) (by omega)
  · have hc1 := mbv_ex_cd 11 false (mbv_st R Q Dn Y K c false s t p q) s rfl
    rw [if_neg (by simp), mbv_u11] at hc1
    have hc2 := mbv_ex_cd 12 true (mbv_st R Q Dn Y K c false (s - 1) t p q) t rfl
    have h9 : mbv_st R Q Dn Y K c true s t p q 9 = true :: [] := rfl
    by_cases ht : t = 1
    · rw [if_pos ⟨rfl, ht⟩] at hc2
      refine (ExecLe.pop_cons h9 (by
        rw [mbv_u9f]; exact hc1.seq_norm (ExecLe.seq_halt hc2))).cast
        (by simp [mbv_xr, ht]) (by omega)
    rw [if_neg (by simp [ht]), mbv_u12] at hc2
    have hb := mbv_ex_bud 13 (mbv_st R Q Dn Y K c false (s - 1) (t - 1) p q) p rfl
    by_cases hp : p = 0
    · rw [if_pos hp] at hb
      exact (ExecLe.pop_cons h9 (by rw [mbv_u9f]; exact hc1.seq_norm (hc2.seq_norm hb))).cast
        (by simp [mbv_xr, ht, hp]) (by omega)
    · rw [if_neg hp, mbv_u13] at hb
      exact (ExecLe.pop_cons h9 (by rw [mbv_u9f]; exact hc1.seq_norm (hc2.seq_norm hb))).cast
        (by simp [mbv_xr, ht, hp]) (by omega)

/-- Final check: stacks `11`, `12` empty and `c ≤ K`, i.e. `c < K + 1`. -/
def mbv_final : Cmd :=
  .seq (.pop 11 .skip (.halt false) (.halt false)) (.seq (.pop 12 .skip (.halt false) (.halt false))
    (.seq (.push 4 true) (.seq (gtCmd 4 5) (.halt false))))

theorem mbv_ex_final (R Q Dn Y : Str) (K c : ℕ) (b : Bool) (s t p q : ℕ) :
    ExecLe mbv_final (mbv_st R Q Dn Y K c b s t p q)
      (.halt (decide (s = 0) && decide (t = 0) && decide (c ≤ K))) (2 * K + 5 * c + 16) := by
  rcases s with _ | s
  swap
  · exact (ExecLe.seq_halt (ExecLe.pop_cons (b := true) (s := List.replicate s true) rfl
      (ExecLe.halt false _))).cast (by simp) (by omega)
  rcases t with _ | t
  swap
  · exact (ExecLe.seq_norm (ExecLe.pop_nil rfl (ExecLe.skip _)) (ExecLe.seq_halt
      (ExecLe.pop_cons (b := true) (s := List.replicate t true) rfl
      (ExecLe.halt false _)))).cast (by simp) (by omega)
  have hp : ExecLe (.push 4 true) (mbv_st R Q Dn Y K c b 0 0 p q)
      (.norm (mbv_st R Q Dn Y (K + 1) c b 0 0 p q)) 1 :=
    (ExecLe.push 4 true _).cast (by
      rw [show (true :: mbv_st R Q Dn Y K c b 0 0 p q 4) = List.replicate (K + 1) true from rfl,
        mbv_u4]) le_rfl
  have hg := exec_gtCmd (yes := 4) (no := 5) (by decide) (mbv_st R Q Dn Y (K + 1) c b 0 0 p q)
  have e4 : (mbv_st R Q Dn Y (K + 1) c b 0 0 p q 4).length = K + 1 := by
    show (List.replicate (K + 1) true).length = _; simp
  have e5 : (mbv_st R Q Dn Y (K + 1) c b 0 0 p q 5).length = c := by
    show (List.replicate c true).length = _; simp
  rw [e4, e5] at hg
  have hgh : ExecLe (.seq (gtCmd 4 5) (.halt false)) (mbv_st R Q Dn Y (K + 1) c b 0 0 p q)
      (.halt (decide (c ≤ K))) (2 * K + 5 * c + 10) := by
    by_cases hl : c < K + 1
    · exact (ExecLe.seq_halt (hg.1 hl)).cast (by simp; omega) (by omega)
    · exact ((hg.2 hl).seq_norm (ExecLe.halt false _)).cast (by simp; omega) (by omega)
  exact ((ExecLe.pop_nil rfl (ExecLe.skip _)).seq_norm ((ExecLe.pop_nil rfl
    (ExecLe.skip _)).seq_norm (hp.seq_norm hgh))).cast (by simp) (by omega)

/-! ## The main loop -/

/-- Loop body of the main phase. -/
def mbv_mainB : Cmd :=
  .pop 3 mbv_final
    (.pop 3 (.halt false) (.seq mbv_extra (.seq mcv_endRow mcv_srM)) (mcv_colStep false))
    (.pop 3 (.halt false) (mcv_colStep true) (mcv_colStep false))

def mbv_mainLoop : Cmd := .loop mbv_mainB

section Main

variable {R Dn Y Q : Str} {K c : ℕ} {b : Bool} {s t p q : ℕ}

theorem mbv_mainB_sym {x : SatSym} (hs : x ≠ sep) {r : Res} {T : ℕ}
    (h : ExecLe (mcv_colStep (isPos x)) (mbv_st R Q Dn Y K c b s t p q) r T) :
    ExecLe mbv_mainB (mbv_st R (ic x ++ Q) Dn Y K c b s t p q) r (T + 2) := by
  cases x with
  | sep => exact absurd rfl hs
  | zero => exact ExecLe.pop_cons (b := false) rfl (ExecLe.pop_cons (b := true) (s := Q)
      (by simp) (by simpa [mbv_u3, isPos] using h))
  | pos => exact ExecLe.pop_cons (b := true) rfl (ExecLe.pop_cons (b := false) (s := Q)
      (by simp) (by simpa [mbv_u3, isPos] using h))
  | neg => exact ExecLe.pop_cons (b := true) rfl (ExecLe.pop_cons (b := true) (s := Q)
      (by simp) (by simpa [mbv_u3, isPos] using h))

theorem mbv_mainB_sep {r : Res} {T : ℕ}
    (h : ExecLe (.seq mbv_extra (.seq mcv_endRow mcv_srM)) (mbv_st R Q Dn Y K c b s t p q) r T) :
    ExecLe mbv_mainB (mbv_st R (false :: false :: Q) Dn Y K c b s t p q) r (T + 2) :=
  ExecLe.pop_cons (b := false) rfl (ExecLe.pop_cons (b := false) (s := Q)
      (by simp) (by simpa [mbv_u3] using h))

theorem mbv_ok_colStep (ok : Bool) : siv_ok 10 (mcv_colStep ok) = true := by
  cases ok <;> decide
theorem mbv_ok_endRow : siv_ok 10 mcv_endRow = true := by decide
theorem mbv_ok_srM : siv_ok 10 mcv_srM = true := by decide

/-- The symbols of one row. -/
theorem mbv_ex_cols (Q' : Str) : ∀ (r : List SatSym) (Y : Str) (c : ℕ), sep ∉ r →
    ∀ (res : Res) (T' : ℕ),
    ExecLe mbv_mainLoop (mbv_st R (false :: false :: Q') Dn (Y.drop r.length) K
      (c + mcv_rowCnt b r Y) b s t p q) res T' →
    ExecLe mbv_mainLoop (mbv_st R (r.flatMap ic ++ false :: false :: Q') Dn Y K c b s t p q) res
      (T' + 6 * r.length)
  | [], Y, c, _, res, T', h => by
    simpa [mcv_rowCnt] using h
  | x :: r, Y, c, hr, res, T', h => by
    have hs : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have hcs := mbv_liftN (mbv_ok_colStep (isPos x)) (mbv_ex s t p q)
      (mcv_ex_colStep (isPos x) b R (r.flatMap ic ++ false :: false :: Q') Dn Y K c)
    have hb := mbv_mainB_sym (Q := r.flatMap ic ++ false :: false :: Q') hs hcs
    have ih := mbv_ex_cols Q' r Y.tail (c + mcv_inc (isPos x) b Y) hr' res T'
      (by simpa only [mcv_rowCnt, Nat.add_assoc, List.drop_tail, List.length_cons] using h)
    simp only [List.flatMap_cons, List.append_assoc]
    exact (ExecLe.loop_norm hb ih).cast rfl (by simp; omega)

/-- Cost of the main phase. -/
def mbv_Trows (N : ℕ) : List (List SatSym) → ℕ
  | [] => 7 * N + 20
  | r :: rows => 6 * r.length + 7 * N + 40 + mbv_Trows N rows

theorem mbv_Trows_ge (N : ℕ) : ∀ rows : List (List SatSym), 7 * N + 20 ≤ mbv_Trows N rows
  | [] => le_rfl
  | r :: rows => by have := mbv_Trows_ge N rows; simp only [mbv_Trows]; omega

theorem mbv_ex_rows (N : ℕ) (hK : K ≤ N) : ∀ (rows : List (List SatSym)) (R Dn : Str)
    (c s t p q : ℕ),
    (∀ r ∈ rows, sep ∉ r) → Dn.length + rows.length ≤ N → c + (rows.map List.length).sum ≤ N →
    ExecLe mbv_mainLoop (mbv_post R Dn (enc rows) K c s t p q)
      (.halt (mbv_go K rows R Dn c s t p q)) (mbv_Trows N rows)
  | [], R, Dn, c, s, t, p, q, _, hN, hc => by
    have hf := mbv_ex_final R.tail [] (R.headD false :: Dn) Dn.reverse K c (R.headD false) s t p q
    have hb : ExecLe mbv_mainB (mbv_post R Dn [] K c s t p q)
        (.halt (mbv_go K [] R Dn c s t p q)) (2 * K + 5 * c + 16 + 1) :=
      ExecLe.pop_nil rfl (hf.cast (by simp [mbv_go]) le_rfl)
    exact (ExecLe.loop_halt hb).cast rfl (by simp [mbv_Trows] at hc ⊢; omega)
  | r :: rows, R, Dn, c, s, t, p, q, hrows, hN, hc => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hN hc
    have hge := mbv_Trows_ge N rows
    unfold mbv_post
    rw [enc_cons]
    refine (mbv_ex_cols (enc rows) r Dn.reverse c hr _ (7 * N + 40 + mbv_Trows N rows) ?_).cast
      rfl (by simp only [mbv_Trows]; omega)
    have hY : (Dn.reverse.drop r.length).length ≤ N := by simp; omega
    cases hb : R.headD false
    · have hle := mcv_rowCnt_le false r Dn.reverse
      have hx := mbv_ex_extra R.tail (enc rows) (false :: Dn) (Dn.reverse.drop r.length) K
        (c + mcv_rowCnt false r Dn.reverse) false s t p q
      by_cases hsq : s = 1 ∨ q = 0
      · rw [mbv_xr, if_neg (by simp), if_pos hsq] at hx
        exact (ExecLe.loop_halt (mbv_mainB_sep (ExecLe.seq_halt hx))).cast
          (by rw [mbv_go, hb]; simp [hsq]) (by omega)
      rw [mbv_xr, if_neg (by simp), if_neg hsq] at hx
      have hE := mbv_liftN mbv_ok_endRow (mbv_ex (s - 1) (t - 1) p (q - 1))
        (mcv_ex_endRow false R.tail (enc rows) (false :: Dn) (Dn.reverse.drop r.length) K
          (c + mcv_rowCnt false r Dn.reverse))
      have hS := mbv_liftN mbv_ok_srM (mbv_ex (s - 1) (t - 1) p (q - 1))
        (mcv_ex_srM R.tail (false :: Dn) (enc rows) K (c + mcv_rowCnt false r Dn.reverse))
      have ih := mbv_ex_rows N hK rows R.tail (false :: Dn) (c + mcv_rowCnt false r Dn.reverse)
        (s - 1) (t - 1) p (q - 1) hrs (by simp; omega) (by omega)
      have := ExecLe.loop_norm (mbv_mainB_sep (hx.seq_norm (hE.seq_norm hS))) ih
      exact this.cast (by rw [mbv_go, hb]; simp [hsq]) (by simp; omega)
    · have hle := mcv_rowCnt_le true r Dn.reverse
      have hx := mbv_ex_extra R.tail (enc rows) (true :: Dn) (Dn.reverse.drop r.length) K
        (c + mcv_rowCnt true r Dn.reverse) true s t p q
      by_cases htp : t = 1 ∨ p = 0
      · rw [mbv_xr, if_pos rfl, if_pos htp] at hx
        exact (ExecLe.loop_halt (mbv_mainB_sep (ExecLe.seq_halt hx))).cast
          (by rw [mbv_go, hb]; simp [htp]) (by omega)
      rw [mbv_xr, if_pos rfl, if_neg htp] at hx
      have hE := mbv_liftN mbv_ok_endRow (mbv_ex (s - 1) (t - 1) (p - 1) q)
        (mcv_ex_endRow false R.tail (enc rows) (true :: Dn) (Dn.reverse.drop r.length) K
          (c + mcv_rowCnt true r Dn.reverse))
      have hS := mbv_liftN mbv_ok_srM (mbv_ex (s - 1) (t - 1) (p - 1) q)
        (mcv_ex_srM R.tail (true :: Dn) (enc rows) K (c + mcv_rowCnt true r Dn.reverse))
      have ih := mbv_ex_rows N hK rows R.tail (true :: Dn) (c + mcv_rowCnt true r Dn.reverse)
        (s - 1) (t - 1) (p - 1) q hrs (by simp; omega) (by omega)
      have := ExecLe.loop_norm (mbv_mainB_sep (hx.seq_norm (hE.seq_norm hS))) ih
      exact this.cast (by rw [mbv_go, hb]; simp [htp]) (by simp; omega)

end Main

end Pnp.Karp.MinCutB
