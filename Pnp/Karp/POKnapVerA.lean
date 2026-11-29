import Pnp.Karp.POKnap
import Pnp.Karp.CliqueVer

/-!
# PARTIALLY ORDERED KNAPSACK (unary) ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `br :: kr :: items`, `Pnp/Karp/POKnap.lean`) and a certificate `y : List Bool` (bit `u`:
item `u` is selected).  The item rows are read in groups of three (size, value, predecessors);
an incomplete last group is ignored.

Stack layout (`pkv_st`): `0`: unread certificate bits `R`; `3`: the code of the remaining rows
`Q`; `4`: the remaining budget `B - Σ sizes` (unary); `5`: the remaining value demand (unary);
`6`: the read certificate bits `Dn` (reversed); `7`: the column bits `Y` (in a predecessor row
of a selected item: the whole certificate); `8`: a temporary; `10`, `11`: the size and the
value of the current item (unary; committed at the end of a complete group).

Program (`pkv_ver`): `phaseA`, `trimC 2`, `move 2 3`, read `br` into `4` and `kr` into `5`
(`pkv_cnR`), then the main loop `pkv_mL` (one group per iteration; at the end of the input the
answer is "stack `5` is empty").  In the predecessor row of a selected item every `pos` column
needs a set certificate bit (`pkv_cl`).
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Semantics -/

/-- Check of a predecessor row against the bits `Y`: every `pos` column has a set bit. -/
def pkv_cl : List SatSym → Str → Bool
  | [], _ => true
  | s :: r, Y => (!isPos s || Y.headD false) && pkv_cl r Y.tail

/-- What the main loop computes (`b`: remaining budget, `k`: remaining value demand). -/
def pkv_go : List (List SatSym) → Str → Str → ℕ → ℕ → Bool
  | r0 :: r1 :: r2 :: rows, R, Dn, b, k =>
    if R.headD false then
      pkv_cl r2 (Dn.reverse ++ R) && decide (r0.length ≤ b) &&
        pkv_go rows R.tail (true :: Dn) (b - r0.length) (k - r1.length)
    else pkv_go rows R.tail (false :: Dn) b k
  | _, _, _, _, k => decide (k = 0)

/-- The answer of the verifier on `(w, y)`. -/
def pkv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | br :: kr :: items => pkv_go items y [] br.length kr.length
  | _ => false

/-! ## Stack layout -/

/-- The stacks of the main phase. -/
def pkv_st (R Q Dn Y : Str) (b k s v : ℕ) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 4 then List.replicate b true else
  if j = 5 then List.replicate k true else if j = 6 then Dn else if j = 7 then Y else
  if j = 10 then List.replicate s true else if j = 11 then List.replicate v true else []

macro "pkx" : tactic =>
  `(tactic| (funext j; simp only [pkv_st, update_apply]; split_ifs <;> simp_all))

/-! ## Rows -/

/-- Read a row, running `aZ` / `aP` / `aN` per symbol `zero` / `pos` / `neg`. -/
def pkv_rowL (aZ aP aN : Cmd) : Cmd :=
  .loop (.pop 3 (.halt false) (.pop 3 (.halt false) .brk aZ) (.pop 3 (.halt false) aP aN))

def pkv_act (aZ aP aN : Cmd) : SatSym → Cmd
  | zero => aZ
  | pos => aP
  | _ => aN

theorem pkv_ex_sym {aZ aP aN : Cmd} {s : SatSym} (hs : s ≠ sep) {σ : ℕ → Str} {rest : Str}
    {r : Res} {T : ℕ} (h3 : σ 3 = ic s ++ rest)
    (h : ExecLe (pkv_act aZ aP aN s) (update σ 3 rest) r T) :
    ExecLe (.pop 3 (.halt false) (.pop 3 (.halt false) .brk aZ) (.pop 3 (.halt false) aP aN))
      σ r (T + 2) := by
  cases s with
  | sep => exact absurd rfl hs
  | zero => exact ExecLe.pop_cons (b := false) h3 (ExecLe.pop_cons (b := true) (s := rest)
      (by simp) (by simpa [pkv_act] using h))
  | pos => exact ExecLe.pop_cons (b := true) h3 (ExecLe.pop_cons (b := false) (s := rest)
      (by simp) (by simpa [pkv_act] using h))
  | neg => exact ExecLe.pop_cons (b := true) h3 (ExecLe.pop_cons (b := true) (s := rest)
      (by simp) (by simpa [pkv_act] using h))

theorem pkv_ex_end {aZ aP aN : Cmd} {σ : ℕ → Str} {Q : Str}
    (h3 : σ 3 = false :: false :: Q) :
    ExecLe (pkv_rowL aZ aP aN) σ (.norm (update σ 3 Q)) 3 :=
  (ExecLe.loop_brk (ExecLe.pop_cons (b := false) h3 (ExecLe.pop_cons (b := false) (s := Q)
    (by simp) (ExecLe.brk _)))).cast (by simp) le_rfl

/-- Counting row: one `true` on stack `k` per symbol. -/
def pkv_cnR (k : ℕ) : Cmd := pkv_rowL (.push k true) (.push k true) (.push k true)

/-- Skipped row. -/
def pkv_skR : Cmd := pkv_rowL .skip .skip .skip

/-- Predecessor row of a selected item. -/
def pkv_clR : Cmd :=
  pkv_rowL (.pop 7 .skip .skip .skip) (.pop 7 (.halt false) (.halt false) .skip)
    (.pop 7 .skip .skip .skip)

theorem pkv_ex_cnR {k : ℕ} (hk : k ≠ 3) : ∀ (r : List SatSym) (σ : ℕ → Str) (Q : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q →
    ExecLe (pkv_cnR k) σ (.norm (update (update σ 3 Q) k (List.replicate r.length true ++ σ k)))
      (3 * r.length + 3)
  | [], σ, Q, _, h => (pkv_ex_end (by simpa using h)).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | s :: r, σ, Q, hr, h => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    set rest := r.flatMap ic ++ false :: false :: Q with hrest
    have ih := pkv_ex_cnR hk r (update (update σ 3 rest) k (true :: (update σ 3 rest) k)) Q
      (fun e => hr (List.mem_cons_of_mem _ e)) (by simp [update_of_ne (Ne.symm hk), hrest])
    have hp : ExecLe (pkv_act (.push k true) (.push k true) (.push k true) s) (update σ 3 rest)
        (.norm (update (update σ 3 rest) k (true :: (update σ 3 rest) k))) 1 := by
      cases s <;> exact ExecLe.push k true _
    have hb := pkv_ex_sym hs (by simp [h]; exact hrest) hp
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [List.replicate_succ']

theorem pkv_ex_skR : ∀ (r : List SatSym) (σ : ℕ → Str) (Q : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q →
    ExecLe pkv_skR σ (.norm (update σ 3 Q)) (3 * r.length + 3)
  | [], σ, Q, _, h => pkv_ex_end (by simpa using h)
  | s :: r, σ, Q, hr, h => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    set rest := r.flatMap ic ++ false :: false :: Q with hrest
    have ih := pkv_ex_skR r (update σ 3 rest) Q (fun e => hr (List.mem_cons_of_mem _ e)) (by simp [hrest])
    have hp : ExecLe (pkv_act .skip .skip .skip s) (update σ 3 rest) (.norm (update σ 3 rest)) 1 := by
      cases s <;> exact ExecLe.skip _
    have hb := pkv_ex_sym hs (by simp [h]; exact hrest) hp
    exact (ExecLe.loop_norm hb ih).cast (by simp) (by simp; omega)

theorem pkv_ex_popY (σ : ℕ → Str) :
    ExecLe (.pop 7 .skip .skip .skip) σ (.norm (update σ 7 (σ 7).tail)) 2 := by
  rcases h : σ 7 with _ | ⟨x, Y⟩
  · exact (ExecLe.pop_nil h (ExecLe.skip _)).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) le_rfl
  · exact (ExecLe.pop_same h (ExecLe.skip _)).cast (by simp) le_rfl

theorem pkv_ex_chkY (σ : ℕ → Str) :
    ExecLe (.pop 7 (.halt false) (.halt false) .skip) σ
      (if (σ 7).headD false then .norm (update σ 7 (σ 7).tail) else .halt false) 2 := by
  rcases h : σ 7 with _ | ⟨_ | _, Y⟩
  · exact (ExecLe.pop_nil h (ExecLe.halt false _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons h (ExecLe.halt false _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons h (ExecLe.skip _)).cast (by simp) le_rfl

theorem pkv_drop_tail (Y : Str) (n : ℕ) : Y.tail.drop n = Y.drop (n + 1) := by
  cases Y <;> simp

theorem pkv_ex_clR : ∀ (r : List SatSym) (σ : ℕ → Str) (Q : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q →
    ExecLe pkv_clR σ (if pkv_cl r (σ 7) then .norm (update (update σ 3 Q) 7 ((σ 7).drop r.length))
      else .halt false) (4 * r.length + 3)
  | [], σ, Q, _, h => (pkv_ex_end (by simpa using h)).cast
      (by simp only [pkv_cl, if_true, List.length_nil, List.drop_zero]; congr 1; funext j
          simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | s :: r, σ, Q, hr, h => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    set rest := r.flatMap ic ++ false :: false :: Q with hrest
    set σ' := update (update σ 3 rest) 7 (σ 7).tail
    have ih := pkv_ex_clR r σ' Q (fun e => hr (List.mem_cons_of_mem _ e)) (by simp [σ', hrest])
    have e7 : σ' 7 = (σ 7).tail := by simp [σ']
    have e3 : (update σ 3 rest) 7 = σ 7 := by simp
    rw [e7] at ih
    have hfin : update (update σ' 3 Q) 7 ((σ 7).tail.drop r.length) =
        update (update σ 3 Q) 7 ((σ 7).drop (r.length + 1)) := by
      rw [pkv_drop_tail]; funext j; simp only [σ', update_apply]; split_ifs <;> simp_all
    rw [hfin] at ih
    by_cases hp : s = pos
    · subst hp
      have hc := pkv_ex_chkY (update σ 3 rest)
      rw [e3] at hc
      cases hY : (σ 7).headD false
      · rw [hY] at hc
        have e : pkv_cl (pos :: r) (σ 7) = false := by simp only [pkv_cl, isPos, hY]; rfl
        exact (ExecLe.loop_halt (pkv_ex_sym (aZ := .pop 7 .skip .skip .skip)
          (aN := .pop 7 .skip .skip .skip) hs (by simp [h]; exact hrest) hc)).cast
          (by rw [e]; rfl) (by simp; omega)
      · rw [hY] at hc
        have hb := pkv_ex_sym (aZ := .pop 7 .skip .skip .skip) (aN := .pop 7 .skip .skip .skip)
          hs (by simp [h]; exact hrest) hc
        have e : pkv_cl (pos :: r) (σ 7) = pkv_cl r (σ 7).tail := by
          simp only [pkv_cl, isPos, hY]; rfl
        exact (ExecLe.loop_norm hb ih).cast (by rw [e, List.length_cons]) (by simp; omega)
    · have hc : ExecLe (pkv_act (.pop 7 .skip .skip .skip)
          (.pop 7 (.halt false) (.halt false) .skip) (.pop 7 .skip .skip .skip) s)
          (update σ 3 rest) (.norm σ') 2 := by
        have := pkv_ex_popY (update σ 3 rest)
        rw [e3] at this
        cases s <;> first | exact absurd rfl hs | exact absurd rfl hp | exact this
      have hn : isPos s = false := by cases s <;> simp_all [isPos]
      have hb := pkv_ex_sym hs (by simp [h]; exact hrest) hc
      exact (ExecLe.loop_norm hb ih).cast (by simp [pkv_cl, hn]) (by simp; omega)

/-! ## Peek, final test, counters -/

/-- Final test: no value demand left. -/
def pkv_fin : Cmd := .pop 5 (.halt true) (.halt false) (.halt false)

/-- At the end of the input run `pkv_fin`, otherwise do nothing. -/
def pkv_pk : Cmd := .pop 3 pkv_fin (.push 3 false) (.push 3 true)

theorem pkv_ex_fin (σ : ℕ → Str) (k : ℕ) (h : σ 5 = List.replicate k true) :
    ExecLe pkv_fin σ (.halt (decide (k = 0))) 2 := by
  rcases k with _ | k
  · exact (ExecLe.pop_nil h (ExecLe.halt true _)).cast (by simp) le_rfl
  · exact (ExecLe.pop_cons (b := true) (s := List.replicate k true) (by simp [h, List.replicate_succ])
      (ExecLe.halt false _)).cast (by simp) le_rfl

theorem pkv_ex_pkN (σ : ℕ → Str) (k : ℕ) (h3 : σ 3 = []) (h : σ 5 = List.replicate k true) :
    ExecLe pkv_pk σ (.halt (decide (k = 0))) 3 :=
  ExecLe.pop_nil h3 (pkv_ex_fin σ k h)

theorem pkv_ex_pkC (σ : ℕ → Str) (h3 : σ 3 ≠ []) : ExecLe pkv_pk σ (.norm σ) 2 := by
  obtain ⟨x, s, hx⟩ := List.exists_cons_of_ne_nil h3
  refine ExecLe.pop_cons hx ?_
  have e : update (update σ 3 s) 3 (x :: update σ 3 s 3) = σ := by
    rw [update_idem, update_self, ← hx, update_eq_self]
  cases x
  · exact (ExecLe.push 3 false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push 3 true _).cast (by rw [e]) le_rfl

/-- Subtract the unary stack `a` from the unary stack `k` (`e`: what to do when `k` is empty). -/
def pkv_dec (a k : ℕ) (e : Cmd) : Cmd :=
  .loop (.pop a .brk (.pop k e .skip .skip) (.pop k e .skip .skip))

theorem pkv_ex_decS {a k : ℕ} (hak : a ≠ k) : ∀ (s b : ℕ) (σ : ℕ → Str),
    σ a = List.replicate s true → σ k = List.replicate b true →
    ExecLe (pkv_dec a k (.halt false)) σ
      (if s ≤ b then .norm (update (update σ a []) k (List.replicate (b - s) true))
        else .halt false) (3 * s + 2)
  | 0, b, σ, ha, hk => (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.brk _))).cast
      (by simp only [Nat.zero_le, if_true, Nat.sub_zero]; congr 1; funext j
          simp only [update_apply]; split_ifs <;> simp_all) (by omega)
  | s + 1, 0, σ, ha, hk => (ExecLe.loop_halt (ExecLe.pop_same (b := true) (s := List.replicate s true)
      (by simp [ha, List.replicate_succ]) (ExecLe.pop_nil (by simp [update_of_ne (Ne.symm hak), hk])
      (ExecLe.halt false _)))).cast (by simp) (by omega)
  | s + 1, b + 1, σ, ha, hk => by
    set σ' := update (update σ a (List.replicate s true)) k (List.replicate b true)
    have ih := pkv_ex_decS hak s b σ' (by simp [σ', hak]) (by simp [σ'])
    have h1 : ExecLe (.pop a .brk (.pop k (.halt false) .skip .skip) (.pop k (.halt false) .skip .skip))
        σ (.norm σ') 3 :=
      ExecLe.pop_same (b := true) (s := List.replicate s true) (by simp [ha, List.replicate_succ])
        (ExecLe.pop_same (b := true) (s := List.replicate b true)
          (by simp [update_of_ne (Ne.symm hak), hk, List.replicate_succ]) (ExecLe.skip _))
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by omega)
    simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
    split_ifs
    · congr 1; funext j; simp only [σ', update_apply]; split_ifs <;> simp_all
    · rfl

theorem pkv_ex_decN {a k : ℕ} (hak : a ≠ k) : ∀ (s b : ℕ) (σ : ℕ → Str),
    σ a = List.replicate s true → σ k = List.replicate b true →
    ExecLe (pkv_dec a k .skip) σ
      (.norm (update (update σ a []) k (List.replicate (b - s) true))) (3 * s + 2)
  | 0, b, σ, ha, hk => (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.brk _))).cast
      (by simp only [Nat.sub_zero]; congr 1; funext j
          simp only [update_apply]; split_ifs <;> simp_all) (by omega)
  | s + 1, b, σ, ha, hk => by
    set σ' := update (update σ a (List.replicate s true)) k (List.replicate (b - 1) true)
    have ih := pkv_ex_decN hak s (b - 1) σ' (by simp [σ', hak]) (by simp [σ'])
    have h1 : ExecLe (.pop a .brk (.pop k .skip .skip .skip) (.pop k .skip .skip .skip))
        σ (.norm σ') 3 := by
      refine ExecLe.pop_same (b := true) (s := List.replicate s true) (by simp [ha, List.replicate_succ]) ?_
      rcases b with _ | b
      · exact (ExecLe.pop_nil (by simp [update_of_ne (Ne.symm hak), hk]) (ExecLe.skip _)).cast
          (by congr 1; funext j; simp only [σ', update_apply]; split_ifs <;> simp_all) le_rfl
      · exact (ExecLe.pop_same (b := true) (s := List.replicate b true)
          (by simp [update_of_ne (Ne.symm hak), hk, List.replicate_succ]) (ExecLe.skip _)).cast
          (by simp [σ']) (by omega)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by omega)
    congr 1
    rw [show b - 1 - s = b - (s + 1) by omega]
    funext j; simp only [σ', update_apply]; split_ifs <;> simp_all

/-! ## Layout versions -/

section Lay

variable {R Q Dn Y : Str} {b k s v : ℕ}

@[simp] theorem pkv_s0 : pkv_st R Q Dn Y b k s v 0 = R := rfl
@[simp] theorem pkv_s3 : pkv_st R Q Dn Y b k s v 3 = Q := rfl
@[simp] theorem pkv_s4 : pkv_st R Q Dn Y b k s v 4 = List.replicate b true := rfl
@[simp] theorem pkv_s5 : pkv_st R Q Dn Y b k s v 5 = List.replicate k true := rfl
@[simp] theorem pkv_s6 : pkv_st R Q Dn Y b k s v 6 = Dn := rfl
@[simp] theorem pkv_s7 : pkv_st R Q Dn Y b k s v 7 = Y := rfl
@[simp] theorem pkv_s8 : pkv_st R Q Dn Y b k s v 8 = [] := rfl
@[simp] theorem pkv_s10 : pkv_st R Q Dn Y b k s v 10 = List.replicate s true := rfl
@[simp] theorem pkv_s11 : pkv_st R Q Dn Y b k s v 11 = List.replicate v true := rfl

theorem pkv_u0 (R' : Str) : update (pkv_st R Q Dn Y b k s v) 0 R' = pkv_st R' Q Dn Y b k s v := by
  pkx
theorem pkv_u3 (Q' : Str) : update (pkv_st R Q Dn Y b k s v) 3 Q' = pkv_st R Q' Dn Y b k s v := by
  pkx
theorem pkv_u4 (b' : ℕ) : update (pkv_st R Q Dn Y b k s v) 4 (List.replicate b' true) =
    pkv_st R Q Dn Y b' k s v := by pkx
theorem pkv_u5 (k' : ℕ) : update (pkv_st R Q Dn Y b k s v) 5 (List.replicate k' true) =
    pkv_st R Q Dn Y b k' s v := by pkx
theorem pkv_u6 (D' : Str) : update (pkv_st R Q Dn Y b k s v) 6 D' = pkv_st R Q D' Y b k s v := by
  pkx
theorem pkv_u7 (Y' : Str) : update (pkv_st R Q Dn Y b k s v) 7 Y' = pkv_st R Q Dn Y' b k s v := by
  pkx
theorem pkv_u8 : update (pkv_st R Q Dn Y b k s v) 8 [] = pkv_st R Q Dn Y b k s v := by
  pkx
theorem pkv_u10 (s' : ℕ) : update (pkv_st R Q Dn Y b k s v) 10 (List.replicate s' true) =
    pkv_st R Q Dn Y b k s' v := by pkx
theorem pkv_u11 (v' : ℕ) : update (pkv_st R Q Dn Y b k s v) 11 (List.replicate v' true) =
    pkv_st R Q Dn Y b k s v' := by pkx

macro "pkr" : tactic =>
  `(tactic| simp only [pkv_u3, pkv_s4, pkv_s5, pkv_s10, pkv_s11, List.replicate_zero,
    List.append_nil, pkv_u4, pkv_u5, pkv_u10, pkv_u11])

theorem pkv_e3 {r : List SatSym} {L : List (List SatSym)} :
    pkv_st R (enc (r :: L)) Dn Y b k s v 3 = r.flatMap ic ++ false :: false :: enc L := by
  rw [pkv_s3, enc_cons]

theorem pkv_push6 (c : Bool) : ExecLe (.push 6 c) (pkv_st R Q Dn Y b k s v)
    (.norm (pkv_st R Q (c :: Dn) Y b k s v)) 1 :=
  (ExecLe.push 6 c _).cast (by rw [pkv_s6, pkv_u6]) le_rfl

theorem pkv_cn4 {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe (pkv_cnR 4) (pkv_st R (enc (r :: L)) Dn Y 0 k s v)
      (.norm (pkv_st R (enc L) Dn Y r.length k s v)) (3 * r.length + 3) :=
  (pkv_ex_cnR (by decide) r _ (enc L) hr pkv_e3).cast (by pkr) le_rfl

theorem pkv_cn5 {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe (pkv_cnR 5) (pkv_st R (enc (r :: L)) Dn Y b 0 s v)
      (.norm (pkv_st R (enc L) Dn Y b r.length s v)) (3 * r.length + 3) :=
  (pkv_ex_cnR (by decide) r _ (enc L) hr pkv_e3).cast (by pkr) le_rfl

theorem pkv_cn10 {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe (pkv_cnR 10) (pkv_st R (enc (r :: L)) Dn Y b k 0 v)
      (.norm (pkv_st R (enc L) Dn Y b k r.length v)) (3 * r.length + 3) :=
  (pkv_ex_cnR (by decide) r _ (enc L) hr pkv_e3).cast (by pkr) le_rfl

theorem pkv_cn11 {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe (pkv_cnR 11) (pkv_st R (enc (r :: L)) Dn Y b k s 0)
      (.norm (pkv_st R (enc L) Dn Y b k s r.length)) (3 * r.length + 3) :=
  (pkv_ex_cnR (by decide) r _ (enc L) hr pkv_e3).cast (by pkr) le_rfl

theorem pkv_sk {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe pkv_skR (pkv_st R (enc (r :: L)) Dn Y b k s v)
      (.norm (pkv_st R (enc L) Dn Y b k s v)) (3 * r.length + 3) :=
  (pkv_ex_skR r _ (enc L) hr pkv_e3).cast (by rw [pkv_u3]) le_rfl

theorem pkv_clS {r : List SatSym} {L : List (List SatSym)} (hr : sep ∉ r) :
    ExecLe pkv_clR (pkv_st R (enc (r :: L)) Dn Y b k s v)
      (if pkv_cl r Y then .norm (pkv_st R (enc L) Dn (Y.drop r.length) b k s v) else .halt false)
      (4 * r.length + 3) := by
  have h := pkv_ex_clR r (pkv_st R (enc (r :: L)) Dn Y b k s v) (enc L) hr pkv_e3
  rw [pkv_s7, pkv_u3, pkv_u7] at h
  exact h

theorem pkv_pkC' {L : List (List SatSym)} {r : List SatSym} :
    ExecLe pkv_pk (pkv_st R (enc (r :: L)) Dn Y b k s v)
      (.norm (pkv_st R (enc (r :: L)) Dn Y b k s v)) 2 :=
  pkv_ex_pkC _ (by rw [pkv_e3]; simp)

theorem pkv_pkN' : ExecLe pkv_pk (pkv_st R (enc []) Dn Y b k s v) (.halt (decide (k = 0))) 3 :=
  pkv_ex_pkN _ k rfl rfl

/-- Build the column bits: `Y := Dn.reverse ++ R`. -/
def pkv_bY : Cmd := .seq (copyVia 0 7 8) (.seq (moveTwo 6 7 8) (move 8 6))

theorem pkv_ex_bY : ExecLe pkv_bY (pkv_st R Q Dn [] b k s v)
    (.norm (pkv_st R Q Dn (Dn.reverse ++ R) b k s v)) (5 * R.length + 5 * Dn.length + 8) := by
  have h1 := exec_copyVia (a := 0) (b := 7) (t := 8) (by decide) (by decide) (by decide)
    (pkv_st R Q Dn [] b k s v) rfl
  rw [pkv_s0, pkv_s7, List.append_nil, pkv_u7] at h1
  have h2 := exec_moveTwo (s := 6) (a := 7) (b := 8) (by decide) (by decide) (by decide) Dn
    (pkv_st R Q Dn R b k s v) rfl
  rw [pkv_s7, pkv_s8, List.append_nil, pkv_u6, pkv_u7] at h2
  have h3 := exec_move (a := 8) (b := 6) (by decide) Dn.reverse
    (update (pkv_st R Q [] (Dn.reverse ++ R) b k s v) 8 Dn.reverse) (by rw [update_self])
  rw [update_idem, pkv_u8, update_of_ne (by decide), pkv_s6, List.reverse_reverse,
    List.append_nil, pkv_u6] at h3
  refine ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm (ExecLe.of h3))).cast rfl ?_
  simp only [List.length_reverse]; omega

/-- Commit the current item: clear `Y`, subtract its size from the budget (halt `false` when
it does not fit) and its value from the demand. -/
def pkv_cm : Cmd := .seq (drain 7) (.seq (pkv_dec 10 4 (.halt false)) (pkv_dec 11 5 .skip))

theorem pkv_ex_cm : ExecLe pkv_cm (pkv_st R Q Dn Y b k s v)
    (if s ≤ b then .norm (pkv_st R Q Dn [] (b - s) (k - v) 0 0) else .halt false)
    (2 * Y.length + 3 * s + 3 * v + 6) := by
  have h1 := exec_drain 7 Y (pkv_st R Q Dn Y b k s v) rfl
  rw [pkv_u7] at h1
  have h2 := pkv_ex_decS (a := 10) (k := 4) (by decide) s b (pkv_st R Q Dn [] b k s v) rfl rfl
  by_cases hs : s ≤ b
  · rw [if_pos hs] at h2 ⊢
    rw [← List.replicate_zero, pkv_u10, pkv_u4] at h2
    have h3 := pkv_ex_decN (a := 11) (k := 5) (by decide) v k (pkv_st R Q Dn [] (b - s) k 0 v)
      rfl rfl
    rw [← List.replicate_zero, pkv_u11, pkv_u5] at h3
    exact ((ExecLe.of h1).seq_norm (h2.seq_norm h3)).cast rfl (by omega)
  · rw [if_neg hs] at h2 ⊢
    exact ((ExecLe.of h1).seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

end Lay

end Pnp.Karp.POKnap
