import Pnp.Karp.DomaticProgA
import Pnp.Karp.CliqueProg

/-!
# The DOMATIC NUMBER reduction program, part 2: rows

Layout `st2` of `Pnp/Karp/CliqueGen.lean` (stack `1`: output, `2`: the code `W` of `trunc x`,
`3`: the rows still to be read, `4`: scan copy, registers `j ≥ 5`).  Registers of the main phase:
`5`: `m`, `6`: `i` (row vertex), `8`: `j` (column), `10`: column countdown, `11`: temporary,
`12`/`13`, `14`/`15`: countdowns and flags of `u = i` and `u = j`.

* `dmp_rep r c`: run `c` once per mark of register `r` (`dmp_ex_rep`: with a varying state);
* `dmp_zl L`: print `zero^m ++ L` (`dmp_ex_zl`), the non-edge row is `dmp_zl [pos, pos, pos, sep]`;
* `dmp_eRowC`: print the edge row `dmp_eRow (m + 3) i j` (`dmp_ex_eRowC`).
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Repetition -/

/-- Run `c` once per mark of register `r` (consuming the marks). -/
def dmp_rep (r : ℕ) (c : Cmd) : Cmd := .loop (.pop r .brk c c)

theorem dmp_ex_rep {r : ℕ} (hr : 5 ≤ r) (c : Cmd) (W : Str) (Of Qf : ℕ → Str)
    (Ef : ℕ → List SatSym) (vf : ℕ → ℕ → ℕ) (T n : ℕ)
    (h : ∀ k < n, ExecLe c (st2 W (Of k) (Qf k) (rv (Ef k)) (update (vf k) r (n - 1 - k)))
      (.norm (st2 W (Of (k + 1)) (Qf (k + 1)) (rv (Ef (k + 1))) (update (vf (k + 1)) r (n - 1 - k))))
      T) :
    ExecLe (dmp_rep r c) (st2 W (Of 0) (Qf 0) (rv (Ef 0)) (update (vf 0) r n))
      (.norm (st2 W (Of n) (Qf n) (rv (Ef n)) (update (vf n) r 0))) (n * (T + 1) + 2) := by
  have := ExecLe.loop_iter (c := .pop r .brk c c) (T := T + 1) (T' := 2)
    (r := .norm (st2 W (Of n) (Qf n) (rv (Ef n)) (update (vf n) r 0))) n
    (fun k => st2 W (Of k) (Qf k) (rv (Ef k)) (update (vf k) r (n - k)))
    (fun k hk => by
      refine ExecLe.pop_same (b := true) (s := List.replicate (n - 1 - k) true) ?_ ?_
      · rw [st2_reg hr, update_self, show n - k = n - 1 - k + 1 by omega, List.replicate_succ]
      · rw [upd2_reg hr, update_idem, show n - (k + 1) = n - 1 - k by omega]
        exact h k hk)
    (by
      rw [Nat.sub_self]
      exact ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg hr]; simp) (ExecLe.brk _)))
  simp only [Nat.sub_zero] at this
  exact this

/-- The constant-body form. -/
theorem dmp_ex_repc {r : ℕ} (hr : 5 ≤ r) (c : Cmd) (W O Q : Str) (F : List SatSym)
    (v : ℕ → ℕ) (T : ℕ)
    (hc : ∀ (E : List SatSym) (m : ℕ), ExecLe c (st2 W O Q (rv E) (update v r m))
      (.norm (st2 W O Q (rv (E ++ F)) (update v r m))) T) (n : ℕ) (E : List SatSym) :
    ExecLe (dmp_rep r c) (st2 W O Q (rv E) (update v r n))
      (.norm (st2 W O Q (rv (E ++ (List.replicate n F).flatten)) (update v r 0)))
      (n * (T + 1) + 2) := by
  have := dmp_ex_rep hr c W (fun _ => O) (fun _ => Q) (fun k => E ++ (List.replicate k F).flatten)
    (fun _ => v) T n (fun k _ => (hc _ _).cast (by
      rw [List.replicate_succ', List.flatten_append]; simp [List.append_assoc]) le_rfl)
  simpa using this

/-! ## Zero lines -/

/-- Print `zero^m ++ L` (`m` in register `5`). -/
def dmp_zl (L : List SatSym) : Cmd :=
  .seq (copyVia 5 10 11) (.seq (dmp_rep 10 (emL [zero])) (emL L))

theorem dmp_ex_zl (L : List SatSym) (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ)
    (h10 : v 10 = 0) (h11 : v 11 = 0) :
    ExecLe (dmp_zl L) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate (v 5) zero ++ L))) v))
      (9 * v 5 + 2 * L.length + 10) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 10) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h10, Nat.zero_add] at q1
  have q2 := dmp_ex_repc (r := 10) (by norm_num) (emL [zero]) W O Q [zero] v 3
    (fun E m => (ex_emL [zero] E _).cast rfl (by simp)) (v 5) E
  have hv : update v 10 0 = v := by rw [← h10]; exact update_eq_self _ _
  rw [hv] at q2
  have q3 := ex_emL (W := W) (O := O) (Q := Q) L (E ++ (List.replicate (v 5) [zero]).flatten) v
  refine (q1.seq_norm (q2.seq_norm q3)).cast ?_ (by omega)
  rw [dmp_flat1, List.append_assoc]
where
  dmp_flat1 : (List.replicate (v 5) [zero]).flatten = List.replicate (v 5) zero := by
    simp

/-- The non-edge row. -/
def dmp_nRowC : Cmd := dmp_zl [pos, pos, pos, sep]

theorem dmp_ex_nRowC (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (h10 : v 10 = 0)
    (h11 : v 11 = 0) :
    ExecLe dmp_nRowC (st2 W O Q (rv E) v) (.norm (st2 W O Q (rv (E ++ dmp_nRow (v 5))) v))
      (9 * v 5 + 18) :=
  (dmp_ex_zl _ W O Q E v h10 h11).cast rfl (by simp)

/-! ## Edge rows -/

/-- Print `pos` if one of the flags `13`, `15` is set (clearing both), else `zero`. -/
def dmp_emit : Cmd :=
  .pop 13 (.pop 15 (emL [zero]) (emL [pos]) (emL [pos]))
    (.pop 15 (emL [pos]) (emL [pos]) (emL [pos])) (.pop 15 (emL [pos]) (emL [pos]) (emL [pos]))

theorem dmp_ex_emit (a b : Bool) (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (s : SatSym)
    (hs : s = if a || b then pos else zero)
    (h13 : v 13 = if a then 1 else 0) (h15 : v 15 = if b then 1 else 0) :
    ExecLe dmp_emit (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ [s])) (update (update v 13 0) 15 0))) 5 := by
  have e0 : ∀ (v' : ℕ → ℕ) (k : ℕ), 5 ≤ k → v' k = 0 → st2 W O Q (rv E) v' k = [] := by
    intro v' k hk h; rw [st2_reg hk, h]; rfl
  have e1 : ∀ (v' : ℕ → ℕ) (k : ℕ), 5 ≤ k → v' k = 1 → st2 W O Q (rv E) v' k = [true] := by
    intro v' k hk h; rw [st2_reg hk, h]; rfl
  have u0 : ∀ (v' : ℕ → ℕ) (k : ℕ), 5 ≤ k → update (st2 W O Q (rv E) v') k [] =
      st2 W O Q (rv E) (update v' k 0) := fun v' k hk => upd2_reg (W := W) hk 0
  have ev : ∀ v' : ℕ → ℕ, v' 13 = 0 → v' 15 = 0 → v' = update (update v' 13 0) 15 0 := by
    intro v' a b; funext t; simp only [update_apply]; split_ifs <;> simp_all
  cases a <;> cases b <;> simp at hs h13 h15 <;> subst hs
  · exact (ExecLe.pop_nil (e0 v 13 (by norm_num) h13) (ExecLe.pop_nil (e0 v 15 (by norm_num) h15)
      (ex_emL [zero] E v))).cast (by rw [← ev v h13 h15]) (by norm_num)
  · have q : ExecLe (if true then emL [pos] else emL [pos]) (update (st2 W O Q (rv E) v) 15 [])
        (.norm (st2 W O Q (rv (E ++ [pos])) (update v 15 0))) 3 := by
      rw [if_pos rfl, u0 v 15 (by norm_num)]; exact ex_emL [pos] E _
    exact (ExecLe.pop_nil (e0 v 13 (by norm_num) h13) (ExecLe.pop_cons (e1 v 15 (by norm_num) h15)
      q)).cast (by rw [← h13, update_eq_self]) (by norm_num)
  · have q : ExecLe (.pop 15 (emL [pos]) (emL [pos]) (emL [pos])) (st2 W O Q (rv E) (update v 13 0))
        (.norm (st2 W O Q (rv (E ++ [pos])) (update (update v 13 0) 15 0))) 4 :=
      (ExecLe.pop_nil (e0 _ 15 (by norm_num) (by simp [h15])) (ex_emL [pos] E _)).cast
        (by congr 2; funext t; simp only [update_apply]; split_ifs <;> simp_all) (by norm_num)
    have q' : ExecLe (if true then (.pop 15 (emL [pos]) (emL [pos]) (emL [pos])) else
        (.pop 15 (emL [pos]) (emL [pos]) (emL [pos]))) (update (st2 W O Q (rv E) v) 13 [])
        (.norm (st2 W O Q (rv (E ++ [pos])) (update (update v 13 0) 15 0))) 4 := by
      rw [if_pos rfl, u0 v 13 (by norm_num)]; exact q
    exact (ExecLe.pop_cons (e1 v 13 (by norm_num) h13) q').cast rfl (by norm_num)
  · have q : ExecLe (.pop 15 (emL [pos]) (emL [pos]) (emL [pos])) (st2 W O Q (rv E) (update v 13 0))
        (.norm (st2 W O Q (rv (E ++ [pos])) (update (update v 13 0) 15 0))) 4 := by
      have q0 : ExecLe (if true then emL [pos] else emL [pos])
          (update (st2 W O Q (rv E) (update v 13 0)) 15 [])
          (.norm (st2 W O Q (rv (E ++ [pos])) (update (update v 13 0) 15 0))) 3 := by
        rw [if_pos rfl, u0 _ 15 (by norm_num)]; exact ex_emL [pos] E _
      exact (ExecLe.pop_cons (e1 _ 15 (by norm_num) (by simp [h15])) q0).cast rfl (by norm_num)
    have q' : ExecLe (if true then (.pop 15 (emL [pos]) (emL [pos]) (emL [pos])) else
        (.pop 15 (emL [pos]) (emL [pos]) (emL [pos]))) (update (st2 W O Q (rv E) v) 13 [])
        (.norm (st2 W O Q (rv (E ++ [pos])) (update (update v 13 0) 15 0))) 4 := by
      rw [if_pos rfl, u0 v 13 (by norm_num)]; exact q
    exact (ExecLe.pop_cons (e1 v 13 (by norm_num) h13) q').cast rfl (by norm_num)

/-- One column of an edge row. -/
def dmp_eStep : Cmd := .seq (adv 12 13) (.seq (adv 14 15) dmp_emit)

theorem dmp_ex_eStep (i j k : ℕ) (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ)
    (h12 : v 12 = i + 1 - k) (h13 : v 13 = 0) (h14 : v 14 = j + 1 - k) (h15 : v 15 = 0) :
    ExecLe dmp_eStep (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ [dmp_es i j k]))
        (update (update v 12 (i + 1 - (k + 1))) 14 (j + 1 - (k + 1))))) 25 := by
  have q1 := ex_adv (C := 12) (F := 13) (by norm_num) (by norm_num) (by decide) W O Q (rv E) v
    (by omega)
  set v1 := update (update v 13 (if v 12 = 1 then 1 else 0)) 12 (v 12 - 1)
  have q2 := ex_adv (C := 14) (F := 15) (by norm_num) (by norm_num) (by decide) W O Q (rv E) v1
    (by simp [v1, h15])
  set v2 := update (update v1 15 (if v1 14 = 1 then 1 else 0)) 14 (v1 14 - 1)
  have q3 := dmp_ex_emit (decide (i + 1 - k = 1)) (decide (j + 1 - k = 1)) W O Q E v2
    (dmp_es i j k) (by
      unfold dmp_es
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj] <;> omega)
    (by simp [v2, v1, h12]) (by simp [v2, v1, h14])
  refine (q1.seq_norm (q2.seq_norm q3)).cast ?_ (by norm_num)
  congr 2
  · funext t
    simp only [v2, v1, update_apply, h12, h14]
    split_ifs <;> first | omega | simp_all

/-- Print the edge row of `(i, j)` (`i` in register `6`, `j` in register `8`). -/
def dmp_eRowC : Cmd :=
  .seq (copyVia 6 12 11) (.seq (.push 12 true) (.seq (copyVia 8 14 11) (.seq (.push 14 true)
    (.seq (copyVia 5 10 11) (.seq (.push 10 true) (.seq (.push 10 true) (.seq (.push 10 true)
    (.seq (dmp_rep 10 dmp_eStep) (emL [sep])))))))))

theorem dmp_ex_eRowC (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (hi : v 6 ≤ v 5)
    (hj : v 8 ≤ v 5) (h10 : v 10 = 0) (h11 : v 11 = 0) (h12 : v 12 = 0) (h13 : v 13 = 0)
    (h14 : v 14 = 0) (h15 : v 15 = 0) :
    ExecLe dmp_eRowC (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ dmp_eRow (v 5 + 3) (v 6) (v 8))) v)) (50 * v 5 + 150) := by
  set m := v 5
  set i := v 6
  set j := v 8
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 6) (b := 12) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h12, Nat.zero_add] at q1
  have q2 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 12) (by norm_num) (rv E) (update v 12 i)
  set v2 := update (update v 12 i) 12 (update v 12 i 12 + 1)
  have q3 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 8) (b := 14) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v2 (by simp [v2, h11])
  have e3 : v2 14 + v2 8 = j := by simp [v2, h14, j]
  rw [e3] at q3
  have q4 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 14) (by norm_num) (rv E) (update v2 14 j)
  set v4 := update (update v2 14 j) 14 (update v2 14 j 14 + 1)
  have q5 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 10) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v4 (by simp [v4, v2, h11])
  have e5 : v4 10 + v4 5 = m := by simp [v4, v2, h10, m]
  rw [e5] at q5
  have q6 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 10) (by norm_num) (rv E) (update v4 10 m)
  have q7 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 10) (by norm_num) (rv E)
    (update (update v4 10 m) 10 (update v4 10 m 10 + 1))
  have q8 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 10) (by norm_num) (rv E)
    (update (update (update v4 10 m) 10 (update v4 10 m 10 + 1)) 10
      ((update (update v4 10 m) 10 (update v4 10 m 10 + 1)) 10 + 1))
  set v8 := update (update (update (update v4 10 m) 10 (update v4 10 m 10 + 1)) 10
      ((update (update v4 10 m) 10 (update v4 10 m 10 + 1)) 10 + 1)) 10
      ((update (update (update v4 10 m) 10 (update v4 10 m 10 + 1)) 10
      ((update (update v4 10 m) 10 (update v4 10 m 10 + 1)) 10 + 1)) 10 + 1)
  have e8 : v8 = update (update (update v 12 (i + 1)) 14 (j + 1)) 10 (m + 3) := by
    funext t; simp only [v8, v4, v2, update_apply]; split_ifs <;> omega
  rw [e8] at q8
  have q9 := dmp_ex_rep (r := 10) (by norm_num) dmp_eStep W (fun _ => O) (fun _ => Q)
    (fun k => E ++ (List.range k).map (dmp_es i j))
    (fun k => update (update v 12 (i + 1 - k)) 14 (j + 1 - k)) 25 (m + 3)
    (fun k _ => by
      refine (dmp_ex_eStep i j k W O Q _ _ (by simp) (by simp [h13]) (by simp) (by simp [h15])).cast
        ?_ le_rfl
      congr 2
      · rw [List.range_succ, List.map_append, List.append_assoc]; rfl
      · funext t; simp only [update_apply]; split_ifs <;> omega)
  have e9 : update (update (update v 12 (i + 1 - (m + 3))) 14 (j + 1 - (m + 3))) 10 0 = v := by
    funext t; simp only [update_apply]; split_ifs <;> simp_all <;> omega
  rw [e9] at q9
  simp only [List.range_zero, List.map_nil, List.append_nil, Nat.sub_zero] at q9
  have q10 := ex_emL (W := W) (O := O) (Q := Q) [sep] (E ++ (List.range (m + 3)).map (dmp_es i j)) v
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm (q7.seq_norm
    (q8.seq_norm (q9.seq_norm q10))))))))).cast ?_ ?_
  · simp [dmp_eRow, List.append_assoc]
  · simp only [List.length_singleton]
    have : v2 8 = j := by simp [v2, j]
    rw [this]
    nlinarith

end Pnp.Karp.Domatic
