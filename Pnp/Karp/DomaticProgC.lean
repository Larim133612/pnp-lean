import Pnp.Karp.DomaticProgB

/-!
# The DOMATIC NUMBER reduction program, part 3: the bound `m`, the clique rows, the tail

* `dmp_mxC`: scan a copy of `W` (stack `4`) and leave `m = dmM R` in register `5`
  (`dmp_ex_mxC`).  Register `5` holds the running maximum `a`, register `6` the deficit `a - c`
  of the current row length `c`, register `7` the number of rows; a symbol "bumps" (`dmp_bump`:
  decrement `6`, or increment `5` if `6` is empty), a `sep` counts the row and resets `6 := 5`;
  finally `7` bumps more.
* `dmp_clqC`: the clique rows `dmp_clq (m + 3)` (`dmp_ex_clqC`);
* `dmp_tailC`: the pair rows of the triangle vertices `dmp_tail m` (`dmp_ex_tailC`).
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Pushes -/

/-- Push `n` marks onto register `r`. -/
def dmp_pushN (r : ℕ) : ℕ → Cmd
  | 0 => .skip
  | n + 1 => .seq (.push r true) (dmp_pushN r n)

theorem dmp_ex_pushN {r : ℕ} (hr : 5 ≤ r) (W O Q o : Str) :
    ∀ (n : ℕ) (v : ℕ → ℕ), ExecLe (dmp_pushN r n) (st2 W O Q o v)
      (.norm (st2 W O Q o (update v r (v r + n)))) (2 * n + 1)
  | 0, v => (ExecLe.skip _).cast (by simp) le_rfl
  | n + 1, v => by
    have q1 := ex_push_reg (W := W) (O := O) (Q := Q) hr o v
    have q2 := dmp_ex_pushN hr W O Q o n (update v r (v r + 1))
    refine (q1.seq_norm q2).cast ?_ (by omega)
    simp only [update_self, update_idem]
    congr 3; omega

/-! ## The bound `m` -/

/-- Bump: decrement register `6`, or increment register `5` if `6` is empty. -/
def dmp_bump : Cmd := .pop 6 (.push 5 true) .skip .skip

theorem dmp_ex_bump (W O Q o : Str) (v : ℕ → ℕ) :
    ExecLe dmp_bump (st2 W O Q o v)
      (.norm (st2 W O Q o (update (update v 5 (v 5 + (1 - v 6))) 6 (v 6 - 1)))) 2 := by
  rcases h : v 6 with _ | d
  · refine (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h]; rfl)
      (ex_push_reg (W := W) (O := O) (Q := Q) (r := 5) (by norm_num) o v)).cast ?_ le_rfl
    congr 2; funext t; simp only [update_apply]; split_ifs <;> simp_all
  · refine ExecLe.pop_same (b := true) (s := List.replicate d true)
      (by rw [st2_reg (by norm_num), h, List.replicate_succ]) ?_
    rw [upd2_reg (by norm_num)]
    refine (ExecLe.skip _).cast ?_ (by norm_num)
    congr 2; funext t; simp only [update_apply]; split_ifs <;> simp_all

/-- The scan branch. -/
def dmp_mxB : SatSym → Cmd
  | sep => .seq (.push 7 true) (.seq (drain 6) (copyVia 5 6 11))
  | _ => dmp_bump

/-- The scan loop. -/
def dmp_mxL : Cmd := .loop (disp 4 dmp_mxB)

theorem dmp_ex_mxSym (W O o : Str) (rest : List SatSym) (res : Res) :
    ∀ (r : List SatSym) (v : ℕ → ℕ) (T' : ℕ), sep ∉ r →
    ExecLe dmp_mxL (st2 W O ((sep :: rest).flatMap ic) o
      (update (update v 5 (v 5 + (r.length - v 6))) 6 (v 6 - r.length))) res T' →
    ExecLe dmp_mxL (st2 W O ((r ++ sep :: rest).flatMap ic) o v) res (T' + 4 * r.length)
  | [], v, T', _, h => by
    have e : update (update v 5 (v 5 + (([] : List SatSym).length - v 6))) 6
        (v 6 - ([] : List SatSym).length) = v := by
      funext t; simp only [update_apply, List.length_nil]; split_ifs <;> simp_all
    rw [e] at h
    exact h.cast rfl (by simp)
  | s :: r, v, T', hs, h => by
    have hs1 : s ≠ sep := fun e => hs (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => hs (List.mem_cons_of_mem _ e)
    set v1 := update (update v 5 (v 5 + (1 - v 6))) 6 (v 6 - 1)
    have hb : ExecLe (disp 4 dmp_mxB) (st2 W O ((s :: r ++ sep :: rest).flatMap ic) o v)
        (.norm (st2 W O ((r ++ sep :: rest).flatMap ic) o v1)) 4 := by
      refine ex_disp (s := s) (Q' := (r ++ sep :: rest).flatMap ic) (by simp) ?_
      rw [upd2_4]
      have e : dmp_mxB s = dmp_bump := by cases s <;> simp_all [dmp_mxB]
      rw [e]; exact dmp_ex_bump W O _ o v
    have ih := dmp_ex_mxSym W O o rest res r v1 T' hr (by
      have e : update (update v1 5 (v1 5 + (r.length - v1 6))) 6 (v1 6 - r.length) =
          update (update v 5 (v 5 + ((s :: r).length - v 6))) 6 (v 6 - (s :: r).length) := by
        funext t; simp only [v1, update_apply, List.length_cons]; split_ifs <;> omega
      rw [e]; exact h)
    exact (ExecLe.loop_norm hb ih).cast rfl (by simp; omega)

/-- The running maximum of the row lengths. -/
def dmp_fm (a : ℕ) (rows : List (List SatSym)) : ℕ := rows.foldl (fun acc r => max acc r.length) a

theorem dmp_fm_eq : ∀ (rows : List (List SatSym)) (a : ℕ),
    dmp_fm a rows = max a ((rows.map List.length).foldr max 0)
  | [], a => by simp [dmp_fm]
  | r :: rows, a => by
    have := dmp_fm_eq rows (max a r.length)
    simp only [dmp_fm, List.foldl_cons, List.map_cons, List.foldr_cons] at this ⊢
    rw [this]; omega

theorem dmp_foldr_eq : ∀ (l : List ℕ) (b : ℕ), l.foldr max b = max b (l.foldr max 0)
  | [], b => by simp
  | a :: l, b => by
    simp only [List.foldr_cons]
    rw [dmp_foldr_eq l b, dmp_foldr_eq l 0]; omega

theorem dmp_dmM_eq (R : List (List SatSym)) : dmM R = max (dmp_fm 0 R) R.length := by
  rw [dmM, dmp_foldr_eq, dmp_fm_eq]; omega

theorem dmp_ex_mxRows (W O o : Str) (B : ℕ) :
    ∀ (rows : List (List SatSym)) (v : ℕ → ℕ), (∀ r ∈ rows, sep ∉ r) →
    (∀ r ∈ rows, r.length ≤ B) → v 5 ≤ B → v 5 = v 6 → v 11 = 0 →
    ExecLe dmp_mxL (st2 W O ((rows.flatMap (· ++ [sep])).flatMap ic) o v)
      (.norm (st2 W O [] o (update (update (update v 5 (dmp_fm (v 5) rows)) 6
        (dmp_fm (v 5) rows)) 7 (v 7 + rows.length))))
      ((rows.flatMap (· ++ [sep])).length * (10 * B + 20) + 2)
  | [], v, _, _, _, h56, _ => (ex_disp_nil rfl).cast (by
      congr 2; funext t; simp only [update_apply, dmp_fm, List.foldl_nil]
      split_ifs <;> simp_all) (by simp)
  | r :: rows, v, hs, hl, hB, h56, h11 => by
    have hsr : sep ∉ r := hs r (List.mem_cons_self ..)
    have hlr : r.length ≤ B := hl r (List.mem_cons_self ..)
    set a := v 5
    set a' := max a r.length
    set rest := rows.flatMap (· ++ [sep])
    set v1 := update (update v 5 (v 5 + (r.length - v 6))) 6 (v 6 - r.length)
    have e15 : v1 5 = a' := by simp [v1, a', h56]; omega
    have e16 : v1 6 = a - r.length := by simp [v1, a, h56]
    -- the separator
    set v2 := update (update (update v1 7 (v1 7 + 1)) 6 0) 6 (0 + a')
    have hsep : ExecLe (disp 4 dmp_mxB) (st2 W O ((sep :: rest).flatMap ic) o v1)
        (.norm (st2 W O (rest.flatMap ic) o v2)) (7 * B + 12) := by
      refine (ex_disp (s := sep) (Q' := rest.flatMap ic) (by simp) ?_).cast rfl le_rfl
      rw [upd2_4]
      have q1 := ex_push_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 7) (by norm_num) o v1
      have q2 := ex_drain_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 6) (by norm_num) o
        (update v1 7 (v1 7 + 1))
      have q3 := ex_copy_reg (W := W) (O := O) (Q := rest.flatMap ic) (a := 5) (b := 6)
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) o
        (update (update v1 7 (v1 7 + 1)) 6 0) (by simp [v1, h11])
      refine (q1.seq_norm (q2.seq_norm q3)).cast ?_ ?_
      · congr 2; simp [v2, e15]
      · simp only [update_apply, e15, e16]; simp; omega
    have hv2 : v2 5 = a' ∧ v2 6 = a' ∧ v2 11 = 0 ∧ v2 7 = v 7 + 1 := by
      simp [v2, v1, h11, a']; omega
    have ih := dmp_ex_mxRows W O o B rows v2 (fun r h => hs r (List.mem_cons_of_mem _ h))
      (fun r h => hl r (List.mem_cons_of_mem _ h)) (by rw [hv2.1]; omega) (by rw [hv2.1, hv2.2.1])
      hv2.2.2.1
    have hl2 := ExecLe.loop_norm hsep ih
    have q := dmp_ex_mxSym W O o rest _ r v _ hsr hl2
    have ecode : (r :: rows).flatMap (· ++ [sep]) = r ++ sep :: rest := by simp [rest]
    rw [ecode]
    refine (q.cast ?_ ?_)
    · congr 2
      funext t
      simp only [update_apply, hv2.1, hv2.2.2.2]
      have hf : dmp_fm a' rows = dmp_fm a (r :: rows) := rfl
      rw [hf]
      simp only [v2, v1, update_apply, List.length_cons]
      split_ifs <;> first | omega | rfl
    · simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      nlinarith

/-- The register-`7` bumps: `5 := max 5 7`. -/
theorem dmp_ex_bumps (W O Q : Str) (E : List SatSym) (A N : ℕ) (v : ℕ → ℕ) :
    ExecLe (dmp_rep 7 dmp_bump) (st2 W O Q (rv E) (update (update (update v 5 A) 6 A) 7 N))
      (.norm (st2 W O Q (rv E) (update (update (update v 5 (A + (N - A))) 6 (A - N)) 7 0)))
      (N * 3 + 2) := by
  have := dmp_ex_rep (r := 7) (by norm_num) dmp_bump W (fun _ => O) (fun _ => Q) (fun _ => E)
    (fun k => update (update v 5 (A + (k - A))) 6 (A - k)) 2 N (fun k _ => by
      refine (dmp_ex_bump W O Q _ _).cast ?_ le_rfl
      congr 2; funext t; simp only [update_apply]; split_ifs <;> omega)
  simp only [Nat.sub_zero, Nat.zero_sub, Nat.add_zero] at this
  exact this.cast rfl (by omega)

theorem dmp_len_rows : ∀ (R : List (List SatSym)),
    R.length ≤ (R.flatMap (· ++ [sep])).length ∧
      ∀ r ∈ R, r.length ≤ (R.flatMap (· ++ [sep])).length
  | [] => by simp
  | r :: R => by
    have ih := dmp_len_rows R
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_singleton,
      List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, by omega, fun r' h => by have := ih.2 r' h; omega⟩

theorem dmp_foldr_le (c : ℕ) : ∀ (l : List ℕ) (b : ℕ), (∀ x ∈ l, x ≤ c) → b ≤ c →
    l.foldr max b ≤ c
  | [], b, _, hb => hb
  | a :: l, b, h, hb => by
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..))
      (dmp_foldr_le c l b (fun x hx => h x (List.mem_cons_of_mem _ hx)) hb)

theorem dmp_dmM_le (R : List (List SatSym)) : dmM R ≤ (R.flatMap (· ++ [sep])).length := by
  have h := dmp_len_rows R
  refine dmp_foldr_le _ _ _ (fun x hx => ?_) h.1
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact h.2 r hr

/-- Compute `m = dmM R` into register `5`. -/
def dmp_mxC : Cmd := .seq (copyVia 2 4 11) (.seq dmp_mxL (.seq (dmp_rep 7 dmp_bump) (drain 6)))

theorem dmp_ex_mxC (R : List (List SatSym)) (hR : ∀ r ∈ R, sep ∉ r) (E : List SatSym) :
    ExecLe dmp_mxC (st2 ((R.flatMap (· ++ [sep])).flatMap ic) [] [] (rv E) (fun _ => 0))
      (.norm (st2 ((R.flatMap (· ++ [sep])).flatMap ic) [] [] (rv E) (update (fun _ => 0) 5 (dmM R))))
      (10 * (R.flatMap (· ++ [sep])).length * (R.flatMap (· ++ [sep])).length +
        35 * (R.flatMap (· ++ [sep])).length + 10) := by
  set L := R.flatMap (· ++ [sep])
  set W := L.flatMap ic
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hl := dmp_len_rows R
  have q1 := ex_copyW (W := W) (O := []) (rv E) (fun _ => 0) rfl
  have q2 := dmp_ex_mxRows W [] (rv E) L.length R (fun _ => 0) hR hl.2 (by simp) rfl rfl
  simp only [Nat.zero_add] at q2
  set A := dmp_fm 0 R
  have q3 := dmp_ex_bumps W [] [] E A R.length (fun _ => 0)
  have q4 := ex_drain_reg (W := W) (O := []) (Q := []) (r := 6) (by norm_num) (rv E)
    (update (update (update (fun _ => 0) 5 (A + (R.length - A))) 6 (A - R.length)) 7 0)
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).cast ?_ ?_
  · congr 2; funext t
    rw [dmp_dmM_eq]
    simp only [update_apply]; split_ifs <;> omega
  · have hA : A ≤ L.length := by
      have h' : dmM R ≤ L.length := dmp_dmM_le R
      rw [dmp_dmM_eq] at h'; omega
    have h1 : R.length ≤ L.length := hl.1
    have e6 : (update (update (update (fun _ => 0) 5 (A + (R.length - A))) 6 (A - R.length)) 7 0)
        6 = A - R.length := by simp
    simp only [hW, e6]
    generalize hn : (R.flatMap (· ++ [sep])).length = n at *
    have : A - R.length ≤ n := by omega
    nlinarith

/-! ## The clique rows -/

/-- One clique row `pos^v sep` (`v` in register `6`, then incremented). -/
def dmp_clqB : Cmd :=
  .seq (copyVia 6 8 11) (.seq (dmp_rep 8 (emL [pos])) (.seq (emL [sep]) (.push 6 true)))

theorem dmp_ex_clqB (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (h8 : v 8 = 0) (h11 : v 11 = 0) :
    ExecLe dmp_clqB (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate (v 6) pos ++ [sep]))) (update v 6 (v 6 + 1))))
      (9 * v 6 + 10) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 6) (b := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h8, Nat.zero_add] at q1
  have q2 := dmp_ex_repc (r := 8) (by norm_num) (emL [pos]) W O Q [pos] v 3
    (fun E m => (ex_emL [pos] E _).cast rfl (by simp)) (v 6) E
  have hv : update v 8 0 = v := by rw [← h8]; exact update_eq_self _ _
  rw [hv] at q2
  have q3 := ex_emL (W := W) (O := O) (Q := Q) [sep] (E ++ (List.replicate (v 6) [pos]).flatten) v
  have q4 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 6) (by norm_num)
    (rv (E ++ (List.replicate (v 6) [pos]).flatten ++ [sep])) v
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).cast ?_ (by simp; omega)
  have e : (List.replicate (v 6) [pos]).flatten = List.replicate (v 6) pos := by simp
  rw [e, List.append_assoc]

/-- The clique rows `pos^v sep`, `v < m + 3`. -/
def dmp_clqC : Cmd :=
  .seq (copyVia 5 7 11) (.seq (dmp_pushN 7 3) (.seq (dmp_rep 7 dmp_clqB) (drain 6)))

theorem dmp_ex_clqC (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (B : ℕ) (hB : v 5 + 3 ≤ B)
    (h6 : v 6 = 0) (h7 : v 7 = 0) (h8 : v 8 = 0) (h11 : v 11 = 0) :
    ExecLe dmp_clqC (st2 W O Q (rv E) v) (.norm (st2 W O Q (rv (E ++ dmp_clq (v 5 + 3))) v))
      (20 * B * B) := by
  set m := v 5
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 7) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h7, Nat.zero_add] at q1
  have q2 := dmp_ex_pushN (r := 7) (by norm_num) W O Q (rv E) 3 (update v 7 m)
  simp only [update_self, update_idem] at q2
  have q3 := dmp_ex_rep (r := 7) (by norm_num) dmp_clqB W (fun _ => O) (fun _ => Q)
    (fun k => E ++ dmp_clq k) (fun k => update v 6 k) (9 * B + 10) (m + 3) (fun k hk => by
      refine (dmp_ex_clqB W O Q _ _ (by simp [h8]) (by simp [h11])).cast ?_ (by simp; omega)
      congr 2
      · simp [dmp_clq, List.range_succ, List.append_assoc]
      · funext t; simp only [update_apply]; split_ifs <;> omega)
  have e0 : update v 6 0 = v := by rw [← h6]; exact update_eq_self _ _
  simp only [e0, dmp_clq, List.range_zero, List.flatMap_nil, List.append_nil] at q3
  have q4 := ex_drain_reg (W := W) (O := O) (Q := Q) (r := 6) (by norm_num)
    (rv (E ++ dmp_clq (m + 3))) (update (update v 6 (m + 3)) 7 0)
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).cast ?_ ?_
  · congr 2; funext t; simp only [update_apply]; split_ifs <;> simp_all
  · have e6 : (update (update v 6 (m + 3)) 7 0) 6 = m + 3 := by simp
    have hm : m = v 5 := rfl
    rw [e6, ← hm]
    have := Nat.mul_le_mul_right (9 * B + 11) hB
    nlinarith

/-! ## The tail -/

/-- `m + k` non-edge rows. -/
def dmp_nRows (k : ℕ) : Cmd := .seq (copyVia 5 7 11) (.seq (dmp_pushN 7 k) (dmp_rep 7 dmp_nRowC))

theorem dmp_ex_nRows (k : ℕ) (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (B : ℕ)
    (hB : v 5 + k ≤ B) (h7 : v 7 = 0) (h10 : v 10 = 0) (h11 : v 11 = 0) :
    ExecLe (dmp_nRows k) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate (v 5 + k) (dmp_nRow (v 5))).flatten)) v))
      (B * (9 * B + 19) + 7 * B + 7) := by
  set m := v 5
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 7) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h7, Nat.zero_add] at q1
  have q2 := dmp_ex_pushN (r := 7) (by norm_num) W O Q (rv E) k (update v 7 m)
  simp only [update_self, update_idem] at q2
  have q3 := dmp_ex_repc (r := 7) (by norm_num) dmp_nRowC W O Q (dmp_nRow m) v (9 * m + 18)
    (fun E' n => (dmp_ex_nRowC W O Q E' _ (by simp [h10]) (by simp [h11])).cast (by simp [m])
      le_rfl) (m + k) E
  have e0 : update v 7 0 = v := by rw [← h7]; exact update_eq_self _ _
  rw [e0] at q3
  refine (q1.seq_norm (q2.seq_norm q3)).cast rfl ?_
  nlinarith

/-- The pair rows of the triangle vertices. -/
def dmp_tailC : Cmd :=
  .seq (dmp_nRows 1) (.seq (dmp_zl [pos, pos, zero, sep]) (.seq (dmp_zl [pos, zero, pos, sep])
    (.seq (dmp_nRows 2) (.seq (dmp_zl [zero, pos, pos, sep]) (dmp_nRows 3)))))

theorem dmp_ex_tailC (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ) (B : ℕ) (hB : v 5 + 3 ≤ B)
    (h7 : v 7 = 0) (h10 : v 10 = 0) (h11 : v 11 = 0) :
    ExecLe dmp_tailC (st2 W O Q (rv E) v) (.norm (st2 W O Q (rv (E ++ dmp_tail (v 5))) v))
      (40 * B * B + 120 * B + 100) := by
  have q1 := dmp_ex_nRows 1 W O Q E v B (by omega) h7 h10 h11
  set E1 := E ++ (List.replicate (v 5 + 1) (dmp_nRow (v 5))).flatten
  have q2 := dmp_ex_zl [pos, pos, zero, sep] W O Q E1 v h10 h11
  set E2 := E1 ++ (List.replicate (v 5) zero ++ [pos, pos, zero, sep])
  have q3 := dmp_ex_zl [pos, zero, pos, sep] W O Q E2 v h10 h11
  set E3 := E2 ++ (List.replicate (v 5) zero ++ [pos, zero, pos, sep])
  have q4 := dmp_ex_nRows 2 W O Q E3 v B (by omega) h7 h10 h11
  set E4 := E3 ++ (List.replicate (v 5 + 2) (dmp_nRow (v 5))).flatten
  have q5 := dmp_ex_zl [zero, pos, pos, sep] W O Q E4 v h10 h11
  set E5 := E4 ++ (List.replicate (v 5) zero ++ [zero, pos, pos, sep])
  have q6 := dmp_ex_nRows 3 W O Q E5 v B (by omega) h7 h10 h11
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm q6))))).cast ?_ ?_
  · simp [E5, E4, E3, E2, E1, dmp_tail, List.append_assoc]
  · simp only [List.length_cons, List.length_nil]
    nlinarith

end Pnp.Karp.Domatic
