import Pnp.Karp.DomaticProgC

/-!
# The DOMATIC NUMBER reduction program, part 4: the pair rows of the vertices `i < m`

* `dmp_rowL`: read the symbols of the current row `r` (stack `3`, up to and including its `sep`,
  or nothing at the end of the rows) and print for the symbol at column `j` the edge row (if it
  is `pos`) or the non-edge row (`dmp_ex_rowL`); register `8` counts `j`, register `9` counts down
  from `m`;
* `dmp_outB`: all pair rows of the vertex `i` (`dmp_blk`, `dmp_ex_outB`);
* `dmp_pairsC`: the loop over `i < m` (`dmp_pairs`, `dmp_ex_pairsC`).
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- Advance the column: increment register `8`, decrement register `9`. -/
def dmp_adv8 : Cmd := .seq (.push 8 true) (.pop 9 .skip .skip .skip)

theorem dmp_ex_adv8 (W O Q o : Str) (v : ℕ → ℕ) :
    ExecLe dmp_adv8 (st2 W O Q o v)
      (.norm (st2 W O Q o (update (update v 8 (v 8 + 1)) 9 (v 9 - 1)))) 3 := by
  have q1 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 8) (by norm_num) o v
  set v1 := update v 8 (v 8 + 1)
  have q2 : ExecLe (.pop 9 .skip .skip .skip) (st2 W O Q o v1)
      (.norm (st2 W O Q o (update v1 9 (v1 9 - 1)))) 2 := by
    rcases h : v1 9 with _ | d
    · refine (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h]; rfl) (ExecLe.skip _)).cast ?_
        le_rfl
      congr 2; funext t; simp only [update_apply]; split_ifs <;> simp_all
    · refine ExecLe.pop_same (b := true) (s := List.replicate d true)
        (by rw [st2_reg (by norm_num), h, List.replicate_succ]) ?_
      rw [upd2_reg (by norm_num)]
      exact ExecLe.skip _
  refine (q1.seq_norm q2).cast ?_ le_rfl
  simp [v1]

/-- The branch on a symbol of the row. -/
def dmp_symB : SatSym → Cmd
  | sep => .brk
  | pos => .seq dmp_eRowC dmp_adv8
  | zero => .seq dmp_nRowC dmp_adv8
  | neg => .seq dmp_nRowC dmp_adv8

/-- The row loop. -/
def dmp_rowL : Cmd := .loop (disp 3 dmp_symB)

theorem dmp_ex_rowL (W Q T3 T3' : Str) (hT : T3 = ic sep ++ T3' ∨ (T3 = [] ∧ T3' = [])) (B : ℕ) :
    ∀ (r : List SatSym) (E : List SatSym) (v : ℕ → ℕ), sep ∉ r → v 6 ≤ v 5 →
    v 8 + r.length ≤ v 5 → v 5 + 3 ≤ B → v 10 = 0 → v 11 = 0 → v 12 = 0 → v 13 = 0 →
    v 14 = 0 → v 15 = 0 →
    ExecLe dmp_rowL (st2 W (r.flatMap ic ++ T3) Q (rv E) v)
      (.norm (st2 W T3' Q (rv (E ++ dmp_sym (v 5) (v 6) (v 8) r))
        (update (update v 8 (v 8 + r.length)) 9 (v 9 - r.length))))
      (r.length * (55 * B) + 5)
  | [], E, v, _, _, _, _, _, _, _, _, _, _ => by
    have ev : update (update v 8 (v 8 + ([] : List SatSym).length)) 9
        (v 9 - ([] : List SatSym).length) = v := by
      funext t; simp only [update_apply, List.length_nil]; split_ifs <;> simp_all
    rw [ev]
    rcases hT with h | ⟨h1, h2⟩
    · refine (ExecLe.loop_brk (ex_disp (k := 3) (f := dmp_symB) (s := sep) (Q' := T3')
        (by simp [h]) (ExecLe.brk _))).cast ?_ (by simp)
      rw [upd2_3]; simp [dmp_sym]
    · subst h1 h2
      exact (ex_disp_nil (by simp)).cast (by simp [dmp_sym]) (by simp)
  | s :: r, E, v, hs, hi, hj, hB, h10, h11, h12, h13, h14, h15 => by
    have hs1 : s ≠ sep := fun e => hs (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => hs (List.mem_cons_of_mem _ e)
    simp only [List.length_cons] at hj
    set F := if s = pos then dmp_eRow (v 5 + 3) (v 6) (v 8) else dmp_nRow (v 5)
    set v1 := update (update v 8 (v 8 + 1)) 9 (v 9 - 1)
    have hb : ExecLe (disp 3 dmp_symB) (st2 W ((s :: r).flatMap ic ++ T3) Q (rv E) v)
        (.norm (st2 W (r.flatMap ic ++ T3) Q (rv (E ++ F)) v1)) (55 * B) := by
      have hbody : ExecLe (dmp_symB s) (st2 W (r.flatMap ic ++ T3) Q (rv E) v)
          (.norm (st2 W (r.flatMap ic ++ T3) Q (rv (E ++ F)) v1)) (55 * B - 2) := by
        cases s with
        | sep => exact absurd rfl hs1
        | pos =>
          have q1 := dmp_ex_eRowC W (r.flatMap ic ++ T3) Q E v hi (by omega) h10 h11 h12 h13 h14 h15
          have q2 := dmp_ex_adv8 W (r.flatMap ic ++ T3) Q (rv (E ++ dmp_eRow (v 5 + 3) (v 6) (v 8))) v
          exact (q1.seq_norm q2).cast (by simp [F, v1]) (by omega)
        | zero =>
          have q1 := dmp_ex_nRowC W (r.flatMap ic ++ T3) Q E v h10 h11
          have q2 := dmp_ex_adv8 W (r.flatMap ic ++ T3) Q (rv (E ++ dmp_nRow (v 5))) v
          exact (q1.seq_norm q2).cast (by simp [F, v1]) (by omega)
        | neg =>
          have q1 := dmp_ex_nRowC W (r.flatMap ic ++ T3) Q E v h10 h11
          have q2 := dmp_ex_adv8 W (r.flatMap ic ++ T3) Q (rv (E ++ dmp_nRow (v 5))) v
          exact (q1.seq_norm q2).cast (by simp [F, v1]) (by omega)
      have hd := ex_disp (k := 3) (f := dmp_symB) (s := s) (Q' := r.flatMap ic ++ T3)
        (σ := st2 W ((s :: r).flatMap ic ++ T3) Q (rv E) v) (by simp)
        (by rw [upd2_3]; exact hbody)
      exact hd.cast rfl (by omega)
    have ih := dmp_ex_rowL W Q T3 T3' hT B r (E ++ F) v1 hr (by simp [v1, hi])
      (by simp [v1]; omega) (by simp [v1, hB]) (by simp [v1, h10]) (by simp [v1, h11])
      (by simp [v1, h12]) (by simp [v1, h13]) (by simp [v1, h14]) (by simp [v1, h15])
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 2
      · simp [v1, F, dmp_sym, List.append_assoc]
      · funext t; simp only [v1, update_apply, List.length_cons]; split_ifs <;> omega
    · simp only [List.length_cons]; nlinarith

/-! ## The pair rows of one vertex -/

/-- All pair rows of the vertex `i` (register `6`). -/
def dmp_outB : Cmd :=
  .seq (copyVia 5 9 11) (.seq dmp_rowL (.seq (dmp_rep 9 dmp_nRowC) (.seq dmp_nRowC (.seq dmp_nRowC
    (.seq dmp_nRowC (.seq (drain 8) (.push 6 true)))))))

theorem dmp_ex_outB (W Q T3 T3' : Str) (hT : T3 = ic sep ++ T3' ∨ (T3 = [] ∧ T3' = []))
    (B : ℕ) (r : List SatSym) (E : List SatSym) (v : ℕ → ℕ) (hs : sep ∉ r) (hi : v 6 ≤ v 5)
    (hr : r.length ≤ v 5) (hB : v 5 + 3 ≤ B) (h8 : v 8 = 0) (h9 : v 9 = 0) (h10 : v 10 = 0)
    (h11 : v 11 = 0) (h12 : v 12 = 0) (h13 : v 13 = 0) (h14 : v 14 = 0) (h15 : v 15 = 0) :
    ExecLe dmp_outB (st2 W (r.flatMap ic ++ T3) Q (rv E) v)
      (.norm (st2 W T3' Q (rv (E ++ dmp_blk (v 5) (v 6) r)) (update v 6 (v 6 + 1))))
      (100 * B * B) := by
  obtain ⟨m, hm⟩ : ∃ m, v 5 = m := ⟨_, rfl⟩
  rw [hm] at hi hr hB ⊢
  have q1 := ex_copy_reg (W := W) (O := r.flatMap ic ++ T3) (Q := Q) (a := 5) (b := 9)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h9, Nat.zero_add, hm] at q1
  set v1 := update v 9 m
  have q2 := dmp_ex_rowL W Q T3 T3' hT B r E v1 hs (by simp [v1, hi, hm]) (by simp [v1, h8, hr, hm])
    (by simp [v1, hB, hm]) (by simp [v1, h10]) (by simp [v1, h11]) (by simp [v1, h12])
    (by simp [v1, h13]) (by simp [v1, h14]) (by simp [v1, h15])
  have e1 : v1 5 = m := by simp [v1, hm]
  have e2 : v1 6 = v 6 := by simp [v1]
  have e3 : v1 8 = 0 := by simp [v1, h8]
  rw [e1, e2, e3] at q2
  set v' := update v 8 r.length
  have e4 : update (update v1 8 (0 + r.length)) 9 (v1 9 - r.length) =
      update v' 9 (m - r.length) := by
    funext t; simp only [v1, v', update_apply]; split_ifs <;> simp_all
  rw [e4] at q2
  set E1 := E ++ dmp_sym m (v 6) 0 r
  have q3 := dmp_ex_repc (r := 9) (by norm_num) dmp_nRowC W T3' Q (dmp_nRow m) v' (9 * m + 18)
    (fun E' n => (dmp_ex_nRowC W T3' Q E' _ (by simp [v', h10]) (by simp [v', h11])).cast
      (by simp [v', hm]) (by simp [v', hm])) (m - r.length) E1
  have e5 : update v' 9 0 = v' := by
    funext t; simp only [v', update_apply]; split_ifs <;> simp_all
  rw [e5] at q3
  set E2 := E1 ++ (List.replicate (m - r.length) (dmp_nRow m)).flatten
  have q4 := dmp_ex_nRowC W T3' Q E2 v' (by simp [v', h10]) (by simp [v', h11])
  have e6 : v' 5 = m := by simp [v', hm]
  rw [e6] at q4
  have q5 := dmp_ex_nRowC W T3' Q (E2 ++ dmp_nRow m) v' (by simp [v', h10]) (by simp [v', h11])
  rw [e6] at q5
  have q6 := dmp_ex_nRowC W T3' Q (E2 ++ dmp_nRow m ++ dmp_nRow m) v' (by simp [v', h10])
    (by simp [v', h11])
  rw [e6] at q6
  set E3 := E2 ++ dmp_nRow m ++ dmp_nRow m ++ dmp_nRow m
  have q7 := ex_drain_reg (W := W) (O := T3') (Q := Q) (r := 8) (by norm_num) (rv E3) v'
  have e7 : update v' 8 0 = v := by
    funext t; simp only [v', update_apply]; split_ifs <;> simp_all
  rw [e7] at q7
  have q8 := ex_push_reg (W := W) (O := T3') (Q := Q) (r := 6) (by norm_num) (rv E3) v
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm q8))))))).cast ?_ ?_
  · simp [E3, E2, E1, dmp_blk, List.append_assoc]
  · have hv8 : v' 8 = r.length := by simp [v']
    rw [hv8]
    have hmr : m - r.length ≤ m := Nat.sub_le _ _
    have h1 := Nat.mul_le_mul_right (55 * B) hr
    have h2 := Nat.mul_le_mul_right (9 * m + 18 + 1) hmr
    nlinarith

/-! ## The loop over `i < m` -/

/-- The code of the rows from `i` on. -/
def dmp_code (R : List (List SatSym)) (i : ℕ) : Str :=
  ((R.drop i).flatMap (· ++ [sep])).flatMap ic

theorem dmp_code_split (R : List (List SatSym)) (i : ℕ) :
    ∃ T3, dmp_code R i = (R.getD i []).flatMap ic ++ T3 ∧
      (T3 = ic sep ++ dmp_code R (i + 1) ∨ (T3 = [] ∧ dmp_code R (i + 1) = [])) := by
  by_cases h : i < R.length
  · refine ⟨ic sep ++ dmp_code R (i + 1), ?_, Or.inl rfl⟩
    unfold dmp_code
    rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h, List.flatMap_cons,
      List.flatMap_append, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · refine ⟨[], ?_, Or.inr ⟨rfl, ?_⟩⟩
    · unfold dmp_code
      rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
      rfl
    · unfold dmp_code
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl

/-- The pair rows of all vertices `i < m`. -/
def dmp_pairsC : Cmd :=
  .seq (copyVia 2 3 11) (.seq (copyVia 5 7 11) (.seq (dmp_rep 7 dmp_outB) (drain 6)))

theorem dmp_ex_pairsC (R : List (List SatSym)) (hR : ∀ r ∈ R, sep ∉ r) (Q : Str)
    (E : List SatSym) (v : ℕ → ℕ) (B : ℕ) (h5 : v 5 = dmM R) (hB : v 5 + 3 ≤ B)
    (h6 : v 6 = 0) (h7 : v 7 = 0) (h8 : v 8 = 0) (h9 : v 9 = 0) (h10 : v 10 = 0)
    (h11 : v 11 = 0) (h12 : v 12 = 0) (h13 : v 13 = 0) (h14 : v 14 = 0) (h15 : v 15 = 0) :
    ExecLe dmp_pairsC (st2 (dmp_code R 0) [] Q (rv E) v)
      (.norm (st2 (dmp_code R 0) [] Q (rv (E ++ dmp_pairs (dmM R) R)) v))
      (5 * (dmp_code R 0).length + 101 * B * B * B + 20) := by
  set m := dmM R
  set W := dmp_code R 0
  have q1 : ExecLe (copyVia 2 3 11) (st2 W [] Q (rv E) v) (.norm (st2 W W Q (rv E) v))
      (5 * W.length + 4) := by
    refine (ExecLe.of (exec_copyVia (a := 2) (b := 3) (t := 11) (by decide) (by decide)
      (by decide) _ (by rw [st2_reg (by norm_num), h11]; rfl))).cast ?_ (by simp)
    simp only [st2_2, st2_3, List.append_nil]; rw [upd2_3]
  have q2 := ex_copy_reg (W := W) (O := W) (Q := Q) (a := 5) (b := 7) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h7, Nat.zero_add, h5] at q2
  have q3 := dmp_ex_rep (r := 7) (by norm_num) dmp_outB W (fun k => dmp_code R k) (fun _ => Q)
    (fun k => E ++ (List.range k).flatMap (fun i => dmp_blk m i (R.getD i [])))
    (fun k => update v 6 k) (100 * B * B) m (fun k hk => by
      obtain ⟨T3, hc, hT⟩ := dmp_code_split R k
      rw [hc]
      have hr : (R.getD k []).length ≤ m := dmp_row_le R k
      have hs : sep ∉ R.getD k [] := by
        rw [List.getD_eq_getElem?_getD]
        rcases h : R[k]? with _ | r
        · simp
        · exact hR r (List.mem_of_getElem? h)
      refine (dmp_ex_outB W Q T3 (dmp_code R (k + 1)) hT B (R.getD k []) _ _ hs
        (by simp [h5]; omega) (by simpa [h5] using hr) (by simp [hB]) (by simp [h8]) (by simp [h9])
        (by simp [h10]) (by simp [h11]) (by simp [h12]) (by simp [h13]) (by simp [h14])
        (by simp [h15])).cast ?_ le_rfl
      congr 2
      · simp [h5, List.range_succ, List.append_assoc, m]
      · funext t; simp only [update_apply]; split_ifs <;> omega)
  have e0 : update v 6 0 = v := by rw [← h6]; exact update_eq_self _ _
  have ec : dmp_code R m = [] := by
    unfold dmp_code; rw [List.drop_eq_nil_of_le (dmp_len_le R)]; rfl
  simp only [e0, List.range_zero, List.flatMap_nil, List.append_nil, ec] at q3
  have q4 := ex_drain_reg (W := W) (O := []) (Q := Q) (r := 6) (by norm_num)
    (rv (E ++ dmp_pairs m R)) (update (update v 6 m) 7 0)
  refine (q1.seq_norm (q2.seq_norm ((q3.cast (by simp [dmp_pairs]) le_rfl).seq_norm q4))).cast ?_ ?_
  · congr 2; funext t; simp only [update_apply]; split_ifs <;> simp_all
  · have e6 : (update (update v 6 m) 7 0) 6 = m := by simp
    rw [e6]
    have hm : m + 3 ≤ B := by rw [← h5]; exact hB
    have h1 := Nat.mul_le_mul_right (100 * B * B + 1) (show m ≤ B by omega)
    have h2 : 9 * B ≤ B * B * B := by
      have : 9 ≤ B * B := by nlinarith
      nlinarith
    nlinarith

end Pnp.Karp.Domatic
