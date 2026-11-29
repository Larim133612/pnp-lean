import Pnp.Karp.MinEqDi
import Pnp.Karp.LongestProg

/-!
# MINIMUM EQUIVALENT DIGRAPH: the reduction program

`mdp_red`, on the bit string `x` (`w = dec2 x`, layout `st2` of `Pnp/Karp/CliqueGen.lean`),
after the common prefix `lgp_wrap` (stack `4` holds the code of `trunc w`):

1. `csp_nl` counts the rows `n` into register `8`; register `9 := n`, register `10 := n + 1`;
2. `csp_line 10 zero` prints `zero^(n+1) sep`;
3. `mdp_loop` scans `trunc w` symbol by symbol with the slot counter `c` (register `9`): a
   non-separator is printed (and `c` decremented) while `c > 0`, and dropped otherwise; at a
   separator it prints `zero^c pos sep` and resets `c := n`.  This prints the rows `medRow w u`;
4. `csp_line 10 pos` prints `pos^(n+1) sep`.

`dhp_le_med_of` follows from `FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-! ## The cut/pad loop -/

/-- The output of the cut/pad loop with `n` slots per row and `c` slots left. -/
def mdp_run (n : ℕ) : ℕ → List SatSym → List SatSym
  | _, [] => []
  | c, s :: l => if s = sep then List.replicate c zero ++ [pos, sep] ++ mdp_run n n l
      else if c = 0 then mdp_run n 0 l else s :: mdp_run n (c - 1) l

theorem mdp_run_row (n : ℕ) : ∀ (r : List SatSym), sep ∉ r → ∀ (c : ℕ) (l : List SatSym),
    mdp_run n c (r ++ sep :: l) =
      (List.range c).map (fun v => r.getD v zero) ++ [pos, sep] ++ mdp_run n n l
  | [], _, c, l => by
    simp [mdp_run]
  | s :: r, hr, c, l => by
    have hs : s ≠ sep := fun h => hr (h ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun h => hr (List.mem_cons_of_mem _ h)
    rcases c with _ | k
    · simp [mdp_run, hs, mdp_run_row n r hr' 0 l]
    · simp [mdp_run, hs, mdp_run_row n r hr' k l, List.range_succ_eq_map]

theorem mdp_run_rows (n : ℕ) : ∀ (R : List (List SatSym)), (∀ r ∈ R, sep ∉ r) →
    mdp_run n n (R.flatMap (· ++ [sep])) =
      R.flatMap (fun r => (List.range n).map (fun v => r.getD v zero) ++ [pos, sep])
  | [], _ => by simp [mdp_run]
  | r :: R, hR => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      mdp_run_row n r (hR r (List.mem_cons_self ..)),
      mdp_run_rows n R (fun r' h => hR r' (List.mem_cons_of_mem _ h)), List.flatMap_cons]

theorem mdp_map_range_getD {α : Type} (d : α) (L : List α) :
    (List.range L.length).map (fun u => L.getD u d) = L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem mdp_out_eq (w : List SatSym) :
    [] ++ List.replicate ((clauses w).length + 1) zero ++ [sep] ++
      mdp_run (clauses w).length (clauses w).length (trunc w) ++
      List.replicate ((clauses w).length + 1) pos ++ [sep] = MEDI w := by
  rw [trunc, mdp_run_rows _ _ (sep_not_mem_clauses w), MEDI]
  have e : (List.range (clauses w).length).map (medRow w) =
      (clauses w).map (fun r => (List.range (clauses w).length).map (fun v => r.getD v zero)
        ++ [pos]) := by
    have e1 : (List.range (clauses w).length).map (medRow w) =
        ((List.range (clauses w).length).map (fun u => (clauses w).getD u [])).map
          (fun r => (List.range (clauses w).length).map (fun v => r.getD v zero) ++ [pos]) := by
      rw [List.map_map]; rfl
    rw [e1, mdp_map_range_getD]
  rw [e]
  simp [List.flatMap_map, List.flatMap_append]

/-- The loop body. -/
def mdp_body (s : SatSym) : Cmd :=
  if s = sep then .seq (SubIso.sip_rep 9 (emL [zero])) (.seq (emL [pos, sep]) (copyVia 8 9 11))
  else .pop 9 .skip .skip (emL [s])

/-- The cut/pad loop over stack `4`. -/
def mdp_loop : Cmd := .loop (disp 4 mdp_body)

theorem mdp_ex_step (W O : Str) (n : ℕ) (s : SatSym) (l : List SatSym) (c : ℕ)
    (E : List SatSym) (v : ℕ → ℕ) (h8 : v 8 = n) (h9 : v 9 = c) (hc : c ≤ n) (h11 : v 11 = 0) :
    ∃ c'' out, c'' ≤ n ∧ mdp_run n c (s :: l) = out ++ mdp_run n c'' l ∧
      ExecLe (disp 4 mdp_body) (st2 W O ((s :: l).flatMap ic) (rv E) v)
        (.norm (st2 W O (l.flatMap ic) (rv (E ++ out)) (update v 9 c''))) (10 * n + 19) := by
  have hd : ∀ (r : Res) (T : ℕ), ExecLe (mdp_body s) (st2 W O (l.flatMap ic) (rv E) v) r T →
      ExecLe (disp 4 mdp_body) (st2 W O ((s :: l).flatMap ic) (rv E) v) r (T + 2) := by
    intro r T h
    exact ex_disp (k := 4) (f := mdp_body) (s := s) (Q' := l.flatMap ic) (by simp)
      (by rw [upd2_4]; exact h)
  by_cases hs : s = sep
  · subst hs
    refine ⟨n, List.replicate c zero ++ [pos, sep], le_rfl, by simp [mdp_run], ?_⟩
    have hv : update v 9 c = v := by rw [← h9]; exact update_eq_self _ _
    have q1 := SubIso.sip_ex_rep (W := W) (O := O) (Q := l.flatMap ic) (r := 9) (by norm_num)
      (emL [zero]) [zero] v 3 (fun E m => (ex_emL [zero] E _).cast rfl (by simp)) c E
    rw [hv, SubIso.sip_flatten_single] at q1
    have q2 := ex_emL (W := W) (O := O) (Q := l.flatMap ic) [pos, sep]
      (E ++ List.replicate c zero) (update v 9 0)
    have q3 := ex_copy_reg (W := W) (O := O) (Q := l.flatMap ic) (a := 8) (b := 9)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (rv (E ++ List.replicate c zero ++ [pos, sep])) (update v 9 0) (by simp [h11])
    have e3 : update (update v 9 0) 9 (update v 9 0 9 + update v 9 0 8) = update v 9 n := by
      simp [h8]
    rw [e3] at q3
    have hb : ExecLe (mdp_body sep) (st2 W O (l.flatMap ic) (rv E) v)
        (.norm (st2 W O (l.flatMap ic) (rv (E ++ (List.replicate c zero ++ [pos, sep])))
          (update v 9 n))) (10 * n + 17) := by
      rw [mdp_body, if_pos rfl]
      refine (q1.seq_norm (q2.seq_norm q3)).cast (by simp) ?_
      simp [h8]; nlinarith
    exact hd _ _ hb
  · rcases c with _ | k
    · refine ⟨0, [], Nat.zero_le _, by simp [mdp_run, hs], ?_⟩
      have hv : update v 9 0 = v := by rw [← h9]; exact update_eq_self _ _
      rw [hv]
      have hb : ExecLe (mdp_body s) (st2 W O (l.flatMap ic) (rv E) v)
          (.norm (st2 W O (l.flatMap ic) (rv (E ++ [])) v)) 2 := by
        rw [mdp_body, if_neg hs]
        exact (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h9]; rfl) (ExecLe.skip _)).cast
          (by simp) le_rfl
      exact (hd _ _ hb).mono (by omega)
    · refine ⟨k, [s], by omega, by simp [mdp_run, hs], ?_⟩
      have hb : ExecLe (mdp_body s) (st2 W O (l.flatMap ic) (rv E) v)
          (.norm (st2 W O (l.flatMap ic) (rv (E ++ [s])) (update v 9 k))) 4 := by
        rw [mdp_body, if_neg hs]
        refine ExecLe.pop_cons (b := true) (s := List.replicate k true)
          (by rw [st2_reg (by norm_num), h9]; rfl) ?_
        rw [if_pos rfl, upd2_reg (by norm_num)]
        exact ex_emL [s] E _
      exact (hd _ _ hb).mono (by omega)

theorem mdp_ex_loop (W O : Str) (n : ℕ) : ∀ (l : List SatSym) (c : ℕ) (E : List SatSym)
    (v : ℕ → ℕ), v 8 = n → v 9 = c → c ≤ n → v 11 = 0 →
    ∃ c', ExecLe mdp_loop (st2 W O (l.flatMap ic) (rv E) v)
      (.norm (st2 W O [] (rv (E ++ mdp_run n c l)) (update v 9 c')))
      (l.length * (10 * n + 20) + 2)
  | [], c, E, v, _, h9, _, _ => by
    refine ⟨c, (ex_disp_nil (by simp)).cast ?_ (by simp)⟩
    have hv : update v 9 c = v := by rw [← h9]; exact update_eq_self _ _
    simp [hv, mdp_run]
  | s :: l, c, E, v, h8, h9, hc, h11 => by
    obtain ⟨c'', out, hc'', hrun, hb⟩ := mdp_ex_step W O n s l c E v h8 h9 hc h11
    obtain ⟨c', ih⟩ := mdp_ex_loop W O n l c'' (E ++ out) (update v 9 c'')
      (by simp [h8]) (by simp) hc'' (by simp [h11])
    refine ⟨c', (ExecLe.loop_norm hb ih).cast ?_ ?_⟩
    · simp [hrun, update_idem]
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-! ## The program -/

def mdp_main : Cmd :=
  .seq CommonSub.csp_nl (.seq (copyVia 8 9 11) (.seq (copyVia 8 10 11) (.seq (.push 10 true)
    (.seq (CommonSub.csp_line 10 zero) (.seq (copyVia 2 4 11) (.seq mdp_loop
    (CommonSub.csp_line 10 pos)))))))

def mdp_red : Cmd := lgp_wrap mdp_main

theorem mdp_exec (x : Str) : ∃ σ', ExecLe mdp_red (init [x]).stk (.norm σ')
    (1000 * (x.length + 2) ^ 2) ∧ σ' 1 = ((MEDI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set n := (clauses w).length
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hnL : n ≤ L.length := by
    have h1 : L.count sep = n := lgp_cnt_trunc w
    have := List.count_le_length (a := sep) (l := L); omega
  have m1 := CommonSub.csp_ex_nl (W := W) (O := []) (rv []) L (fun _ => 0)
  rw [lgp_cnt_trunc] at m1
  set va := update (fun _ : ℕ => (0 : ℕ)) 8 n
  have m1' : ExecLe CommonSub.csp_nl (st2 W [] W (rv []) fun _ => 0)
      (.norm (st2 W [] [] (rv []) va)) (4 * L.length + 2) := m1.cast (by simp [va, n]) le_rfl
  have m2 := ex_copy_reg (W := W) (O := []) (Q := []) (a := 8) (b := 9) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv []) va (by simp [va])
  set vb := update va 9 n
  have e2 : update va 9 (va 9 + va 8) = vb := by simp [vb, va]
  rw [e2] at m2
  have m3 := ex_copy_reg (W := W) (O := []) (Q := []) (a := 8) (b := 10) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv []) vb (by simp [vb, va])
  have m4 := ex_push_reg (W := W) (O := []) (Q := []) (r := 10) (by norm_num) (rv [])
    (update vb 10 (vb 10 + vb 8))
  set vc := update vb 10 (n + 1)
  have e4 : update (update vb 10 (vb 10 + vb 8)) 10
      (update vb 10 (vb 10 + vb 8) 10 + 1) = vc := by simp [vc, vb, va]
  rw [e4] at m4
  have m5 := CommonSub.csp_ex_line (W := W) (O := []) (Q := []) (a := 10) (by norm_num)
      (by norm_num) (by norm_num) zero vc (n + 1) (by simp [vc]) (by simp [vc, vb, va])
      (by simp [vc, vb, va]) []
  have m6 := ex_copyW (W := W) (O := []) (rv ([] ++ List.replicate (n + 1) zero ++ [sep])) vc
    (by simp [vc, vb, va])
  obtain ⟨c', m7⟩ := mdp_ex_loop W [] n L n ([] ++ List.replicate (n + 1) zero ++ [sep]) vc
    (by simp [vc, vb, va]) (by simp [vc, vb]) le_rfl (by simp [vc, vb, va])
  have m8 := CommonSub.csp_ex_line (W := W) (O := []) (Q := []) (a := 10) (by norm_num)
      (by norm_num) (by norm_num) pos (update vc 9 c') (n + 1) (by simp [vc])
      (by simp [vc, vb, va]) (by simp [vc, vb, va])
      ([] ++ List.replicate (n + 1) zero ++ [sep] ++ mdp_run n n L)
  have mm := m1'.seq_norm (m2.seq_norm ((m3.seq_norm (m4.seq_norm (m5.seq_norm
    (m6.seq_norm (m7.seq_norm m8)))))))
  refine ⟨_, (lgp_ex_wrap x mdp_main _ _ mm).mono ?_, ?_⟩
  · have h8 : va 8 = n := by simp [va]
    have h8b : vb 8 = n := by simp [vb, va]
    simp only [h8, h8b, hW]
    have a3 : L.length ≤ x.length := by omega
    have a4 : n ≤ x.length := by omega
    nlinarith
  · simp only [st2_1, rv]
    rw [← mdp_out_eq w]

theorem mdp_T_le (n : ℕ) : 1000 * (n + 2) ^ 2 ≤ tb 12 n := by
  unfold tb
  have hm : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 12 = (n + 2) ^ 10 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`MEDI` is polynomial-time computable.** -/
theorem mdp_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    MEDI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mdp_red 1 12 (fun x => MEDI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := mdp_exec x
      exact ⟨σ', h1.mono (mdp_T_le _), h2⟩)
    MEDI (fun t => (congrArg MEDI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **DIRECTED HAMILTONIAN PATH ≤ₚ MINIMUM EQUIVALENT DIGRAPH**, given the correctness of
`MEDI`. -/
theorem dhp_le_med_of (h : ∀ w, DHPathLang w ↔ MEDLang (MEDI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DHPathLang MEDLang := by
  obtain ⟨hc⟩ := mdp_computable
  exact ⟨MEDI, hc, h⟩

end Pnp.Karp.MinEqDi
