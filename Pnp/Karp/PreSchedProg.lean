import Pnp.Karp.PreSched
import Pnp.Karp.SchedIDProgA

/-!
# PREEMPTIVE SCHEDULING: the reduction program

`psp_redCmd`, on the bit string `x` on stack `0`, prints `psp_F u` (`u = dec2 x`) on stack `0`:
with `rows = clauses u`,

1. `srp_pre`: stack `1` holds the code of the rows; push the code of the row `[zero]` on
   stack `2`;
2. copy row `0` and a `sep` to the output;
3. `psp_t`: if no row is left, print `##zero#` (the word is then a no-instance);
4. copy row `1` and a `sep` to the output;
5. `sdp_L` (M127): for each further row `r` print `r # zero #`.

`psp_F x` equals `PSI x` when `x` has at least two rows and is a no-instance otherwise
(`psp_iff`), so it reduces PCS to PS.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.PCS
  Pnp.Karp.SchedID

/-! ## The computed word -/

def psp_out : List (List SatSym) → List SatSym
  | [] => [] ++ [sep] ++ [sep, sep, zero, sep] ++ [sep]
  | [mv] => mv ++ [sep] ++ [sep, sep, zero, sep] ++ [sep]
  | mv :: dv :: tasks => mv ++ [sep] ++ dv ++ [sep] ++ sdp_T [zero] tasks

def psp_F (x : List SatSym) : List SatSym := psp_out (clauses x)

theorem psp_no (mv : List SatSym) (h : sep ∉ mv) :
    ¬ PSLang ((([mv, [], [], [zero], []] : List (List SatSym))).flatMap (· ++ [sep])) := by
  unfold PSLang
  rw [clauses_flatMap _ (by simp [h])]
  dsimp only
  rintro ⟨S, h1, -, -⟩
  obtain ⟨hlt, hc⟩ := h1 0 (by simp)
  have : (S 0).card = 1 := by simpa using hc
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 this
  have := hlt a (by simp [ha])
  simp at this

theorem psp_T_eq : ∀ tasks : List (List SatSym),
    (List.flatMap (fun r => [r, [zero]]) tasks).flatMap (· ++ [sep]) = sdp_T [zero] tasks
  | [] => rfl
  | r :: t => by
    have := psp_T_eq t
    simp only [sdp_T] at this ⊢
    simp [List.flatMap_append, this]

theorem psp_no0 : ¬ PSLang psNo := by
  have e : clauses psNo = [[], [], [], [zero]] := by decide
  unfold PSLang; rw [e]; dsimp only
  rintro ⟨S, h1, -, -⟩
  obtain ⟨hlt, hc⟩ := h1 0 (by simp)
  have : (S 0).card = 1 := by simpa using hc
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 this
  have := hlt a (by simp [ha])
  simp at this

theorem psp_iff (x : List SatSym) : PSLang (PSI x) ↔ PSLang (psp_F x) := by
  unfold PSI psp_F
  have hs := sep_not_mem_clauses x
  have hno := psp_no0
  rcases hx : clauses x with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · simp only [psp_out]
    have := psp_no [] (by simp)
    exact iff_of_false hno (by simpa using this)
  · rw [hx] at hs
    have := psp_no mv (hs mv (by simp))
    exact iff_of_false hno (by simpa [psp_out] using this)
  · simp only [psp_out]
    rw [List.flatMap_cons, List.flatMap_cons, psp_T_eq]
    simp [List.append_assoc]

/-! ## The program -/

def psp_t : Cmd := .pop 1 (pushList 0 (rv [sep, sep, zero, sep])) (.push 1 false) (.push 1 true)

def psp_redCmd : Cmd :=
  .seq srp_pre (.seq (pushList 2 (rv [zero])) (.seq (sdp_rd 1 0) (.seq (pushList 0 (rv [sep]))
    (.seq psp_t (.seq (sdp_rd 1 0) (.seq (pushList 0 (rv [sep])) sdp_L))))))

theorem psp_ex_t_cons (σ : ℕ → Str) {b : Bool} {M' : Str} (h : σ 1 = b :: M') :
    ExecLe psp_t σ (.norm σ) 2 := by
  have e : update (update σ 1 M') 1 (b :: update σ 1 M' 1) = σ := by
    funext j; simp only [update_apply]; split_ifs with h1 <;> simp_all
  refine ExecLe.pop_cons h ?_
  cases b
  · exact (ExecLe.push 1 false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push 1 true _).cast (by rw [e]) le_rfl

theorem psp_ex_L_nil (o rb : Str) :
    ExecLe sdp_L (srp_st o [] rb [] [] [] [] [] []) (.norm (srp_st o [] rb [] [] [] [] [] [])) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast rfl (by simp)

theorem psp_ex_z (o i : Str) :
    ExecLe (pushList 2 (rv [zero])) (srp_st o i [] [] [] [] [] [] [])
      (.norm (srp_st o i (rv [zero]) [] [] [] [] [] [])) 3 :=
  (ExecLe.of (exec_pushList 2 (rv [zero]) _)).cast (by rw [srp_u2, srp_st2, List.append_nil])
    (by simp [rv, ic])

/-- The tail of the program when no row is left after row `0`. -/
theorem psp_ex_short (E : List SatSym) :
    ExecLe (.seq (pushList 0 (rv [sep])) (.seq psp_t (.seq (sdp_rd 1 0)
      (.seq (pushList 0 (rv [sep])) sdp_L))))
      (srp_st (rv E) [] (rv [zero]) [] [] [] [] [] [])
      (.norm (srp_st (rv (E ++ [sep] ++ [sep, sep, zero, sep] ++ [sep])) [] (rv [zero])
        [] [] [] [] [] [])) 40 := by
  have q1 := srp_ex_em (i := []) (rb := rv [zero]) (c := []) (p := []) (d := []) (ac := [])
    (k := []) (x := []) E [sep]
  have q2 : ExecLe psp_t (srp_st (rv (E ++ [sep])) [] (rv [zero]) [] [] [] [] [] [])
      (.norm (srp_st (rv (E ++ [sep] ++ [sep, sep, zero, sep])) [] (rv [zero])
        [] [] [] [] [] [])) 10 :=
    ExecLe.pop_nil rfl ((srp_ex_em [] (rv [zero]) [] [] [] [] [] [] (E ++ [sep]) [sep, sep, zero, sep]).mono (by simp))
  have q3 := sdp_ex_rd_nil 1 0
    (srp_st (rv (E ++ [sep] ++ [sep, sep, zero, sep])) [] (rv [zero]) [] [] [] [] [] []) rfl
  have q4 := srp_ex_em (i := []) (rb := rv [zero]) (c := []) (p := []) (d := []) (ac := [])
    (k := []) (x := []) (E ++ [sep] ++ [sep, sep, zero, sep]) [sep]
  have q5 := psp_ex_L_nil (rv (E ++ [sep] ++ [sep, sep, zero, sep] ++ [sep])) (rv [zero])
  exact (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))).mono (by simp)

theorem psp_out_rows (w : List SatSym) (n : ℕ) (hwx : w.length ≤ n) :
    (∀ r ∈ clauses w, sep ∉ r ∧ r.length ≤ n) ∧ (clauses w).length ≤ n := by
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
  refine ⟨fun r hr => ⟨sep_not_mem_clauses w r hr, ?_⟩, ?_⟩
  · have := tpp_len_le (clauses w) r hr; omega
  · have := tpp_cnt_le (clauses w); omega

set_option maxHeartbeats 1000000 in
theorem psp_exec_redCmd (x : Str) : ∃ σ', ExecLe psp_redCmd (init [x]).stk (.norm σ')
    (100 * (x.length + 2) ^ 2) ∧ σ' 0 = ((psp_F (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set n := x.length
  have hwx : w.length ≤ n := FunBridge.length_dec2_le x
  obtain ⟨hrows, hcl⟩ := psp_out_rows w n hwx
  have q0 := srp_ex_pre x
  unfold psp_F
  revert hrows hcl q0
  generalize clauses w = rows
  intro hrows hcl q0
  have qz := psp_ex_z [] (fpup_code rows)
  rcases rows with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · have q1 := sdp_ex_rd_nil 1 0 (srp_st [] (fpup_code []) (rv [zero]) [] [] [] [] [] []) rfl
    have q2 := psp_ex_short []
    simp only [rv_nil] at q2
    refine ⟨_, ((q0.seq_norm (qz.seq_norm (q1.seq_norm (by simpa [fpup_code] using q2))))).mono
      ?_, ?_⟩
    · nlinarith
    · simp [psp_out, rv]
  · have hm := hrows mv (by simp)
    have q1 := sdp_ex_rd (a := 1) (b := 0) (by decide) mv []
      (srp_st [] (fpup_code [mv]) (rv [zero]) [] [] [] [] [] []) hm.1 (by simp [fpup_code])
    simp only [srp_u1, srp_u0, srp_st0, List.append_nil] at q1
    have q2 := psp_ex_short mv
    refine ⟨_, ((q0.seq_norm (qz.seq_norm (q1.seq_norm q2)))).mono ?_, ?_⟩
    · have := hm.2; nlinarith
    · simp [psp_out, rv]
  · have hm := hrows mv (by simp)
    have hd := hrows dv (by simp)
    have q1 := sdp_ex_rd (a := 1) (b := 0) (by decide) mv (fpup_code (dv :: tasks))
      (srp_st [] (fpup_code (mv :: dv :: tasks)) (rv [zero]) [] [] [] [] [] []) hm.1
      (by rw [srp_st1, fpup_code_cons])
    simp only [srp_u1, srp_u0, srp_st0, List.append_nil] at q1
    have q2 := srp_ex_em (i := fpup_code (dv :: tasks)) (rb := rv [zero]) (c := []) (p := [])
      (d := []) (ac := []) (k := []) (x := []) mv [sep]
    obtain ⟨b, M', hbm⟩ : ∃ b M', fpup_code (dv :: tasks) = b :: M' := by
      rw [fpup_code_cons]
      rcases dv with _ | ⟨s, dv⟩
      · exact ⟨_, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have q3 := psp_ex_t_cons (srp_st (rv (mv ++ [sep])) (fpup_code (dv :: tasks)) (rv [zero])
      [] [] [] [] [] []) hbm
    have q4 := sdp_ex_rd (a := 1) (b := 0) (by decide) dv (fpup_code tasks)
      (srp_st (rv (mv ++ [sep])) (fpup_code (dv :: tasks)) (rv [zero]) [] [] [] [] [] []) hd.1
      (by rw [srp_st1, fpup_code_cons])
    simp only [srp_u1, srp_u0, srp_st0, ← rv_append] at q4
    have q5 := srp_ex_em (i := fpup_code tasks) (rb := rv [zero]) (c := []) (p := [])
      (d := []) (ac := []) (k := []) (x := []) (mv ++ [sep] ++ dv) [sep]
    have q6 := sdp_ex_L (n + 1) [zero] (by simp) tasks (mv ++ [sep] ++ dv ++ [sep])
      (fun r hr => ⟨(hrows r (by simp [hr])).1, by have := (hrows r (by simp [hr])).2; omega⟩)
    refine ⟨_, ((q0.seq_norm (qz.seq_norm (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm
      (q5.seq_norm q6)))))))).mono ?_, ?_⟩
    · have := hm.2
      have := hd.2
      have ht : tasks.length ≤ n := by simp at hcl; omega
      have e : (tasks.length + 1) * (20 * (n + 1) + 30) ≤ (n + 1) * (20 * (n + 1) + 30) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_cons, List.length_singleton, List.length_nil]
      nlinarith
    · simp [psp_out, rv]

/-- **`psp_F` is polynomial-time computable.** -/
theorem psp_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    psp_F) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    psp_redCmd 0 9 (fun x => psp_F (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := psp_exec_redCmd x
      exact ⟨σ', h1.mono (psp_T_le _), h2⟩)
    psp_F (fun t => (congrArg psp_F (FunBridge.dec2_flatMap_ic t)).symm)
where
  psp_T_le (n : ℕ) : 100 * (n + 2) ^ 2 ≤ tb 9 n := by
    unfold tb
    have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
    have e : (n + 2) ^ 9 = (n + 2) ^ 7 * (n + 2) ^ 2 := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) hm)

/-- **PRECEDENCE CONSTRAINED SCHEDULING ≤ₚ PREEMPTIVE SCHEDULING** (official polynomial-time
many-one reducibility), given the correctness of the reduction instance `PSI`. -/
theorem pcs_le_ps_of (h : ∀ x, PCSLang x ↔ PSLang (PSI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PCSLang PSLang := by
  obtain ⟨hc⟩ := psp_computable
  exact ⟨psp_F, hc, fun x => (h x).trans (psp_iff x)⟩

end Pnp.Karp.PreSched
