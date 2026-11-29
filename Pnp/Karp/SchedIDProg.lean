import Pnp.Karp.SchedIDProgA

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES: the reduction program

`sdp_redCmd`, on the bit string `x` on stack `0`, prints `sdp_F u` (`u = dec2 x`) on stack `0`:
with `rows = clauses u`,

1. `srp_pre`: stack `1` holds the code of the rows;
2. copy row `0` and a `sep` to the output;
3. `sdp_t`: if no row is left, print `##` (the word is then a no-instance);
4. read row `1` (`dv`) into stack `2`;
5. `sdp_L`: for each further row `r` print `r # dv #`.

`sdp_F x` equals `SIDI x` when `x` has at least two rows and is a no-instance otherwise
(`sdp_iff`), so it reduces PCS to SID.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.SchedID

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.PCS

/-! ## The computed word -/

def sdp_out : List (List SatSym) → List SatSym
  | [] => [] ++ [sep] ++ [sep, sep]
  | [mv] => mv ++ [sep] ++ [sep, sep]
  | mv :: dv :: tasks => mv ++ [sep] ++ sdp_T dv tasks

def sdp_F (x : List SatSym) : List SatSym := sdp_out (clauses x)

theorem sdp_T_eq (dv : List SatSym) : ∀ tasks : List (List SatSym),
    (tasks.flatMap fun r => [r, dv]).flatMap (· ++ [sep]) = sdp_T dv tasks
  | [] => rfl
  | r :: t => by
    have := sdp_T_eq dv t
    simp only [sdp_T] at this ⊢
    simp [List.flatMap_append, this]

theorem sdp_no (mv : List SatSym) (h : sep ∉ mv) :
    ¬ SIDLang ((([mv, [], []] : List (List SatSym))).flatMap (· ++ [sep])) := by
  unfold SIDLang
  rw [clauses_flatMap _ (by simp [h])]
  rintro ⟨σ, h1, -, -⟩
  have := h1 0 (by simp)
  simp at this

theorem sdp_iff (x : List SatSym) : SIDLang (SIDI x) ↔ SIDLang (sdp_F x) := by
  unfold SIDI sdp_F
  have hs := sep_not_mem_clauses x
  rcases hx : clauses x with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · simp only [sdp_out]
    have := sdp_no [] (by simp)
    exact iff_of_false (by simpa [sidNo] using this) (by simpa using this)
  · rw [hx] at hs
    have := sdp_no mv (hs mv (by simp))
    have h2 : ¬ SIDLang sidNo := by simpa [sidNo] using sdp_no [] (by simp)
    exact iff_of_false h2 (by simpa [sdp_out] using this)
  · simp only [sdp_out]
    rw [List.flatMap_cons, sdp_T_eq]

/-! ## The program -/

def sdp_t : Cmd := .pop 1 (pushList 0 (rv [sep, sep])) (.push 1 false) (.push 1 true)

def sdp_redCmd : Cmd :=
  .seq srp_pre (.seq (sdp_rd 1 0) (.seq (pushList 0 (rv [sep])) (.seq sdp_t
    (.seq (sdp_rd 1 2) sdp_L))))

theorem sdp_ex_t_cons (σ : ℕ → Str) {b : Bool} {M' : Str} (h : σ 1 = b :: M') :
    ExecLe sdp_t σ (.norm σ) 2 := by
  have e : update (update σ 1 M') 1 (b :: update σ 1 M' 1) = σ := by
    funext j; simp only [update_apply]; split_ifs with h1 <;> simp_all
  refine ExecLe.pop_cons h ?_
  cases b
  · exact (ExecLe.push 1 false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push 1 true _).cast (by rw [e]) le_rfl

theorem sdp_ex_L_nil (o rb : Str) :
    ExecLe sdp_L (srp_st o [] rb [] [] [] [] [] []) (.norm (srp_st o [] rb [] [] [] [] [] [])) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast rfl (by simp)

/-- The tail of the program when no row is left after row `0`. -/
theorem sdp_ex_short (E : List SatSym) :
    ExecLe (.seq (pushList 0 (rv [sep])) (.seq sdp_t (.seq (sdp_rd 1 2) sdp_L)))
      (srp_st (rv E) [] [] [] [] [] [] [] [])
      (.norm (srp_st (rv (E ++ [sep] ++ [sep, sep])) [] [] [] [] [] [] [] [])) 20 := by
  have q1 := srp_ex_em [] [] [] [] [] [] [] [] E [sep]
  have q2 : ExecLe sdp_t (srp_st (rv (E ++ [sep])) [] [] [] [] [] [] [] [])
      (.norm (srp_st (rv (E ++ [sep] ++ [sep, sep])) [] [] [] [] [] [] [] [])) 6 :=
    ExecLe.pop_nil rfl (srp_ex_em [] [] [] [] [] [] [] [] _ _)
  have q3 := sdp_ex_rd_nil 1 2 (srp_st (rv (E ++ [sep] ++ [sep, sep])) [] [] [] [] [] [] [] [])
    rfl
  have q4 := sdp_ex_L_nil (rv (E ++ [sep] ++ [sep, sep])) []
  exact (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).mono (by simp)

theorem sdp_out_rows (w : List SatSym) (n : ℕ) (hwx : w.length ≤ n) :
    (∀ r ∈ clauses w, sep ∉ r ∧ r.length ≤ n) ∧ (clauses w).length ≤ n := by
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
  refine ⟨fun r hr => ⟨sep_not_mem_clauses w r hr, ?_⟩, ?_⟩
  · have := tpp_len_le (clauses w) r hr; omega
  · have := tpp_cnt_le (clauses w); omega

set_option maxHeartbeats 1000000 in
theorem sdp_exec_redCmd (x : Str) : ∃ σ', ExecLe sdp_redCmd (init [x]).stk (.norm σ')
    (100 * (x.length + 2) ^ 2) ∧ σ' 0 = ((sdp_F (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set n := x.length
  have hwx : w.length ≤ n := FunBridge.length_dec2_le x
  obtain ⟨hrows, hcl⟩ := sdp_out_rows w n hwx
  have q0 := srp_ex_pre x
  unfold sdp_F
  revert hrows hcl q0
  generalize clauses w = rows
  intro hrows hcl q0
  rcases rows with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · have q1 := sdp_ex_rd_nil 1 0 (srp_st [] (fpup_code []) [] [] [] [] [] [] []) rfl
    have q2 := sdp_ex_short []
    simp only [rv_nil] at q2
    refine ⟨_, ((q0.seq_norm (q1.seq_norm (by simpa [fpup_code] using q2)))).mono ?_, ?_⟩
    · nlinarith
    · simp [sdp_out, rv]
  · have hm := hrows mv (by simp)
    have q1 := sdp_ex_rd (a := 1) (b := 0) (by decide) mv []
      (srp_st [] (fpup_code [mv]) [] [] [] [] [] [] []) hm.1 (by simp [fpup_code])
    simp only [srp_u1, srp_u0, srp_st0, List.append_nil] at q1
    have q2 := sdp_ex_short mv
    refine ⟨_, ((q0.seq_norm (q1.seq_norm q2))).mono ?_, ?_⟩
    · have := hm.2; nlinarith
    · simp [sdp_out, rv]
  · have hm := hrows mv (by simp)
    have hd := hrows dv (by simp)
    have q1 := sdp_ex_rd (a := 1) (b := 0) (by decide) mv (fpup_code (dv :: tasks))
      (srp_st [] (fpup_code (mv :: dv :: tasks)) [] [] [] [] [] [] []) hm.1
      (by rw [srp_st1, fpup_code_cons])
    simp only [srp_u1, srp_u0, srp_st0, List.append_nil] at q1
    have q2 := srp_ex_em (fpup_code (dv :: tasks)) [] [] [] [] [] [] [] mv [sep]
    obtain ⟨b, M', hbm⟩ : ∃ b M', fpup_code (dv :: tasks) = b :: M' := by
      rw [fpup_code_cons]
      rcases dv with _ | ⟨s, dv⟩
      · exact ⟨_, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have q3 := sdp_ex_t_cons (srp_st (rv (mv ++ [sep])) (fpup_code (dv :: tasks)) [] [] [] [] [] []
      []) hbm
    have q4 := sdp_ex_rd (a := 1) (b := 2) (by decide) dv (fpup_code tasks)
      (srp_st (rv (mv ++ [sep])) (fpup_code (dv :: tasks)) [] [] [] [] [] [] []) hd.1
      (by rw [srp_st1, fpup_code_cons])
    simp only [srp_u1, srp_u2, srp_st2, List.append_nil] at q4
    have q5 := sdp_ex_L n dv hd.2 tasks (mv ++ [sep])
      (fun r hr => hrows r (by simp [hr]))
    refine ⟨_, ((q0.seq_norm (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))))).mono ?_,
      ?_⟩
    · have := hm.2
      have := hd.2
      have ht : tasks.length ≤ n := by simp at hcl; omega
      have e : (tasks.length + 1) * (20 * n + 30) ≤ (n + 1) * (20 * n + 30) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_cons, List.length_singleton, List.length_nil]
      nlinarith
    · simp [sdp_out, rv]

theorem sdp_T_le (n : ℕ) : 100 * (n + 2) ^ 2 ≤ tb 9 n := by
  unfold tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 9 = (n + 2) ^ 7 * (n + 2) ^ 2 := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (le_trans (by norm_num) hm)

/-- **`sdp_F` is polynomial-time computable.** -/
theorem sdp_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    sdp_F) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    sdp_redCmd 0 9 (fun x => sdp_F (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := sdp_exec_redCmd x
      exact ⟨σ', h1.mono (sdp_T_le _), h2⟩)
    sdp_F (fun t => (congrArg sdp_F (FunBridge.dec2_flatMap_ic t)).symm)

/-- **PRECEDENCE CONSTRAINED SCHEDULING ≤ₚ SCHEDULING WITH INDIVIDUAL DEADLINES** (official
polynomial-time many-one reducibility), given the correctness of the reduction instance
`SIDI`. -/
theorem pcs_le_sid_of (h : ∀ x, PCSLang x ↔ SIDLang (SIDI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PCSLang SIDLang := by
  obtain ⟨hc⟩ := sdp_computable
  exact ⟨sdp_F, hc, fun x => (h x).trans (sdp_iff x)⟩

end Pnp.Karp.SchedID
