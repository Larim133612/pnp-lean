import Pnp.Karp.MaxLeaf
import Pnp.Karp.PartTriProg

/-!
# MAXIMUM LEAF SPANNING TREE: the reduction program

`mlp_redCmd`, on the bit string `x` on stack `0`, prints `mlT w` (`w = dec2 x`) on stack `0`,
in the state `srp_st` of `Pnp/Karp/SeqRDProgA.lean` (`0` output, `1` the code of the rows,
`2` row buffer, `3` temporary):

1. `srp_pre`: stack `1` holds the code of `clauses w`;
2. if there is a first row `u`, read it (`rv (uRow N)` on stack `2`, `N = |u|`); if there is a
   second row `kr`, run `mlp_main`, otherwise print nothing;
3. `mlp_main`: keep `rv (uRow N)` on stack `4`, read `kr` (`rv (uRow k)` on stack `6`), count the
   remaining rows `rs` (`rv (uRow m)` on stack `8`, from a copy of their code), form
   `rv (uRow (N + 2 + m))` and subtract `k` (`mlp_sub`), print `zero^K sep`, the rows
   `[] [pos] [pos]`, `N` empty rows (`ptp_un`) and every set row as `pos zero zero r sep`
   (`mlp_rowL`).

`mlT_computable` (time bound `tb 16`) follows from `FunBridge.computable_of_cmd_code`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.MaxLeaf

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.PartTri
  Pnp.Karp.SetCover

/-! ## Counting rows -/

def mlp_cnt : Cmd :=
  .loop (tpp_pk 1 (.seq fpup_rdRow (.seq (drain 2) (pushList 8 (rv [pos])))))

theorem mlp_code_cons (r : List SatSym) (rs : List (List SatSym)) :
    ∃ b M', fpup_code (r :: rs) = b :: M' := by
  rw [fpup_code_cons]
  rcases r with _ | ⟨s, r⟩
  · exact ⟨_, _, rfl⟩
  · cases s <;> exact ⟨_, _, rfl⟩

theorem mlp_ex_cnt (Z : ℕ) (o c p d ac x : Str) : ∀ (rs : List (List SatSym)) (j : ℕ),
    (∀ r ∈ rs, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe mlp_cnt (srp_st o (fpup_code rs) [] c p d ac (rv (uRow j)) x)
      (.norm (srp_st o [] [] c p d ac (rv (uRow (j + rs.length))) x))
      ((rs.length + 1) * (10 * Z + 20))
  | [], j, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp [fpup_code])
      (by simp)
  | r :: rs, j, hr => by
    have hr1 := hr r List.mem_cons_self
    obtain ⟨b, M', hbm⟩ := mlp_code_cons r rs
    have h1 := fpup_ex_rdRow r (fpup_code rs)
      (srp_st o (fpup_code (r :: rs)) [] c p d ac (rv (uRow j)) x) hr1.1
      (by rw [fpup_code_cons]; rfl)
    rw [srp_u1, srp_u2] at h1
    simp only [srp_st2, List.append_nil] at h1
    have hd := srp_ex_dr2 o (fpup_code rs) (rv (uRow r.length)) c p d ac (rv (uRow j)) x
    have hp := (ExecLe.of (exec_pushList 8 (rv [pos])
      (srp_st o (fpup_code rs) [] c p d ac (rv (uRow j)) x))).cast
      (by rw [srp_u8, srp_st8, ← fpup_rv_uRow_succ]) le_rfl
    have h2 := tpp_ex_pk _ (k := 1) hbm (h1.seq_norm (hd.seq_norm hp))
    have ih := mlp_ex_cnt Z o c p d ac x rs (j + 1) (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm h2 ih).cast ?_ ?_
    · simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    · have := hr1.2
      have e2 : (rv [pos]).length = 2 := rfl
      simp only [fpup_len_rv_uRow, List.length_cons, e2] at this ⊢
      nlinarith

/-! ## Truncated subtraction -/

def mlp_subB : Cmd := .pop 6 .brk (srp_p2 8) (srp_p2 8)
def mlp_sub : Cmd := .loop (.pop 6 .brk mlp_subB mlp_subB)

theorem mlp_ex_sub (o i rb c p ac x : Str) : ∀ (k A : ℕ),
    ExecLe mlp_sub (srp_st o i rb c p (rv (uRow k)) ac (rv (uRow A)) x)
      (.norm (srp_st o i rb c p [] ac (rv (uRow (A - k))) x)) (6 * k + 2)
  | 0, A => (ExecLe.loop_brk (ExecLe.pop_nil (by simp [uRow]) (ExecLe.brk _))).cast
      (by simp [uRow]) (by omega)
  | k + 1, A => by
    have hb : ExecLe (.pop 6 .brk mlp_subB mlp_subB)
        (srp_st o i rb c p (rv (uRow (k + 1))) ac (rv (uRow A)) x)
        (.norm (srp_st o i rb c p (rv (uRow k)) ac (rv (uRow (A - 1))) x)) 5 := by
      rw [fpup_rv_uRow_succ]
      refine ExecLe.pop_same (s := true :: rv (uRow k)) rfl ?_
      rw [srp_u6]
      refine ExecLe.pop_same (T := 3) (s := rv (uRow k)) rfl ?_
      rw [srp_u6]
      exact (srp_ex_p2_uRow 8 _ A (by simp)).cast (by rw [srp_u8]) le_rfl
    have ih := mlp_ex_sub o i rb c p ac x k (A - 1)
    refine (ExecLe.loop_norm hb ih).cast (by rw [show A - 1 - k = A - (k + 1) by omega]) (by omega)

/-! ## The set rows -/

def mlp_rowB : Cmd :=
  .seq ptp_rdR (.seq (ptp_em [pos, zero, zero]) (.seq (copyVia 2 0 3) (.seq (drain 2)
    (ptp_em [sep]))))

def mlp_rowL : Cmd := .loop (tpp_pk 1 mlp_rowB)

/-- The printed set rows. -/
def mlp_rO (rs : List (List SatSym)) : List SatSym :=
  (rs.map fun r => pos :: zero :: zero :: r).flatMap (· ++ [sep])

theorem mlp_ex_rowB (c p d ac k x : Str) (r : List SatSym) (rest : Str) (E : List SatSym)
    (hr : sep ∉ r) :
    ExecLe mlp_rowB (srp_st (rv E) ((r ++ [sep]).flatMap ic ++ rest) [] c p d ac k x)
      (.norm (srp_st (rv (E ++ (pos :: zero :: zero :: r ++ [sep]))) rest [] c p d ac k x))
      (19 * r.length + 20) := by
  have h1 := ptp_ex_rdR (rv E) c p d ac k x r rest [] hr
  simp only [List.append_nil] at h1
  have h2 := srp_ex_em rest (rv r) c p d ac k x E [pos, zero, zero]
  have h3 := srp_ex_cp (rv (E ++ [pos, zero, zero])) rest (rv r) c p d ac k x (a := 2) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st0, srp_st2, ← rv_append] at h3
  have h4 := srp_ex_dr2 (rv (E ++ [pos, zero, zero] ++ r)) rest (rv r) c p d ac k x
  have h5 := srp_ex_em rest [] c p d ac k x (E ++ [pos, zero, zero] ++ r) [sep]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · simp
  · simp only [rv, List.length_reverse, length_flatMap_ic, List.length_cons, List.length_nil]
    omega

theorem mlp_ex_rowL (Z : ℕ) (c p d ac k x : Str) : ∀ (rs : List (List SatSym)) (E : List SatSym),
    (∀ r ∈ rs, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe mlp_rowL (srp_st (rv E) (fpup_code rs) [] c p d ac k x)
      (.norm (srp_st (rv (E ++ mlp_rO rs)) [] [] c p d ac k x)) ((rs.length + 1) * (20 * Z + 30))
  | [], E, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [mlp_rO, fpup_code]) (by simp)
  | r :: rs, E, hr => by
    have hr1 := hr r List.mem_cons_self
    obtain ⟨b, M', hbm⟩ := mlp_code_cons r rs
    have hB := mlp_ex_rowB c p d ac k x r (fpup_code rs) E hr1.1
    rw [← fpup_code_cons] at hB
    have h1 := tpp_ex_pk _ (k := 1) hbm hB
    have ih := mlp_ex_rowL Z c p d ac k x rs (E ++ (pos :: zero :: zero :: r ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm h1 ih).cast ?_ ?_
    · simp [mlp_rO, List.append_assoc]
    · have := hr1.2
      simp only [List.length_cons]
      nlinarith

/-! ## The main phase -/

def mlp_main : Cmd :=
  .seq (copyVia 2 4 3) (.seq (drain 2) (.seq fpup_rdRow (.seq (copyVia 2 6 3) (.seq (drain 2)
  (.seq (copyVia 1 5 3) (.seq mlp_cnt (.seq (copyVia 5 1 3) (.seq (drain 5)
  (.seq (pushList 8 (rv (uRow 2))) (.seq (copyVia 4 8 3) (.seq mlp_sub
  (.seq (ptp_un [zero]) (.seq (ptp_em [sep, sep, pos, sep, pos, sep]) (.seq (copyVia 4 8 3)
  (.seq (ptp_un [sep]) mlp_rowL)))))))))))))))

/-- The printed instance. -/
def mlp_out (u kr : List SatSym) (rs : List (List SatSym)) : List SatSym :=
  (List.replicate (u.length + rs.length + 2 - kr.length) zero :: mlG u.length rs).flatMap
    (· ++ [sep])

theorem mlp_out_eq (u kr : List SatSym) (rs : List (List SatSym)) :
    mlp_out u kr rs = [] ++ (List.replicate (u.length + (2 + rs.length) - kr.length) [zero]).flatten
      ++ [sep, sep, pos, sep, pos, sep] ++ (List.replicate u.length [sep]).flatten ++ mlp_rO rs := by
  simp only [mlp_out, mlG, mlp_rO, List.flatMap_cons, List.flatMap_append, ptp_flat_rep1,
    ← ptp_rep_nil, List.nil_append, List.append_assoc]
  rw [show u.length + (2 + rs.length) = u.length + rs.length + 2 by omega]
  simp [ptp_rep_nil, ptp_flat_rep1]

set_option maxHeartbeats 1000000 in
theorem mlp_ex_main (Z : ℕ) (u kr : List SatSym) (rs : List (List SatSym))
    (hu : u.length ≤ Z) (hkr : sep ∉ kr ∧ kr.length ≤ Z) (hrs : ∀ r ∈ rs, sep ∉ r ∧ r.length ≤ Z)
    (hm : rs.length ≤ Z) :
    ∃ σ', ExecLe mlp_main (srp_st [] (fpup_code (kr :: rs)) (rv (uRow u.length)) [] [] [] [] [] [])
      (.norm σ') (100 * Z + 200 + (rs.length + 1) * (60 * Z + 100)) ∧
      σ' 0 = rv (mlp_out u kr rs) := by
  set N := u.length
  set k := kr.length
  set m := rs.length
  set C := fpup_code rs
  have q1 := srp_ex_cp [] (fpup_code (kr :: rs)) (rv (uRow N)) [] [] [] [] [] [] (a := 2) (b := 4)
    (by decide) (by decide) (by decide)
  simp only [srp_u4, srp_st2, srp_st4, List.append_nil] at q1
  have q2 := srp_ex_dr2 [] (fpup_code (kr :: rs)) (rv (uRow N)) (rv (uRow N)) [] [] [] [] []
  have q3 := fpup_ex_rdRow kr C (srp_st [] (fpup_code (kr :: rs)) [] (rv (uRow N)) [] [] [] [] [])
    hkr.1 (by rw [fpup_code_cons]; rfl)
  rw [srp_u1, srp_u2] at q3
  simp only [srp_st2, List.append_nil] at q3
  have q4 := srp_ex_cp [] C (rv (uRow k)) (rv (uRow N)) [] [] [] [] [] (a := 2) (b := 6)
    (by decide) (by decide) (by decide)
  simp only [srp_u6, srp_st2, srp_st6, List.append_nil] at q4
  have q5 := srp_ex_dr2 [] C (rv (uRow k)) (rv (uRow N)) [] (rv (uRow k)) [] [] []
  have q6 := srp_ex_cp [] C [] (rv (uRow N)) [] (rv (uRow k)) [] [] [] (a := 1) (b := 5)
    (by decide) (by decide) (by decide)
  simp only [srp_u5, srp_st1, srp_st5, List.append_nil] at q6
  have q7 := mlp_ex_cnt Z [] (rv (uRow N)) C (rv (uRow k)) [] [] rs 0 hrs
  simp only [Nat.zero_add] at q7
  rw [show rv (uRow 0) = [] by simp [uRow]] at q7
  have q8 := srp_ex_cp [] [] [] (rv (uRow N)) C (rv (uRow k)) [] (rv (uRow m)) [] (a := 5) (b := 1)
    (by decide) (by decide) (by decide)
  simp only [srp_u1, srp_st1, srp_st5, List.append_nil] at q8
  have q9 := (ExecLe.of (exec_drain 5 C
    (srp_st [] C [] (rv (uRow N)) C (rv (uRow k)) [] (rv (uRow m)) []) rfl)).cast
    (by rw [srp_u5]) le_rfl
  have q10 := (ExecLe.of (exec_pushList 8 (rv (uRow 2))
    (srp_st [] C [] (rv (uRow N)) [] (rv (uRow k)) [] (rv (uRow m)) []))).cast
    (by rw [srp_u8, srp_st8, ← fpup_rv_uRow_add]) le_rfl
  have q11 := srp_ex_cp [] C [] (rv (uRow N)) [] (rv (uRow k)) [] (rv (uRow (2 + m))) []
    (a := 4) (b := 8) (by decide) (by decide) (by decide)
  simp only [srp_u8, srp_st4, srp_st8, ← fpup_rv_uRow_add] at q11
  have q12 := mlp_ex_sub [] C [] (rv (uRow N)) [] [] [] k (N + (2 + m))
  set K := N + (2 + m) - k
  have q13 := ptp_ex_un [zero] C [] (rv (uRow N)) [] [] [] [] K []
  rw [rv_nil] at q13
  set E1 := [] ++ (List.replicate K [zero]).flatten
  have q14 := srp_ex_em C [] (rv (uRow N)) [] [] [] [] [] E1 [sep, sep, pos, sep, pos, sep]
  set E2 := E1 ++ [sep, sep, pos, sep, pos, sep]
  have q15 := srp_ex_cp (rv E2) C [] (rv (uRow N)) [] [] [] [] [] (a := 4) (b := 8)
    (by decide) (by decide) (by decide)
  simp only [srp_u8, srp_st4, srp_st8, List.append_nil] at q15
  have q16 := ptp_ex_un [sep] C [] (rv (uRow N)) [] [] [] [] N E2
  set E3 := E2 ++ (List.replicate N [sep]).flatten
  have q17 := mlp_ex_rowL Z (rv (uRow N)) [] [] [] [] [] rs E3 hrs
  have hall := q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm (q11.seq_norm (q12.seq_norm
    (q13.seq_norm (q14.seq_norm (q15.seq_norm (q16.seq_norm q17)))))))))))))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [fpup_len_rv_uRow, C, fpup_code_cons, List.length_append, length_flatMap_ic,
      List.length_cons, List.length_nil]
    have hC : (fpup_code rs).length ≤ 2 * (m * (Z + 1)) := by
      have : ∀ rs : List (List SatSym), (∀ r ∈ rs, sep ∉ r ∧ r.length ≤ Z) →
          (fpup_code rs).length ≤ 2 * (rs.length * (Z + 1)) := by
        intro rs h
        induction rs with
        | nil => simp [fpup_code]
        | cons r rs ih =>
          rw [fpup_code_cons, List.length_append, length_flatMap_ic]
          have := (h r List.mem_cons_self).2
          have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          simp only [List.length_append, List.length_cons, List.length_nil]
          nlinarith
      exact this rs hrs
    have hK : K ≤ 3 * Z + 2 := by omega
    have hk : k ≤ Z := hkr.2
    nlinarith
  · rw [srp_st0, mlp_out_eq]

/-! ## The whole program -/

def mlp_redCmd : Cmd :=
  .seq srp_pre (.loop (tpp_pk 1 (.seq fpup_rdRow (.seq (tpp_pk 1 mlp_main) .brk))))

theorem mlp_mlT (w : List SatSym) (u kr : List SatSym) (rs : List (List SatSym))
    (h : clauses w = u :: kr :: rs) : mlT w = mlp_out u kr rs := by
  unfold mlT; rw [h]; rfl

set_option maxHeartbeats 1000000 in
theorem mlp_exec_redCmd (x : Str) : ∃ σ', ExecLe mlp_redCmd (init [x]).stk (.norm σ')
    (10000 * (x.length + 2) ^ 2) ∧ σ' 0 = ((mlT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set n := x.length
  have hwx : w.length ≤ n := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have hrows : ∀ r ∈ clauses w, sep ∉ r ∧ r.length ≤ n := fun r hr =>
    ⟨sep_not_mem_clauses w r hr, by
      have := tpp_len_le (clauses w) r hr
      have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
      omega⟩
  have hcl : (clauses w).length ≤ n := by
    have := tpp_cnt_le (clauses w)
    have h2 : ((clauses w).flatMap (· ++ [sep])).length = (trunc w).length := rfl
    omega
  have q0 := srp_ex_pre x
  rcases hrw : clauses w with _ | ⟨u, _ | ⟨kr, rs⟩⟩
  · rw [hrw] at q0
    have h1 : ExecLe (.loop (tpp_pk 1 (.seq fpup_rdRow (.seq (tpp_pk 1 mlp_main) .brk))))
        (srp_st [] (fpup_code []) [] [] [] [] [] [] []) (.norm (srp_st [] (fpup_code []) [] [] [] [] [] [] [])) 2 :=
      ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))
    refine ⟨_, (q0.seq_norm h1).mono ?_, ?_⟩
    · nlinarith
    · unfold mlT; rw [hrw]; rfl
  · rw [hrw] at q0
    obtain ⟨b, M', hbm⟩ := mlp_code_cons u []
    have hu := hrows u (by rw [hrw]; exact List.mem_cons_self)
    have r1 := fpup_ex_rdRow u (fpup_code [])
      (srp_st [] (fpup_code [u]) [] [] [] [] [] [] []) hu.1 (by rw [fpup_code_cons]; rfl)
    rw [srp_u1, srp_u2] at r1
    simp only [srp_st2, List.append_nil] at r1
    have r2 : ExecLe (.seq (tpp_pk 1 mlp_main) .brk)
        (srp_st [] (fpup_code []) (rv (uRow u.length)) [] [] [] [] [] [])
        (.brk (srp_st [] (fpup_code []) (rv (uRow u.length)) [] [] [] [] [] [])) 2 :=
      ExecLe.seq_brk (ExecLe.pop_nil rfl (ExecLe.brk _))
    have h1 := ExecLe.loop_brk (tpp_ex_pk _ (k := 1) hbm (r1.seq_norm r2))
    refine ⟨_, (q0.seq_norm h1).mono ?_, ?_⟩
    · nlinarith
    · unfold mlT; rw [hrw]; rfl
  · rw [hrw] at q0
    rw [hrw] at hrows hcl
    obtain ⟨b, M', hbm⟩ := mlp_code_cons u (kr :: rs)
    have hu := hrows u List.mem_cons_self
    have hkr := hrows kr (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrs : ∀ r ∈ rs, sep ∉ r ∧ r.length ≤ n := fun r hr =>
      hrows r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have hm : rs.length ≤ n := by simp at hcl; omega
    have r1 := fpup_ex_rdRow u (fpup_code (kr :: rs))
      (srp_st [] (fpup_code (u :: kr :: rs)) [] [] [] [] [] [] []) hu.1
      (by rw [fpup_code_cons]; rfl)
    rw [srp_u1, srp_u2] at r1
    simp only [srp_st2, List.append_nil] at r1
    obtain ⟨σ', hM, hσ⟩ := mlp_ex_main n u kr rs hu.2 hkr hrs hm
    obtain ⟨b2, M2, hbm2⟩ := mlp_code_cons kr rs
    have r2 := (tpp_ex_pk _ (k := 1) hbm2 hM).seq_norm (ExecLe.brk σ')
    have h1 := ExecLe.loop_brk (tpp_ex_pk _ (k := 1) hbm (r1.seq_norm r2))
    refine ⟨_, (q0.seq_norm h1).mono ?_, ?_⟩
    · have hu2 := hu.2
      have e1 : (rs.length + 1) * (60 * n + 100) ≤ (n + 1) * (60 * n + 100) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · rw [hσ, mlp_mlT w u kr rs hrw]; rfl

/-- **`mlT` is polynomial-time computable.** -/
theorem mlT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    mlT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mlp_redCmd 0 16 (fun x => mlT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := mlp_exec_redCmd x
      exact ⟨σ', h1.mono (ptp_T_le _), h2⟩)
    mlT (fun t => (congrArg mlT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SET COVER ≤ₚ MAXIMUM LEAF SPANNING TREE**, given the correctness of `mlT`. -/
theorem sc_le_ml_of (h : ∀ x, SCLang x ↔ MLLang (mlT x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SCLang MLLang := by
  obtain ⟨hc⟩ := mlT_computable
  exact ⟨mlT, hc, h⟩

end Pnp.Karp.MaxLeaf
