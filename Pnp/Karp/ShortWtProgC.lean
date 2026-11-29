import Pnp.Karp.ShortWtProgB

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH reduction program, stage 2: the whole program

`swp_redB` (`lgp_wrap` of M-LONGEST): count the rows, copy the word to stacks `3` and `4`,
print the first row twice, the empty row and `zr n`, then the item loop `swp_outer`.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Longest

/-! ## The whole program -/

theorem swp_ex_copy3 {W Q o : Str} (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (copyVia 2 3 11) (st2 W [] Q o v) (.norm (st2 W W Q o v)) (5 * W.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _
    (by rw [st2_reg (by norm_num), hv]; rfl))).cast ?_ (by simp)
  rw [st2_2, st2_3, List.append_nil, upd2_3]

def swp_mainB : Cmd :=
  .seq csp_nl (.seq (copyVia 2 4 11) (.seq (copyVia 2 3 11) (.seq (swp_row 3) (.seq (swp_row 4)
    (.seq (emL [sep]) (.seq (copyVia 8 9 11) (.seq (.pop 9 .skip .skip .skip)
    (.seq (csp_line 9 zero) swp_outer))))))))

def swp_redB : Cmd := lgp_wrap swp_mainB

set_option maxHeartbeats 1600000 in
theorem swp_exec_redB (x : Str) : ∃ σ', ExecLe swp_redB (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((swp_G (FunBridge.dec2 x)).flatMap ic).reverse := by
  set u := FunBridge.dec2 x
  set rows := clauses u
  set L := trunc u
  set W := L.flatMap ic
  set c := rows.length
  set as := rows.tail
  set h := rows.headD []
  have hwx : u.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ u.length := length_trunc_le u
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hsep : ∀ r ∈ rows, sep ∉ r := sep_not_mem_clauses u
  have hsum : (rows.map List.length).sum + rows.length = L.length := sum_length_le _
  have hcL : c ≤ L.length := by omega
  have has : as.length = c - 1 := List.length_tail
  have hmem : ∀ r ∈ rows, r.length ≤ L.length := by
    intro r hr
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hr)
    omega
  have hhL : h.length ≤ L.length := by
    rcases hr : rows with _ | ⟨r, rs⟩
    · simp [h, hr]
    · simp only [h, hr, List.headD_cons]; exact hmem r (by simp [hr])
  have hLfl : L = swp_fl rows := rfl
  have m1 := csp_ex_nl (W := W) (O := []) (rv []) L (fun _ => 0)
  rw [lgp_cnt_trunc] at m1
  set va := update (fun _ : ℕ => (0 : ℕ)) 8 c
  have m1' : ExecLe csp_nl (st2 W [] W (rv []) fun _ => 0) (.norm (st2 W [] [] (rv []) va))
      (4 * L.length + 2) := m1.cast (by simp [va, c, rows]) le_rfl
  have m2 := ex_copyW (W := W) (O := []) (rv []) va (by simp [va])
  have m3 := swp_ex_copy3 (W := W) (Q := W) (o := rv []) va (by simp [va])
  have m4 := swp_ex_row3 (W := W) (Q := W) va [] rows hsep
  rw [← hLfl] at m4
  have m5 := swp_ex_row4 (W := W) (O := (swp_fl rows.tail).flatMap ic) va ([] ++ h ++ [sep])
    rows hsep
  rw [← hLfl] at m5
  have m6 := ex_emL (W := W) (O := (swp_fl as).flatMap ic) (Q := (swp_fl as).flatMap ic) [sep]
    ([] ++ h ++ [sep] ++ h ++ [sep]) va
  set E0 := [] ++ h ++ [sep] ++ h ++ [sep] ++ [sep]
  have m7 := ex_copy_reg (W := W) (O := (swp_fl as).flatMap ic) (Q := (swp_fl as).flatMap ic)
    (a := 8) (b := 9) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (rv E0) va
    (by simp [va])
  set vb := update va 9 (c - 1)
  have m8 := lgp_ex_dec (W := W) (O := (swp_fl as).flatMap ic) (Q := (swp_fl as).flatMap ic)
    (o := rv E0) (r := 9) (by norm_num) (update va 9 (va 9 + va 8))
  have e8 : update (update va 9 (va 9 + va 8)) 9 (update va 9 (va 9 + va 8) 9 - 1) = vb := by
    simp [vb, va]
  rw [e8] at m8
  have m9 := csp_ex_line (W := W) (O := (swp_fl as).flatMap ic) (Q := (swp_fl as).flatMap ic)
    (a := 9) (by norm_num) (by norm_num) (by norm_num) zero vb (c - 1) (by simp [vb])
    (by simp [vb, va]) (by simp [vb, va]) E0
  obtain ⟨v', m10⟩ := swp_ex_outer (W := W) (c - 1) (2 * x.length + 1) as 0
    (E0 ++ List.replicate (c - 1) zero ++ [sep]) vb
    (fun r hr => hsep r (List.mem_of_mem_tail hr))
    (fun r hr => by have := hmem r (List.mem_of_mem_tail hr); omega)
    (by omega) (by simp [vb, va]) (by simp [vb, va])
    (by
      rcases hr : rows with _ | ⟨r, rs⟩
      · left; simp [as, hr]
      · right; have : c = rs.length + 1 := by simp [c, hr]
        simp [vb, va]; omega)
    (by simp [vb, has]) (by simp [vb, va])
  have mm := m1'.seq_norm (m2.seq_norm (m3.seq_norm (m4.seq_norm (m5.seq_norm (m6.seq_norm
    (m7.seq_norm (m8.seq_norm (m9.seq_norm m10))))))))
  refine ⟨_, (lgp_ex_wrap x swp_mainB _ _ mm).mono ?_, ?_⟩
  · have h8 : va 8 = c := by simp [va]
    simp only [h8, hW, List.length_cons, List.length_nil]
    have a1 : as.length ≤ x.length := by omega
    have a2 : as.length * (80 * (2 * x.length + 1) + 121) ≤
        x.length * (80 * (2 * x.length + 1) + 121) := Nat.mul_le_mul_right _ a1
    nlinarith
  · simp only [st2_1, rv]
    congr 2
    simp [swp_G, E0, swp_fl, zr, h, as, rows, u, has, c]

/-- **`swp_G` is polynomial-time computable.** -/
theorem swp_G_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    swp_G) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    swp_redB 1 10 (fun x => swp_G (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := swp_exec_redB x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    swp_G (fun t => (congrArg swp_G (FunBridge.dec2_flatMap_ic t)).symm)

end Pnp.Karp.ShortWt
