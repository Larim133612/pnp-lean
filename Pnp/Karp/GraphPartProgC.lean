import Pnp.Karp.GraphPartProgB

/-!
# The GRAPH PARTITIONING reduction program, part C: the row loops

State `gst` (`Pnp/Karp/GraphPartProgA.lean`).

* `gpp_sumL`: read all rows; the last one stays in the buffer (stack `2`), the lengths of the
  others are added to the counter on stack `4`;
* `gpp_itL`: read all rows; for each one but the last, turn it into the counter on stack `10`
  and run the outer pair loop `gpp_pe` (`Pnp/Karp/GraphPartProgB.lean`), which prints the
  pairs inside the group of the row.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.Partition Pnp.Karp.SeqRD

theorem gpp_code_ne (r : List SatSym) (rows : List (List SatSym)) :
    ∃ b M', fpup_code (r :: rows) = b :: M' := by
  rw [fpup_code_cons]
  rcases r with _ | ⟨s, r⟩
  · exact ⟨_, _, rfl⟩
  · cases s <;> exact ⟨_, _, rfl⟩

/-! ## Summing the row lengths -/

def gpp_sumL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 (gpp_h 2 4)))

theorem gpp_ex_sumL (Z : ℕ) (o s1 s2 s3 x r1 c q r2 : Str) :
    ∀ (rows : List (List SatSym)) (m : ℕ), (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe gpp_sumL (gst o (fpup_code rows) [] (List.replicate m false) s1 s2 s3 x r1 c q r2)
      (.norm (gst o [] (rv (uRow (rows.getLastD []).length))
        (List.replicate ((rows.dropLast.map List.length).sum + m) false) s1 s2 s3 x r1 c q r2))
      ((rows.length + 1) * (10 * Z + 20))
  | [], m, _ => by
    have h1 := fpup_ex_rdRow_nil
      (gst o (fpup_code []) [] (List.replicate m false) s1 s2 s3 x r1 c q r2) rfl
    have h2 : ExecLe (tpp_pk 1 (gpp_h 2 4))
        (gst o (fpup_code []) [] (List.replicate m false) s1 s2 s3 x r1 c q r2)
        (.brk (gst o (fpup_code []) [] (List.replicate m false) s1 s2 s3 x r1 c q r2)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [fpup_code, uRow]
  | [r], m, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := fpup_ex_rdRow r [] (gst o (fpup_code [r]) [] (List.replicate m false) s1 s2 s3 x
      r1 c q r2) hr1.1 (by simp [fpup_code])
    simp only [gst_u1, gst_u2, gst2, List.append_nil] at h1
    have h2 : ExecLe (tpp_pk 1 (gpp_h 2 4))
        (gst o [] (rv (uRow r.length)) (List.replicate m false) s1 s2 s3 x r1 c q r2)
        (.brk (gst o [] (rv (uRow r.length)) (List.replicate m false) s1 s2 s3 x r1 c q r2)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp
    · simp only [List.length_cons, List.length_nil]; nlinarith [hr1.2]
  | r :: r' :: rs, m, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := fpup_ex_rdRow r (fpup_code (r' :: rs))
      (gst o (fpup_code (r :: r' :: rs)) [] (List.replicate m false) s1 s2 s3 x r1 c q r2) hr1.1
      (by rw [fpup_code_cons]; rfl)
    simp only [gst_u1, gst_u2, gst2, List.append_nil] at h1
    obtain ⟨bb, M', hbm⟩ := gpp_code_ne r' rs
    have hh := gpp_ex_h (a := 2) (d := 4) (by decide) _
      (gst o (fpup_code (r' :: rs)) (rv (uRow r.length)) (List.replicate m false) s1 s2 s3 x r1
        c q r2) rfl
    simp only [gst_u2, gst_u4, gst4, gst2, fpup_len_rv_uRow, List.replicate_append_replicate,
      Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)] at hh
    have h2 := tpp_ex_pk (gst o (fpup_code (r' :: rs)) (rv (uRow r.length))
      (List.replicate m false) s1 s2 s3 x r1 c q r2) (k := 1) hbm hh
    have ih := gpp_ex_sumL Z o s1 s2 s3 x r1 c q r2 (r' :: rs) (r.length + m)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · congr 2
      · simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons, List.map_dropLast]
        congr 1; omega
    · have := hr1.2
      simp only [fpup_len_rv_uRow, List.length_cons] at this ⊢
      nlinarith

/-! ## The item loop -/

def gpp_itL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 (.seq (gpp_h 2 10) gpp_pe)))

/-- The time bound of one round of the item loop. -/
def gpp_Tit (Z : ℕ) : ℕ := Z * ((Z + 1) * (20 * Z + 50) + 30 * Z + 40) + 10 * Z + 20

theorem gpp_ex_itL (Z : ℕ) (n s1 s2 s3 x : Str) :
    ∀ (rows : List (List SatSym)) (o : ℕ) (E : List SatSym),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) → o + (rows.dropLast.map List.length).sum ≤ Z →
    ExecLe gpp_itL (gst (rv E) (fpup_code rows) [] n s1 s2 s3 x (rv (uRow o)) [] [] [])
      (.norm (gst (rv (E ++ gpp_grO o rows.dropLast)) [] (rv (uRow (rows.getLastD []).length))
        n s1 s2 s3 x (rv (uRow (o + (rows.dropLast.map List.length).sum))) [] [] []))
      ((rows.length + 1) * gpp_Tit Z)
  | [], o, E, _, _ => by
    have h1 := fpup_ex_rdRow_nil
      (gst (rv E) (fpup_code []) [] n s1 s2 s3 x (rv (uRow o)) [] [] []) rfl
    have h2 : ExecLe (tpp_pk 1 (.seq (gpp_h 2 10) gpp_pe))
        (gst (rv E) (fpup_code []) [] n s1 s2 s3 x (rv (uRow o)) [] [] [])
        (.brk (gst (rv E) (fpup_code []) [] n s1 s2 s3 x (rv (uRow o)) [] [] [])) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp [gpp_Tit])
    simp [fpup_code, uRow, gpp_grO]
  | [r], o, E, hr, _ => by
    have hr1 := hr r List.mem_cons_self
    have h1 := fpup_ex_rdRow r [] (gst (rv E) (fpup_code [r]) [] n s1 s2 s3 x (rv (uRow o))
      [] [] []) hr1.1 (by simp [fpup_code])
    simp only [gst_u1, gst_u2, gst2, List.append_nil] at h1
    have h2 : ExecLe (tpp_pk 1 (.seq (gpp_h 2 10) gpp_pe))
        (gst (rv E) [] (rv (uRow r.length)) n s1 s2 s3 x (rv (uRow o)) [] [] [])
        (.brk (gst (rv E) [] (rv (uRow r.length)) n s1 s2 s3 x (rv (uRow o)) [] [] [])) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [gpp_grO]
    · simp only [List.length_cons, List.length_nil, gpp_Tit]; have := hr1.2; omega
  | r :: r' :: rs, o, E, hr, ho => by
    have hr1 := hr r List.mem_cons_self
    simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons] at ho
    have h1 := fpup_ex_rdRow r (fpup_code (r' :: rs))
      (gst (rv E) (fpup_code (r :: r' :: rs)) [] n s1 s2 s3 x (rv (uRow o)) [] [] []) hr1.1
      (by rw [fpup_code_cons]; rfl)
    simp only [gst_u1, gst_u2, gst2, List.append_nil] at h1
    obtain ⟨bb, M', hbm⟩ := gpp_code_ne r' rs
    have hh := gpp_ex_h (a := 2) (d := 10) (by decide) _
      (gst (rv E) (fpup_code (r' :: rs)) (rv (uRow r.length)) n s1 s2 s3 x (rv (uRow o)) [] []
        []) rfl
    simp only [gst_u2, gst_u10, gst10, gst2, fpup_len_rv_uRow, List.append_nil,
      Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)] at hh
    have hp := gpp_ex_pe (fpup_code (r' :: rs)) [] n s1 s2 s3 x Z r.length o E (by omega)
    have h2 := tpp_ex_pk (gst (rv E) (fpup_code (r' :: rs)) (rv (uRow r.length)) n s1 s2 s3 x
      (rv (uRow o)) [] [] []) (k := 1) hbm (hh.seq_norm hp)
    have ih := gpp_ex_itL Z n s1 s2 s3 x (r' :: rs) (o + r.length) (E ++ gpp_peO o r.length)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy)) (by omega)
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons, gpp_grO,
        List.append_assoc, Nat.add_assoc, List.getLastD_cons]
    · have := hr1.2
      have e1 : r.length * ((Z + 1) * (20 * Z + 50) + 30 * Z + 40) ≤
          Z * ((Z + 1) * (20 * Z + 50) + 30 * Z + 40) := Nat.mul_le_mul_right _ this
      simp only [fpup_len_rv_uRow, List.length_cons, gpp_Tit] at this ⊢
      nlinarith

end Pnp.Karp.GraphPart
