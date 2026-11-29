import Pnp.Karp.TotDS
import Pnp.Karp.DomSetVer

/-!
# TOTAL DOMINATING SET ∈ NP: the verifier program

The DOMINATING SET verifier (`Pnp/Karp/DomSetVer.lean`) with one change: after pass 1 the
reversed indicator vector on stack `10` is moved onto the (unused) budget stack `6` instead of
stack `9`, so stack `9` stays empty and the second pass checks, for every row `v`, only
`Dm_v || hit` (a vertex of `D` is not dominated by itself).

`tdv_exec_ver`: the program halts with `tdv_vres (dec z).1 (dec z).2` within
`dsv_Tver |z|` steps.
-/

namespace Pnp.Karp.TotDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-- The answer of the verifier on `(w, y)`. -/
def tdv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => decide ((hsv_pad y rows.length).count true ≤ kr.length) &&
      dsv_go (hsv_pad y rows.length) rows (dsv_dm rows y []) []

def tdv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq dsv_bL (.seq dsv_aL
    (.seq (move 7 3) (.seq (move 5 4) (.seq (move 10 6) dsv_mL)))))))

theorem tdv_exec_ver (z : Str) :
    ExecLe tdv_ver (init [z]).stk (.halt (tdv_vres (dec z).1 (dec z).2))
      (dsv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      dsv_st y (enc (clauses w)) [] [] [] [] [] [] [] := by
    funext j
    simp only [σ₂, σ₁, dsv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (dsv_st y (enc (clauses w)) [] [] [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  unfold tdv_vres tdv_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (dsv_ex_bdEnd y [] [] [] [] [] [] []))).cast rfl ?_
    simp only [htl, dsv_Tver]; omega
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hB := dsv_ex_bd y (enc rows) [] [] [] [] [] [] kr 0 (hsep kr (by simp))
    simp only [List.replicate_zero, Nat.add_zero] at hB
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have h1 := dsv_ex_pass1 rows y [] [] [] [] kr.length hrs
    simp only [List.append_nil] at h1
    set P := hsv_pad y rows.length
    have hPl : P.length = rows.length := hsv_pad_length _ _
    have hEl := dsv_enc_length rows
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    by_cases hc : P.count true ≤ kr.length
    · rw [if_pos hc] at h1
      set σ₃ := dsv_st (y.drop rows.length) [] [] P.reverse
        (List.replicate (kr.length - P.count true) true) (enc rows).reverse
        (dsv_dm rows y []) [] P.reverse
      have hM1 := exec_move (a := 7) (b := 3) (by decide) _ σ₃ rfl
      simp only [σ₃, dsv_u7, dsv_u3, dsv_st_3, dsv_st_7, List.reverse_reverse,
        List.append_nil] at hM1
      have hM2 := exec_move (a := 5) (b := 4) (by decide) _ _ (dsv_st_5 (R := y.drop rows.length)
        (Q := enc rows) (V := []) (W := P.reverse)
        (K := List.replicate (kr.length - P.count true) true) (C := []) (D := dsv_dm rows y [])
        (E := []) (F := P.reverse))
      simp only [dsv_u5, dsv_u4, dsv_st_4, List.reverse_reverse, List.append_nil] at hM2
      have hM3 := exec_move (a := 10) (b := 6) (by decide) _ _ (dsv_st_10
        (R := y.drop rows.length) (Q := enc rows) (V := P) (W := [])
        (K := List.replicate (kr.length - P.count true) true) (C := []) (D := dsv_dm rows y [])
        (E := []) (F := P.reverse))
      simp only [dsv_u10, dsv_u6, dsv_st_6, List.reverse_reverse] at hM3
      have hR := dsv_ex_main (y.drop rows.length) P
        (P ++ List.replicate (kr.length - P.count true) true) rows (dsv_dm rows y []) [] hrs
      have := hB.seq_norm (h1.seq_norm ((ExecLe.of hM1).seq_norm ((ExecLe.of hM2).seq_norm
        ((ExecLe.of hM3).seq_norm hR))))
      refine (hpre _ _ _ this).cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      simp only [htl, dsv_Tver, List.length_reverse, hPl, hEl]
      omega
    · rw [if_neg hc] at h1
      have := hB.seq_norm (ExecLe.seq_halt
        (d := (move 7 3).seq ((move 5 4).seq ((move 10 6).seq dsv_mL))) h1)
      refine (hpre _ _ _ this).cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      simp only [htl, dsv_Tver]
      omega

end Pnp.Karp.TotDS
