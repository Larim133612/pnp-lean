import Pnp.Karp.BipTDS
import Pnp.Karp.BipDSVerB
import Pnp.Karp.TotDSVerA

/-!
# bipartite TOTAL DOMINATING SET ∈ NP: the whole verifier

`btv_ver` is the bipartite DOMINATING SET verifier `bdv_ver` (`Pnp/Karp/BipDSVerB.lean`) with
the DOMINATING SET tail replaced by the TOTAL DOMINATING SET tail `btv_tdsTail` (the tail of
`tdv_ver`, `Pnp/Karp/TotDSVerA.lean`): colouring check on the first `n` certificate bits, then
the TOTAL DOMINATING SET check on the rest.

`btv_exec_ver`: it halts with `btv_vres (dec z).1 (dec z).2` within `bdv_Tver |z|` steps.
-/

namespace Pnp.Karp.BipTDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.BipDS Pnp.Karp.TotDS

/-! ## The rest of the TOTAL DOMINATING SET verifier -/

def btv_tdsTail : Cmd :=
  .seq dsv_bL (.seq dsv_aL (.seq (move 7 3) (.seq (move 5 4) (.seq (move 10 6) dsv_mL))))

theorem btv_ex_tdsTail (w : List SatSym) (y : Str) :
    ExecLe btv_tdsTail (dsv_st y (enc (clauses w)) [] [] [] [] [] [] [])
      (.halt (tdv_vres w y)) (50 * (trunc w).length + 40) := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  unfold tdv_vres btv_tdsTail
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · exact (ExecLe.seq_halt (dsv_ex_bdEnd y [] [] [] [] [] [] [])).cast rfl (by omega)
  · rw [hcw] at hsum hsep
    rw [enc_cons]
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
      refine this.cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      simp only [List.length_reverse, hPl, hEl]
      omega
    · rw [if_neg hc] at h1
      have := hB.seq_norm (ExecLe.seq_halt
        (d := (move 7 3).seq ((move 5 4).seq ((move 10 6).seq dsv_mL))) h1)
      refine this.cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      omega

theorem btv_ok_tdsTail : SubIso.siv_ok 11 btv_tdsTail = true := by decide

/-! ## The whole verifier -/

def btv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq bdv_chk btv_tdsTail)))

/-- The answer of the verifier on `(w, y)`. -/
def btv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | _ :: rows => bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) &&
      tdv_vres w (y.drop rows.length)

theorem btv_exec_ver (z : Str) :
    ExecLe btv_ver (init [z]).stk (.halt (btv_vres (dec z).1 (dec z).2)) (bdv_Tver z.length) := by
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
      bdv_st y (enc (clauses w)) [] [] [] [] [] := by
    funext j
    simp only [σ₂, σ₁, bdv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (bdv_st y (enc (clauses w)) [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  unfold btv_ver
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (bdv_ex_chkNil y))).cast
      (by simp [btv_vres, hcw]) ?_
    simp only [htl, bdv_Tver]; omega
  · rw [hcw] at hsum hsep hpre
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hC := bdv_ex_chk y kr rows hsep
    set C := hsv_pad y rows.length
    by_cases hok : bdv_ok C rows C = true
    · have hok' : bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = true := hok
      rw [if_pos hok] at hC
      have hD := btv_ex_tdsTail w (y.drop rows.length)
      rw [hcw] at hD
      have hD' := SubIso.siv_frameLe (fun j => if j = 11 then C else []) btv_ok_tdsTail hD
      rw [← bdv_st_gl] at hD'
      refine (hpre _ _ _ (hC.seq_norm hD')).cast (by simp [btv_vres, hcw, hok', SubIso.siv_glR])
        ?_
      simp only [htl, bdv_Tver]; omega
    · have hok' : bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = false := by
        simpa using hok
      rw [if_neg hok] at hC
      refine (hpre _ _ _ (ExecLe.seq_halt hC)).cast (by simp [btv_vres, hcw, hok']) ?_
      simp only [htl, bdv_Tver]; omega

end Pnp.Karp.BipTDS
