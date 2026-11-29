import Pnp.Karp.BipCDS
import Pnp.Karp.BipDSVerB
import Pnp.Karp.ConnDSVerE

/-!
# bipartite CONNECTED DOMINATING SET ∈ NP: the whole verifier

`bcv_ver` runs the colouring check `bdv_chk` of the bipartite DOMINATING SET verifier
(`Pnp/Karp/BipDSVerB.lean`) on the first `n` certificate bits, clears the colours (stack `11`)
and then runs the main part `cdv_main` of the CONNECTED DOMINATING SET verifier
(`Pnp/Karp/ConnDSVerB.lean`) on the rest of the certificate.

`bcv_exec_ver`: it halts with `bcv_vres (dec z).1 (dec z).2` within `cdv_Tver |z|` steps.
-/

namespace Pnp.Karp.BipCDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.BipDS Pnp.Karp.KCenter
  Pnp.Karp.ConnDS

def bcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq bdv_chk (.seq (drain 11) cdv_main))))

/-- The answer of the verifier on `(w, y)`. -/
def bcv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | _ :: rows => bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) &&
      cdv_vres w (y.drop rows.length)

theorem bcv_st_eq (R Q C : Str) :
    update (bdv_st R Q [] C [] [] []) 11 [] = kcv_st R Q [] [] [] [] [] [] [] [] [] [] := by
  funext j
  by_cases h : j < 15
  · interval_cases j <;> rfl
  · simp only [update_apply, bdv_st, kcv_st]
    repeat rw [if_neg (by omega)]

theorem bcv_exec_ver (z : Str) :
    ExecLe bcv_ver (init [z]).stk (.halt (bcv_vres (dec z).1 (dec z).2)) (cdv_Tver z.length) := by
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
  have hsq : z.length + 2 ≤ (z.length + 2) ^ 2 := by nlinarith
  unfold bcv_ver
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (bdv_ex_chkNil y))).cast
      (by simp [bcv_vres, hcw]) ?_
    simp only [htl, cdv_Tver]; omega
  · rw [hcw] at hsum hsep hpre
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hC := bdv_ex_chk y kr rows hsep
    set C := hsv_pad y rows.length
    by_cases hok : bdv_ok C rows C = true
    · have hok' : bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = true := hok
      rw [if_pos hok] at hC
      have hD := cdv_ex_tail w (y.drop rows.length)
      rw [hcw] at hD
      have hDr := exec_drain 11 C (bdv_st (y.drop rows.length) (enc (kr :: rows)) [] C [] [] [])
        rfl
      rw [bcv_st_eq] at hDr
      have hyd : (y.drop rows.length).length ≤ y.length := by simp
      have hp2 : (y.drop rows.length).length + (trunc w).length + 2 ≤ z.length + 2 := by omega
      have hp3 := Nat.pow_le_pow_left hp2 2
      have hCl : C.length = rows.length := hsv_pad_length _ _
      refine (hpre _ _ _ (hC.seq_norm ((ExecLe.of hDr).seq_norm hD))).cast
        (by simp [bcv_vres, hcw, hok']) ?_
      simp only [htl, cdv_Tver, hCl]
      omega
    · have hok' : bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = false := by
        simpa using hok
      rw [if_neg hok] at hC
      refine (hpre _ _ _ (ExecLe.seq_halt hC)).cast (by simp [bcv_vres, hcw, hok']) ?_
      simp only [htl, cdv_Tver]; omega

end Pnp.Karp.BipCDS
