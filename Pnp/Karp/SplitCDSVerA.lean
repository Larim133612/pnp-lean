import Pnp.Karp.SplitCDS
import Pnp.Karp.SplitDSVerB
import Pnp.Karp.ConnDSVerE

/-!
# split CONNECTED DOMINATING SET ∈ NP: the whole verifier

`scv_ver` runs the split check `sdv_chk` of the split DOMINATING SET verifier
(`Pnp/Karp/SplitDSVerB.lean`) on the first `n` certificate bits and then the main part
`cdv_main` of the CONNECTED DOMINATING SET verifier (`Pnp/Karp/ConnDSVerB.lean`) on the rest.

`scv_exec_ver`: it halts with `scv_vres (dec z).1 (dec z).2` within `scv_Tver |z|` steps.
-/

namespace Pnp.Karp.SplitCDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.SplitDS
  Pnp.Karp.KCenter Pnp.Karp.ConnDS

def scv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq sdv_chk cdv_main)))

/-- The answer of the verifier on `(w, y)`. -/
def scv_vres (w : List SatSym) (y : Str) : Bool :=
  sdv_cres (clauses w) y && cdv_vres w (y.drop ((clauses w).length - 1))

/-- Time bound of the verifier. -/
def scv_Tver (L : ℕ) : ℕ := 3000 * (L + 2) ^ 4

theorem scv_s0_st (y Q : Str) :
    (sdv_s0 y Q).st = kcv_st y Q [] [] [] [] [] [] [] [] [] [] := by
  rw [sdv_s0_st, kcv_st_nil]

theorem scv_exec_ver (z : Str) :
    ExecLe scv_ver (init [z]).stk (.halt (scv_vres (dec z).1 (dec z).2)) (scv_Tver z.length) := by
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
      (sdv_s0 y (enc (clauses w))).st := by
    rw [sdv_s0_st]
    funext j
    simp only [σ₂, σ₁, dsv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (sdv_s0 y (enc (clauses w))).st r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hC := sdv_ex_chk (clauses w) y hsep
  have hb := sdv_bound z.length ((clauses w).length - 1) (clauses w).length
    ((clauses w).map List.length).sum (enc (clauses w)).length (by omega) (by omega) (by omega)
    (by omega)
  rw [← hv_Tsc_eq] at hb
  have hP2 : 2 * (z.length + 2) ≤ (z.length + 2) ^ 4 := by
    have : (z.length + 2) ^ 1 ≤ (z.length + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 * (z.length + 2) ≤ (z.length + 2) * (z.length + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hP24 : (z.length + 2) ^ 2 ≤ (z.length + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold scv_ver
  by_cases hok : sdv_cres (clauses w) y = true
  · rw [if_pos hok] at hC
    have hD := cdv_ex_tail w (y.drop ((clauses w).length - 1))
    rw [← scv_s0_st] at hD
    have hyd : (y.drop ((clauses w).length - 1)).length ≤ y.length := by simp
    have hp2 : (y.drop ((clauses w).length - 1)).length + (trunc w).length + 2 ≤ z.length + 2 := by
      omega
    have hp3 := Nat.pow_le_pow_left hp2 2
    refine (hpre _ _ _ (hC.seq_norm hD)).cast (by simp [scv_vres, hok]) ?_
    simp only [htl, scv_Tver]
    rw [hen] at hb ⊢
    omega
  · rw [if_neg hok] at hC
    refine (hpre _ _ _ (ExecLe.seq_halt hC)).cast (by simp [scv_vres, hok]) ?_
    simp only [htl, scv_Tver]
    rw [hen] at hb ⊢
    omega

theorem scv_Tver_le (n : ℕ) : scv_Tver n ≤ tb 16 n := by
  unfold scv_Tver tb
  have h12 : 2 ^ 12 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
  have e : (n + 2) ^ 16 = (n + 2) ^ 12 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 3000 ≤ (n + 2) ^ 12 := le_trans (by norm_num) h12
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.SplitCDS
