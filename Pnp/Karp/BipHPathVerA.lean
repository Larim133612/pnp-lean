import Pnp.Karp.BipHPath
import Pnp.Karp.BipHamVerB
import Pnp.Karp.HPathVer

/-!
# bipartite HAMILTONIAN PATH ∈ NP: the whole verifier

`bpv_ver` parses its input as `pv2_ver` does (`Pnp/Karp/HPathVer.lean`), runs the colouring
check `bhv_chk` (`Pnp/Karp/BipHamVerA.lean`), then the HAMILTONIAN PATH verifier proper
(`pv2_pre`, `pv2_mainL`).  `bpv_exec_ver`: it halts with `bpv_vres (dec z).1 (dec z).2` within
`bhv_Tver |z|` steps.
-/

namespace Pnp.Karp.BipHPath

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.BipHam

def bpv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq bhv_chk (.seq pv2_pre pv2_mainL))))

/-- The answer of the verifier on `(w, y)`. -/
def bpv_vres (w : List SatSym) (y : Str) : Bool := bhv_cres (clauses w) y && pv2_vres w y

theorem bpv_exec_ver (z : Str) :
    ExecLe bpv_ver (init [z]).stk (.halt (bpv_vres (dec z).1 (dec z).2)) (bhv_Tver z.length) := by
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
  have hM := exec_move (a := 2) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 1 ((σ₂ 2).reverse ++ σ₂ 1) =
      (hv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hR := pv2_ex_run (clauses w) y z.length (by omega) (sep_not_mem_clauses w)
  have hC := bhv_ex_chk (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hb := hv_bound z.length (clauses w).length (trunc w).length
    ((clauses w).map List.length).sum (by omega) (by omega) (by omega)
  have hc := bhv_bound z.length (clauses w).length (trunc w).length
    ((clauses w).map List.length).sum y.length (by omega) (by omega) (by omega) (by omega)
  have key : ∀ T₀, T₀ ≤ hv_Tver z.length →
      T₀ + bhv_Tc (clauses w).length (enc (clauses w)).length y.length
        (hv_Tsc (clauses w).length (clauses w)) ≤ bhv_Tver z.length := by
    intro T₀ h
    rw [hv_Tsc_eq, hen]
    unfold hv_Tver at h
    unfold bhv_Tver
    omega
  cases hcr : bhv_cres (clauses w) y
  · rw [if_neg (by simp [hcr])] at hC
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (ExecLe.seq_halt hC)))).cast
      (by simp [bpv_vres, hcr]) ?_
    have := key ((3 * z.length + 4) + (4 * z.length + 6) + (2 * (2 * (trunc w).length) + 2))
      (by omega)
    simp only [htl]
    omega
  · rw [if_pos hcr] at hC
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hC.seq_norm hR)))).cast
      (by simp [bpv_vres, hcr, pv2_vres]) ?_
    have := key ((3 * z.length + 4) + (4 * z.length + 6) + (2 * (2 * (trunc w).length) + 2) +
      (10 * (2 * (trunc w).length) + 60 * (clauses w).length + 3 * z.length + 70 +
      (clauses w).length * (80 * (clauses w).length + 10 * (2 * (trunc w).length) +
      2 * (10 * ((clauses w).map List.length).sum + (clauses w).length *
      (7 * (clauses w).length + 20) + 2 * (clauses w).length + 8) + 80 + 1))) hb
    rw [hv_Tsc_eq]
    simp only [hv_Tb, htl, hen]
    rw [hv_Tsc_eq, hen] at this
    omega

end Pnp.Karp.BipHPath
