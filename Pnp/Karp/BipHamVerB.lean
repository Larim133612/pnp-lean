import Pnp.Karp.BipHamVerA

/-!
# Bipartite HAMILTONIAN CYCLE ∈ NP: the whole verifier

`bhv_ver` parses its input as `hv_ver` does (`Pnp/Karp/HamVer.lean`), runs the colouring check
`bhv_chk` (`Pnp/Karp/BipHamVerA.lean`), then the HAMILTONIAN CYCLE verifier proper
(`hv_pre`, `hv_mainL`).  `bhv_exec_ver`: it halts with `bhv_vres (dec z).1 (dec z).2` within
`bhv_Tver |z|` steps.
-/

namespace Pnp.Karp.BipHam

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

def bhv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq bhv_chk (.seq hv_pre hv_mainL))))

/-- The answer of the verifier on `(w, y)`. -/
def bhv_vres (w : List SatSym) (y : Str) : Bool := bhv_cres (clauses w) y && hv_vres w y

/-- Time bound of the verifier. -/
def bhv_Tver (L : ℕ) : ℕ := 300 * (L + 2) ^ 3

theorem bhv_bound (L n t S Ly : ℕ) (hn : n ≤ L) (ht : t ≤ L) (hS : S ≤ L) (hy : Ly ≤ L) :
    bhv_Tc n (2 * t) Ly (10 * S + n * (7 * n + 20) + 2 * n + 8) ≤ 100 * (L + 2) ^ 3 := by
  unfold bhv_Tc
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  nlinarith

theorem bhv_exec_ver (z : Str) :
    ExecLe bhv_ver (init [z]).stk (.halt (bhv_vres (dec z).1 (dec z).2)) (bhv_Tver z.length) := by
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
  have hR := hv_ex_run (clauses w) y z.length (by omega) (sep_not_mem_clauses w)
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
      (by simp [bhv_vres, hcr]) ?_
    have := key ((3 * z.length + 4) + (4 * z.length + 6) + (2 * (2 * (trunc w).length) + 2))
      (by omega)
    simp only [htl]
    omega
  · rw [if_pos hcr] at hC
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hC.seq_norm hR)))).cast
      (by simp [bhv_vres, hcr, hv_vres]) ?_
    have := key ((3 * z.length + 4) + (4 * z.length + 6) + (2 * (2 * (trunc w).length) + 2) +
      (10 * (2 * (trunc w).length) + 60 * (clauses w).length + 3 * z.length + 70 +
      (clauses w).length * (80 * (clauses w).length + 10 * (2 * (trunc w).length) +
      2 * (10 * ((clauses w).map List.length).sum + (clauses w).length *
      (7 * (clauses w).length + 20) + 2 * (clauses w).length + 8) + 80 + 1))) hb
    rw [hv_Tsc_eq]
    simp only [hv_Tb, htl, hen]
    rw [hv_Tsc_eq, hen] at this
    omega

theorem bhv_Tver_le (n : ℕ) : bhv_Tver n ≤ tb 12 n := by
  unfold bhv_Tver tb
  have h9 : 2 ^ 9 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have e : (n + 2) ^ 12 = (n + 2) ^ 9 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 300 ≤ (n + 2) ^ 9 := le_trans (by norm_num) h9
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.BipHam
