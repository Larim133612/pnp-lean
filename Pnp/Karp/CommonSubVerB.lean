import Pnp.Karp.CommonSubVerA

/-!
# LARGEST COMMON SUBGRAPH ∈ NP: the whole verifier and its running time
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

def cs_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq phaseA (.seq (trimC 2) (.seq (move 2 25)
    cs_main)))))

/-- The answer of the verifier on `(w, y)`. -/
def cs_res (w : List SatSym) (y : Str) : Bool :=
  cs_resR (clauses w) (clauses (dec y).1) (dec y).2

def cs_Tver (L : ℕ) : ℕ := 4 * cs_TB L

theorem cs_exec_ver (z : Str) :
    ExecLe cs_ver (init [z]).stk (.halt (cs_res (dec z).1 (dec z).2)) (cs_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have hl2 := dec_length y
  set u := (dec y).1
  set y' := (dec y).2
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
  set σ₃ := update (update σ₂ 2 []) 1 ((σ₂ 2).reverse ++ σ₂ 1)
  have hA2 := exec_phaseA y σ₃ (by simp [σ₃, σ₂, σ₁])
  set σ₄ := update (update σ₃ 0 y') 2 ((u.flatMap ic).reverse ++ σ₃ 2)
  have hT2 := exec_trimC_word 2 u σ₄ (by simp [σ₄, σ₃])
  set σ₅ := update σ₄ 2 (((trunc u).flatMap ic).reverse)
  have hM2 := exec_move (a := 2) (b := 25) (by decide) _ σ₅ rfl
  have hσ : update (update σ₅ 2 []) 25 ((σ₅ 2).reverse ++ σ₅ 25) =
      (cs_mk y' (enc (clauses w)) [] [] [] [] [] [] [] [] [] (enc (clauses u)) [] [] []).st := by
    funext j
    by_cases hj : j < 29
    · interval_cases j <;> simp [σ₅, σ₄, σ₃, σ₂, σ₁, he, enc, trunc, cs_mk, cs_S.st, siv_gl,
        cs_S.ex, hv_HS.st]
    · rw [cs_st_big _ _ (by omega)]
      simp [σ₅, σ₄, σ₃, σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega, show j ≠ 25 by omega]
  rw [hσ] at hM2
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hu : (trunc u).length ≤ u.length := length_trunc_le u
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have heu : (enc (clauses u)).length = 2 * (trunc u).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hR := cs_ex_main (clauses w) (clauses u) y' (sep_not_mem_clauses w)
    (sep_not_mem_clauses u) z.length (by omega) (by omega) (by omega)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have htl2 : (σ₅ 2).length = 2 * (trunc u).length := by
    simp only [σ₅, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hTB := cs_TB_ge z.length
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hA2.seq_norm (hT2.seq_norm
    ((ExecLe.of hM2).seq_norm hR)))))).cast rfl ?_
  rw [htl, htl2]
  unfold cs_Tver
  omega

theorem cs_Tver_le (n : ℕ) : cs_Tver n ≤ tb 20 n := by
  unfold cs_Tver cs_TB tb
  have h16 : 2 ^ 16 ≤ (n + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  have e : (n + 2) ^ 20 = (n + 2) ^ 16 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 40000 ≤ (n + 2) ^ 16 := le_trans (by norm_num) h16
  nlinarith [Nat.zero_le ((n + 2) ^ 4)]

end Pnp.Karp.CommonSub
