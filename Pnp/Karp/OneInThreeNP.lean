import Pnp.Karp.OneInThreeVerB

/-!
# ONE-IN-THREE 3SAT is in NP (official definition)

The checking relation is `oiv_R` (`Pnp/Karp/OneInThreeVer.lean`): the certificate `y` (an
assignment `a = y.getD · false`) makes exactly one literal of every clause true, and every
clause has exactly three literals.  The verifier `oiv_cmd` parses the input as the SAT verifier
(`phaseA`, `move 2 3`) and runs the counting loop `oiv_loop` (`Pnp/Karp/OneInThreeVerB.lean`).
-/

namespace Pnp.Karp.OneInThree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-- The ONE-IN-THREE 3SAT verifier program. -/
def oiv_cmd : Cmd := .seq phaseA (.seq (move 2 3) oiv_loop)

/-- Time bound of the verifier. -/
def oiv_T (n : ℕ) : ℕ := 3 * n + 4 + (2 * n + 2) + (n * (2 * n + 12) + 2)

theorem oiv_exec_cmd (z : Str) :
    ExecLe oiv_cmd (init [z]).stk (.halt (oiv_run (dec z).1 (dec z).2 [] 0 0))
      (oiv_T z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set Y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 Y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₁ rfl
  have hC := oiv_exec_loop Y.length w (update (update σ₁ 2 []) 3 ((σ₁ 2).reverse ++ σ₁ 3)) Y []
    0 0
    (by simp [σ₁, he 3 (by decide), he 2 (by decide)])
    (by simp [σ₁]) (by simp [σ₁, he 5 (by decide)])
    (by simp [σ₁, he 4 (by decide)])
    (by simp [σ₁, he 8 (by decide)]) (by simp)
  refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) hC)).cast rfl ?_
  have hw : (w.flatMap ic).length = 2 * w.length := length_flatMap_ic w
  simp only [σ₁, update_self, List.length_append, List.length_reverse, hw, he 2 (by decide),
    List.length_nil, oiv_T]
  have : w.length ≤ z.length := by omega
  have : Y.length ≤ z.length := by omega
  nlinarith

theorem oiv_T_le (n : ℕ) : oiv_T n ≤ tb 4 n := by
  unfold oiv_T tb
  have h4 : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (n + 2) ^ 4 = (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
  nlinarith

/-- **ONE-IN-THREE 3SAT ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem oi_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      OILang := by
  classical
  have hrun := fun z => ((oiv_exec_cmd z).mono (oiv_T_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg oiv_cmd) (tb 4 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg oiv_cmd, 4, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) oiv_R := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
    rw [oiv_run_eq y w y [] 0 0 0 (by simp) (by simp) (by simp)]
    rfl
  refine ⟨Bool, inferInstance, oiv_R, 1, hR, fun w => ?_⟩
  rw [oiv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.OneInThree
