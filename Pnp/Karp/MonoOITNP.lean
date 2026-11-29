import Pnp.Karp.MonoOITVerB
import Pnp.Karp.OneInThreeNP

/-!
# MONOTONE ONE-IN-THREE 3SAT is in NP (official definition)

The checking relation is `mov_R` (`Pnp/Karp/MonoOITVer.lean`): the certificate `y` (an
assignment `a = y.getD · false`) makes exactly one literal of every clause true, and every
clause has exactly three literals, none of them `neg`.  The verifier `mov_cmd` parses the input
as the SAT verifier (`phaseA`, `move 2 3`) and runs the counting loop `mov_loop`
(`Pnp/Karp/MonoOITVerB.lean`).
-/

namespace Pnp.Karp.MonoOIT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.OneInThree

/-- The MONOTONE ONE-IN-THREE 3SAT verifier program. -/
def mov_cmd : Cmd := .seq phaseA (.seq (move 2 3) mov_loop)

/-- Time bound of the verifier. -/
def mov_T (n : ℕ) : ℕ := 3 * n + 4 + (2 * n + 2) + (n * (2 * n + 12) + 2)

theorem mov_exec_cmd (z : Str) :
    ExecLe mov_cmd (init [z]).stk (.halt (mov_run (dec z).1 (dec z).2 [] 0 0))
      (mov_T z.length) := by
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
  have hC := mov_exec_loop Y.length w (update (update σ₁ 2 []) 3 ((σ₁ 2).reverse ++ σ₁ 3)) Y []
    0 0
    (by simp [σ₁, he 3 (by decide), he 2 (by decide)])
    (by simp [σ₁]) (by simp [σ₁, he 5 (by decide)])
    (by simp [σ₁, he 4 (by decide)])
    (by simp [σ₁, he 8 (by decide)]) (by simp)
  refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) hC)).cast rfl ?_
  have hw : (w.flatMap ic).length = 2 * w.length := length_flatMap_ic w
  simp only [σ₁, update_self, List.length_append, List.length_reverse, hw, he 2 (by decide),
    List.length_nil, mov_T]
  have : w.length ≤ z.length := by omega
  have : Y.length ≤ z.length := by omega
  nlinarith

theorem mov_T_le (n : ℕ) : mov_T n ≤ tb 4 n := by
  unfold mov_T tb
  have h4 : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (n + 2) ^ 4 = (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
  nlinarith

/-- **MONOTONE ONE-IN-THREE 3SAT ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem moi_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MOILang := by
  classical
  have hrun := fun z => ((mov_exec_cmd z).mono (mov_T_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg mov_cmd) (tb 4 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg mov_cmd, 4, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) mov_R := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
    rw [mov_run_eq y w y [] 0 0 0 (by simp) (by simp) (by simp)]
    rfl
  refine ⟨Bool, inferInstance, mov_R, 1, hR, fun w => ?_⟩
  rw [mov_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.MonoOIT
