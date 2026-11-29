import Pnp.Karp.MonoSatVer

/-!
# MONOTONE SATISFIABILITY is in NP (official definition)

The checking relation is `mov_R w y := (∀ c ∈ clauses w, Mono c) ∧ SatRel w y`.  The verifier
`mov_cmd` is `sat3Cmd` of `Pnp/Karp/ThreeSATNP.lean` with the clause-length check replaced by
the monotonicity check `mov_loop` of `Pnp/Karp/MonoSatVer.lean`.
-/

namespace Pnp.Karp.MonoSat

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-- The MONOTONE SATISFIABILITY verifier program. -/
def mov_cmd : Cmd := .seq phaseA (.seq (move 2 3) (.seq (copyVia 3 6 7) (.seq mov_loop phaseC)))

theorem mov_exec_cmd (z : Str) :
    ExecLe mov_cmd (init [z]).stk
      (.halt (mov_chk (dec z).1 false false && run (dec z).1 (dec z).2 [] false))
      (ThreeSAT.Tsat3 z.length) := by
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
  set σ₂ := update (update σ₁ 2 []) 3 ((σ₁ 2).reverse ++ σ₁ 3)
  have h23 : σ₂ 3 = w.flatMap ic := by
    simp [σ₂, σ₁, he 3 (by decide), he 2 (by decide)]
  have hCp := exec_copyVia (a := 3) (b := 6) (t := 7) (by decide) (by decide) (by decide) σ₂
    (by simp [σ₂, σ₁, he 7 (by decide)])
  set σ₃ := update σ₂ 6 (σ₂ 3 ++ σ₂ 6)
  have hK := mov_exec_loop w σ₃ false false
    (by simp only [σ₃, update_self]; rw [h23]; simp [σ₂, σ₁, he 6 (by decide)])
    (by simp [σ₃, σ₂, σ₁, he 8 (by decide), CookLevin.fl])
    (by simp [σ₃, σ₂, σ₁, he 9 (by decide), CookLevin.fl])
  have hw : (w.flatMap ic).length = 2 * w.length := length_flatMap_ic w
  have hlen2 : (σ₂ 3).length = 2 * w.length := by rw [h23, hw]
  have hwz : w.length ≤ z.length := by omega
  have hTA : 3 * z.length + 4 + (2 * (σ₁ 2).length + 2) + (5 * (σ₂ 3).length + 4) +
      (7 * w.length + 2) ≤ 3 * z.length + 4 + (2 * z.length + 2) + (5 * z.length + 4) +
      (7 * z.length + 2) := by
    simp only [σ₁, update_self, List.length_append, List.length_reverse, hw, he 2 (by decide),
      List.length_nil, hlen2]
    omega
  cases hc : mov_chk w false false
  · have hK' : ExecLe mov_loop σ₃ (.halt false) (7 * w.length + 2) := hK.cast
      (by simp [mov_res, hc]) le_rfl
    refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
      (ExecLe.seq_halt hK')))).cast (by simp) ?_
    unfold ThreeSAT.Tsat3 Tsat; omega
  · set σ₄ := update (update (update σ₃ 6 []) 8 (CookLevin.fl (mov_fp w false))) 9
      (CookLevin.fl (mov_fn w false))
    have hK' : ExecLe mov_loop σ₃ (.norm σ₄) (7 * w.length + 2) := hK.cast
      (by simp [mov_res, hc, σ₄]) le_rfl
    have hC := exec_phaseC Y.length w σ₄ Y [] false
      (by simp [σ₄, σ₃, h23]) (by simp [σ₄, σ₃, σ₂, σ₁])
      (by simp [σ₄, σ₃, σ₂, σ₁, he 5 (by decide)])
      (by simp [σ₄, σ₃, σ₂, σ₁, he 4 (by decide), CookLevin.fl]) (by simp)
    refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
      (ExecLe.seq_norm hK' hC)))).cast (by simp) ?_
    have : Y.length ≤ z.length := by omega
    have : w.length * (2 * Y.length + 8) + 2 ≤ z.length * (2 * z.length + 8) + 2 := by
      nlinarith
    unfold ThreeSAT.Tsat3 Tsat; omega

/-- The checking relation of MONOTONE SATISFIABILITY. -/
def mov_R (w : List SatSym) (y : List Bool) : Prop := (∀ c ∈ clauses w, Mono c) ∧ SatRel w y

theorem mov_lang_iff (w : List SatSym) :
    MonoLang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ mov_R w y := by
  unfold MonoLang mov_R
  rw [satLang_iff]
  constructor
  · rintro ⟨h3, y, hy, hR⟩; exact ⟨y, hy, h3, hR⟩
  · rintro ⟨y, hy, h3, hR⟩; exact ⟨h3, y, hy, hR⟩

/-- **MONOTONE SATISFIABILITY ∈ NP** for the official class `NP`. -/
theorem mono_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MonoLang := by
  classical
  have hrun := fun z => ((mov_exec_cmd z).mono (ThreeSAT.Tsat3_le z.length)).runFor_toProg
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
    simp only [State.done.injEq, Bool.and_eq_true]
    rw [run_eq y w y [] false 0 (by simp) (by simp) (by simp), ← mov_mono_iff]
    rfl
  refine ⟨Bool, inferInstance, mov_R, 1, hR, fun w => ?_⟩
  rw [mov_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.MonoSat
