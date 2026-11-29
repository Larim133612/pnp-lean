import Pnp.Karp.HitStrVerB

/-!
# HITTING STRING is in NP (official definition)

The checking relation is `hsx_R w y := hsx_ok w ∧ SatRel (hsx_tl w) y` (`hsx_lang_iff`): the
first row has length `n`, every later finished row has length `n`, and the assignment `y`
satisfies the later rows as clauses.  The verifier `hsx_vcmd`:

1. `phaseA`, `move 2 3` as in `satCmd`: stack `3` holds the code of `w`;
2. `hsx_l1`: drop the first row from stack `3`, one mark per symbol on stack `8`
   (halt `false` if there is no `sep`);
3. `copyVia 3 6 7`, `hsx_l2`: check the row lengths;
4. `phaseC` on the rest of the word (stack `3`).
-/

namespace Pnp.Karp.HitStr

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-- The HITTING STRING verifier program. -/
def hsx_vcmd : Cmd :=
  .seq phaseA (.seq (move 2 3) (.seq hsx_l1 (.seq (copyVia 3 6 7) (.seq hsx_l2 phaseC))))

/-- Time bound of the verifier. -/
def hsx_T (n : ℕ) : ℕ := 3 * n + 4 + (4 * n + 2) + (3 * n + 2) + (10 * n + 4) +
  (n * (2 * n + 8) + 2) + (n * (2 * n + 8) + 2)

theorem hsx_T_le (n : ℕ) : hsx_T n ≤ tb 5 n := by
  unfold hsx_T tb
  have e : (n + 2) ^ 5 = n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
  have e2 : n * (2 * n + 8) = 2 * n ^ 2 + 8 * n := by ring
  rw [e, e2]
  have := Nat.zero_le (n ^ 5); have := Nat.zero_le (n ^ 4); have := Nat.zero_le (n ^ 3)
  omega

theorem hsx_exec_vcmd (z : Str) :
    ExecLe hsx_vcmd (init [z]).stk
      (.halt (hsx_ok (dec z).1 && run (hsx_tl (dec z).1) (dec z).2 [] false)) (hsx_T z.length) := by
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
  have hw : (w.flatMap ic).length = 2 * w.length := length_flatMap_ic w
  have hM' : ExecLe (move 2 3) σ₁ (.norm σ₂) (4 * z.length + 2) :=
    (ExecLe.of hM).mono (by simp [σ₁, hw, he 2 (by decide)]; omega)
  have h1 := hsx_ex_l1 w σ₂ h23
  have h1' : ExecLe hsx_l1 σ₂ (hsx_r1 σ₂ w) (3 * z.length + 2) := h1.mono (by omega)
  have hwz : w.length ≤ z.length := by omega
  have hYz : Y.length ≤ z.length := by omega
  cases hf : hsx_f w with
  | none =>
    have hr : hsx_r1 σ₂ w = .halt false := hsx_r1_none w σ₂ hf
    rw [hr] at h1'
    refine (hA.seq_norm (hM'.seq_norm (ExecLe.seq_halt h1'))).cast
      (by simp [hsx_ok, hf]) (by unfold hsx_T; omega)
  | some p =>
    obtain ⟨n, t⟩ := p
    have htw := (hsx_f_some w n t hf []).1
    have hr := hsx_r1_some w n t σ₂ hf
    rw [hr] at h1'
    set σ₃ := update (update σ₂ 8 (List.replicate n true ++ σ₂ 8)) 3 (t.flatMap ic)
    have hCp := exec_copyVia (a := 3) (b := 6) (t := 7) (by decide) (by decide) (by decide) σ₃
      (by simp [σ₃, σ₂, σ₁, he 7 (by decide)])
    have hCp' : ExecLe (copyVia 3 6 7) σ₃ (.norm (update σ₃ 6 (σ₃ 3 ++ σ₃ 6)))
        (10 * z.length + 4) :=
      (ExecLe.of hCp).mono (by
        simp only [σ₃, update_self]; rw [length_flatMap_ic]; omega)
    set σ₄ := update σ₃ 6 (σ₃ 3 ++ σ₃ 6)
    obtain ⟨σ₅, fr, h2⟩ := hsx_ex_l2 t σ₄ n 0 false
      (by simp [σ₄, σ₃, σ₂, σ₁, he 6 (by decide)])
      (by simp [σ₄, σ₃, σ₂, σ₁, he 8 (by decide)])
      (by simp [σ₄, σ₃, σ₂, σ₁, he 9 (by decide)])
      (by simp [σ₄, σ₃, σ₂, σ₁, he 10 (by decide), CookLevin.fl])
    have hT2 : t.length * (2 * (0 + t.length) + 8) + 2 ≤ z.length * (2 * z.length + 8) + 2 := by
      have : t.length ≤ z.length := by omega
      nlinarith
    cases hc : hsx_c2 t n 0 false
    · rw [hc, if_neg (by simp)] at h2
      refine (hA.seq_norm (hM'.seq_norm (h1'.seq_norm (hCp'.seq_norm
        (ExecLe.seq_halt (h2.mono hT2)))))).cast (by simp [hsx_ok, hf, hc]) (by unfold hsx_T; omega)
    · rw [hc, if_pos rfl] at h2
      have hC := exec_phaseC Y.length t σ₅ Y [] false
        (by rw [fr 3 (by decide) (by decide) (by decide) (by decide)]; simp [σ₄, σ₃])
        (by rw [fr 0 (by decide) (by decide) (by decide) (by decide)]; simp [σ₄, σ₃, σ₂, σ₁])
        (by rw [fr 5 (by decide) (by decide) (by decide) (by decide)]
            simp [σ₄, σ₃, σ₂, σ₁, he 5 (by decide)])
        (by rw [fr 4 (by decide) (by decide) (by decide) (by decide)]
            simp [σ₄, σ₃, σ₂, σ₁, he 4 (by decide), CookLevin.fl]) (by simp)
      have hT3 : t.length * (2 * Y.length + 8) + 2 ≤ z.length * (2 * z.length + 8) + 2 := by
        have : t.length ≤ z.length := by omega
        nlinarith
      refine (hA.seq_norm (hM'.seq_norm (h1'.seq_norm (hCp'.seq_norm
        ((h2.mono hT2).seq_norm (hC.mono hT3)))))).cast (by simp [hsx_ok, hsx_tl, hf, hc])
        (by unfold hsx_T; omega)

/-- **HITTING STRING ∈ NP** for the official class `NP`. -/
theorem hs_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      HSLang := by
  classical
  have hrun := fun z => ((hsx_exec_vcmd z).mono (hsx_T_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg hsx_vcmd) (tb 5 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg hsx_vcmd, 5, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) hsx_R := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq, Bool.and_eq_true]
    rw [run_eq y (hsx_tl w) y [] false 0 (by simp) (by simp) (by simp)]
    rfl
  refine ⟨Bool, inferInstance, hsx_R, 1, hR, fun w => ?_⟩
  rw [hsx_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.HitStr
