import Pnp.Karp.Sat3OccVerA

/-!
# 3-SAT with at most three occurrences per variable is in NP (official definition)

The checking relation is `s3v_R w y := Is3 w ∧ (∀ v, #{c ∈ clauses w | c_v ≠ 0} ≤ 3) ∧
SatRel w y`.  The verifier `s3v_cmd` is `sat3Cmd` of `Pnp/Karp/ThreeSATNP.lean` with the
occurrence check of `Pnp/Karp/Sat3OccVerA.lean` inserted after the clause-length check
`chkLoop`:

1. `phaseA`, `move 2 3`, `copyVia 3 6 7`, `chkLoop` as in `sat3Cmd`;
2. `copyVia 3 6 7`, `move 6 9`, `trimC 9`, `move 9 6`: the code of `trunc w` on stack `6`;
3. `s3v_loop` (counts on stacks `10`, `11`);
4. `phaseC` as in `satCmd`.
-/

namespace Pnp.Karp.Sat3Occ

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-- The verifier program. -/
def s3v_cmd : Cmd :=
  .seq phaseA (.seq (move 2 3) (.seq (copyVia 3 6 7) (.seq chkLoop (.seq (copyVia 3 6 7)
    (.seq (move 6 9) (.seq (Clique.trimC 9) (.seq (move 9 6) (.seq s3v_loop phaseC))))))))

/-- Time bound of the verifier. -/
def s3v_T (n : ℕ) : ℕ :=
  Tsat3 n + (5 * n + 4) + (4 * n + 2) + (4 * n + 6) + (4 * n + 2) + (n * (8 * n + 8) + 2)

theorem s3v_T_le (n : ℕ) : s3v_T n ≤ tb 5 n := by
  unfold s3v_T Tsat3 Tsat tb
  have e : (n + 2) ^ 5 = n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
  have e2 : n * (2 * n + 8) = 2 * n ^ 2 + 8 * n := by ring
  have e3 : n * (8 * n + 8) = 8 * n ^ 2 + 8 * n := by ring
  rw [e, e2, e3]
  have := Nat.zero_le (n ^ 5); have := Nat.zero_le (n ^ 4); have := Nat.zero_le (n ^ 3)
  omega

theorem s3v_st_self (σ : ℕ → Str) (u : List SatSym) (h6 : σ 6 = u.flatMap ic)
    (h10 : σ 10 = []) (h11 : σ 11 = []) : s3v_st σ u [] [] = σ := by
  funext j; simp only [s3v_st, update_apply]
  split_ifs with a b c <;> subst_vars <;> simp_all

theorem s3v_exec_cmd (z : Str) :
    ExecLe s3v_cmd (init [z]).stk
      (.halt (chk (dec z).1 0 && (s3v_run (Clique.trunc (dec z).1) [] [] &&
        run (dec z).1 (dec z).2 [] false))) (s3v_T z.length) := by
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
  have hK := exec_chkLoop w σ₃ 0
    (by simp only [σ₃, update_self]; rw [h23]; simp [σ₂, σ₁, he 6 (by decide)])
    (by simp [σ₃, σ₂, σ₁, he 8 (by decide)])
  have hw : (w.flatMap ic).length = 2 * w.length := length_flatMap_ic w
  have hlen2 : (σ₂ 3).length = 2 * w.length := by rw [h23, hw]
  have hwz : w.length ≤ z.length := by omega
  have hTA : 3 * z.length + 4 + (2 * (σ₁ 2).length + 2) + (5 * (σ₂ 3).length + 4) +
      (7 * w.length + 2) ≤ 3 * z.length + 4 + (2 * z.length + 2) + (5 * z.length + 4) +
      (7 * z.length + 2) := by
    simp only [σ₁, update_self, List.length_append, List.length_reverse, hw, he 2 (by decide),
      List.length_nil, hlen2]
    omega
  cases hc : chk w 0
  · have hK' : ExecLe chkLoop σ₃ (.halt false) (7 * w.length + 2) := hK.cast
      (by simp [ckRes, hc]) le_rfl
    refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
      (ExecLe.seq_halt hK')))).cast (by simp) ?_
    unfold s3v_T Tsat3 Tsat; omega
  · set σ₄ := update (update σ₃ 6 []) 8 (List.replicate (cnt w 0) true)
    have hK' : ExecLe chkLoop σ₃ (.norm σ₄) (7 * w.length + 2) := hK.cast
      (by simp [ckRes, hc, σ₄]) le_rfl
    have h43 : σ₄ 3 = w.flatMap ic := by simp [σ₄, σ₃, h23]
    have hCp2 := exec_copyVia (a := 3) (b := 6) (t := 7) (by decide) (by decide) (by decide) σ₄
      (by simp [σ₄, σ₃, σ₂, σ₁, he 7 (by decide)])
    set σ₅ := update σ₄ 6 (σ₄ 3 ++ σ₄ 6)
    have h56 : σ₅ 6 = w.flatMap ic := by simp [σ₅, σ₄, σ₃, h23]
    have hM6 := exec_move (a := 6) (b := 9) (by decide) _ σ₅ h56
    set σ₆ := update (update σ₅ 6 []) 9 ((w.flatMap ic).reverse ++ σ₅ 9)
    have h69 : σ₆ 9 = (w.flatMap ic).reverse := by
      simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 9 (by decide)]
    have hT := Clique.exec_trimC_word 9 w σ₆ h69
    set σ₇ := update σ₆ 9 (((Clique.trunc w).flatMap ic).reverse)
    have hM9 := exec_move (a := 9) (b := 6) (by decide) _ σ₇ rfl
    set σ₈ := update (update σ₇ 9 []) 6 ((σ₇ 9).reverse ++ σ₇ 6)
    have hst : s3v_st σ₈ (Clique.trunc w) [] [] = σ₈ := s3v_st_self σ₈ _
      (by simp [σ₈, σ₇, σ₆])
      (by simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 10 (by decide)])
      (by simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 11 (by decide)])
    have htr := Clique.length_trunc_le w
    obtain ⟨r, hr, hL⟩ := s3v_exec_loop σ₈ (Clique.trunc w).length (Clique.trunc w) [] []
      (by simp)
    rw [hst] at hL
    have hL' : ExecLe s3v_loop σ₈ r (w.length * (8 * w.length + 8) + 2) := hL.mono (by
      have := Nat.mul_le_mul htr (show 8 * (Clique.trunc w).length + 8 ≤ 8 * w.length + 8 by
        omega)
      omega)
    have hlenT : ((Clique.trunc w).flatMap ic).length ≤ 2 * w.length := by
      rw [length_flatMap_ic]; omega
    have hCp2' : ExecLe (copyVia 3 6 7) σ₄ (.norm σ₅) (5 * z.length + 4) :=
      (ExecLe.of hCp2).mono (by rw [h43, hw]; omega)
    have hM6' : ExecLe (move 6 9) σ₅ (.norm σ₆) (4 * z.length + 2) :=
      (ExecLe.of hM6).mono (by rw [hw]; omega)
    have hT' : ExecLe (Clique.trimC 9) σ₆ (.norm σ₇) (4 * z.length + 6) := hT.mono (by omega)
    have hM9' : ExecLe (move 9 6) σ₇ (.norm σ₈) (4 * z.length + 2) :=
      (ExecLe.of hM9).mono (by simp only [σ₇, update_self, List.length_reverse]; omega)
    have hLz : ExecLe s3v_loop σ₈ r (z.length * (8 * z.length + 8) + 2) := hL'.mono (by
      have := Nat.mul_le_mul hwz (show 8 * w.length + 8 ≤ 8 * z.length + 8 by omega)
      omega)
    cases hm : s3v_run (Clique.trunc w) [] []
    · rw [hm] at hr
      have hr' : r = .halt false := hr
      subst hr'
      refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
        (ExecLe.seq_norm hK' (ExecLe.seq_norm hCp2' (ExecLe.seq_norm hM6' (ExecLe.seq_norm hT'
          (ExecLe.seq_norm hM9' (ExecLe.seq_halt hLz))))))))).cast (by simp) ?_
      unfold s3v_T Tsat3 Tsat; omega
    · rw [hm] at hr
      obtain ⟨V, W, rfl⟩ : ∃ V W, r = .norm (s3v_st σ₈ [] V W) := hr
      have hC := exec_phaseC Y.length w (s3v_st σ₈ [] V W) Y [] false
        (by rw [s3v_st_other _ _ _ _ _ (by decide) (by decide) (by decide)]
            simp [σ₈, σ₇, σ₆, σ₅, h43])
        (by rw [s3v_st_other _ _ _ _ _ (by decide) (by decide) (by decide)]
            simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁])
        (by rw [s3v_st_other _ _ _ _ _ (by decide) (by decide) (by decide)]
            simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 5 (by decide)])
        (by rw [s3v_st_other _ _ _ _ _ (by decide) (by decide) (by decide)]
            simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 4 (by decide), CookLevin.fl]) (by simp)
      refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
        (ExecLe.seq_norm hK' (ExecLe.seq_norm hCp2' (ExecLe.seq_norm hM6' (ExecLe.seq_norm hT'
          (ExecLe.seq_norm hM9' (ExecLe.seq_norm hLz hC))))))))).cast (by simp) ?_
      have : Y.length ≤ z.length := by omega
      have : w.length * (2 * Y.length + 8) + 2 ≤ z.length * (2 * z.length + 8) + 2 := by
        nlinarith
      unfold s3v_T Tsat3 Tsat; omega

/-- The checking relation. -/
def s3v_R (w : List SatSym) (y : List Bool) : Prop :=
  Is3 w ∧ (∀ v, ((clauses w).filter (fun c => c.getD v zero ≠ zero)).length ≤ 3) ∧ SatRel w y

theorem s3v_lang_iff (w : List SatSym) :
    S3OLang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ s3v_R w y := by
  unfold S3OLang SAT3Lang s3v_R
  rw [satLang_iff]
  constructor
  · rintro ⟨⟨h3, y, hy, hR⟩, ho⟩; exact ⟨y, hy, h3, ho, hR⟩
  · rintro ⟨y, hy, h3, ho, hR⟩; exact ⟨⟨h3, y, hy, hR⟩, ho⟩

/-- **3-SAT with at most three occurrences per variable ∈ NP** for the official class `NP`. -/
theorem s3o_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      S3OLang := by
  classical
  have hrun := fun z => ((s3v_exec_cmd z).mono (s3v_T_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg s3v_cmd) (tb 5 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg s3v_cmd, 5, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) s3v_R := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq, Bool.and_eq_true]
    rw [run_eq y w y [] false 0 (by simp) (by simp) (by simp), ← is3_iff_chk, s3v_occ_iff]
    rfl
  refine ⟨Bool, inferInstance, s3v_R, 1, hR, fun w => ?_⟩
  rw [s3v_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.Sat3Occ
