import Pnp.Karp.TFISVerB

/-!
# INDEPENDENT SET in triangle-free graphs ∈ NP (official definition)

The verifier `tfv_ver` is the INDEPENDENT SET verifier (`Pnp/Karp/IndSetVer.lean`, the
certificate being the indicator list of the independent set) with the deterministic
triangle check `tfv_TRI` (`Pnp/Karp/TFISVerB.lean`, a cubic loop over the vertices with entry
lookups) inserted after the first row is read.

* `tfv_exec_ver`: the program halts with `tfv_vres (dec z).1 (dec z).2` within `tfv_Tver |z|`;
* `tfisLang_iff`: `TFISLang w ↔ ∃ y, |y| ≤ |w| ∧ tfv_vres w y`;
* `tfis_in_np`: `TFISLang ∈ NP`.
-/

namespace Pnp.Karp.TFIS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.IndSet

/-- The verifier. -/
def tfv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq frLoop (.seq tfv_TRI
    (.seq srC (mainLoopI false))))))

/-- The answer of the verifier on `(w, y)`. -/
def tfv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => tfv_triB rows rows.length && goI false kr.length rows y [] 0

/-- Time bound of the verifier. -/
def tfv_Tver (n : ℕ) : ℕ := TverI n + 400 * (n + 2) ^ 5

theorem tfv_exec_ver (z : Str) :
    ExecLe tfv_ver (init [z]).stk (.halt (tfv_vres (dec z).1 (dec z).2)) (tfv_Tver z.length) := by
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
      st1 y (enc (clauses w)) [] [] 0 0 false := by
    funext j
    simp only [σ₂, σ₁, st1, update_apply, enc, trunc, CookLevin.fl]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (st1 y (enc (clauses w)) [] [] 0 0 false) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  unfold tfv_vres tfv_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq frLoop (.seq tfv_TRI (.seq srC (mainLoopI false))))
        (st1 y (enc []) [] [] 0 0 false) (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil rfl (ExecLe.halt false _)).cast rfl
        le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [htl, tfv_Tver, TverI]
    generalize (z.length + 2) ^ 5 = X
    nlinarith
  · rw [hcw] at hsum hcl hsep hpre
    rw [enc_cons] at hpre
    have hF := ex_frLoop y [] [] (enc rows) 0 false kr 0 (hsep kr (by simp))
    have hsr : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have hTRI := tfv_ex_TRI y rows (0 + kr.length) hsr
    have hS := ex_srC y [] (enc rows) (0 + kr.length) 0
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hR := ex_rowsI (vc := false) (K := 0 + kr.length) z.length (by omega) rows y [] 0
      hsr (by simp; omega) (by omega)
    have hen : (enc rows).length = 2 * ((rows.map List.length).sum + rows.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    have hTT := tfv_TT_le (0 + kr.length) rows (z.length + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have h1 : rows.length * (8 * z.length + 30) ≤ z.length * (8 * z.length + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    by_cases ht : tfv_triB rows rows.length = true
    · rw [if_pos ht] at hTRI
      refine (hpre _ _ _ (hF.seq_norm (hTRI.seq_norm (hS.seq_norm hR)))).cast
        (by simp [ht]) ?_
      rw [TrowsI_le]
      simp only [htl, tfv_Tver, TverI, List.length_nil]
      nlinarith
    · rw [if_neg ht] at hTRI
      refine (hpre _ _ _ (hF.seq_norm (ExecLe.seq_halt hTRI))).cast (by simp [ht]) ?_
      simp only [htl, tfv_Tver, TverI]
      nlinarith

theorem tfv_Tver_le (n : ℕ) : tfv_Tver n ≤ tb 16 n := by
  have h6 := TverI_le n
  unfold tfv_Tver
  unfold tb at h6 ⊢
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have h56 : (n + 2) ^ 5 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : (n + 2) ^ 16 = (n + 2) ^ 6 * (n + 2) ^ 10 := by ring
  rw [e]
  have : (n + 2) ^ 6 * 1024 ≤ (n + 2) ^ 6 * (n + 2) ^ 10 := Nat.mul_le_mul_left _ (by simpa using h10)
  omega

/-! ## Short certificates -/

theorem tfisLang_iff (w : List SatSym) :
    TFISLang w ↔ ∃ y : Str, y.length ≤ w.length ∧ tfv_vres w y = true := by
  unfold TFISLang
  rw [isLang_iff]
  unfold tfv_vres vresI
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · simp
  · simp only [Bool.and_eq_true, tfv_triB_iff]
    constructor
    · rintro ⟨htri, y, hy, hv⟩; exact ⟨y, hy, htri, hv⟩
    · rintro ⟨y, hy, htri, hv⟩; exact ⟨htri, y, hy, hv⟩

/-! ## Transfer to the official class -/

/-- **INDEPENDENT SET in triangle-free graphs ∈ NP** for the official class `NP`. -/
theorem tfis_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      TFISLang := by
  classical
  have hrun := fun z => ((tfv_exec_ver z).mono (tfv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg tfv_ver) (tb 16 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg tfv_ver, 16, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => tfv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => tfv_vres w y = true, 1, hR, fun w => ?_⟩
  rw [tfisLang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.TFIS
