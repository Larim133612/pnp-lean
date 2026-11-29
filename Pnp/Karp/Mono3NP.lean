import Pnp.Karp.Mono3
import Pnp.Karp.MonoSatVer

/-!
# MONOTONE 3SAT is in NP (official definition)

The checking relation is `m3_R w y := Is3 w ∧ (∀ c ∈ clauses w, Mono c) ∧ SatRel w y`.  The
verifier `m3_cmd` is `sat3Cmd` of `Pnp/Karp/ThreeSATNP.lean` with the monotonicity check
`mov_loop` of `Pnp/Karp/MonoSatVer.lean` inserted after the clause-length check `chkLoop`:

1. `phaseA`, `move 2 3`, `copyVia 3 6 7`, `chkLoop` as in `sat3Cmd`;
2. `drain 8` (the literal counter of `chkLoop`), `copyVia 3 6 7`, `mov_loop` (flags on `8, 9`);
3. `phaseC` as in `satCmd`.
-/

namespace Pnp.Karp.Mono3

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.MonoSat
  Pnp.Karp.ThreeSAT

/-- The MONOTONE 3SAT verifier program. -/
def m3_cmd : Cmd :=
  .seq phaseA (.seq (move 2 3) (.seq (copyVia 3 6 7) (.seq chkLoop (.seq (drain 8)
    (.seq (copyVia 3 6 7) (.seq mov_loop phaseC))))))

/-- Time bound of the verifier. -/
def m3_T (n : ℕ) : ℕ := Tsat3 n + (2 * n + 2) + (5 * n + 4) + (7 * n + 2)

theorem m3_T_le (n : ℕ) : m3_T n ≤ tb 5 n := by
  unfold m3_T Tsat3 Tsat tb
  have e : (n + 2) ^ 5 = n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
  have e2 : n * (2 * n + 8) = 2 * n ^ 2 + 8 * n := by ring
  rw [e, e2]
  have := Nat.zero_le (n ^ 5); have := Nat.zero_le (n ^ 4); have := Nat.zero_le (n ^ 3)
  omega

theorem m3_cnt_le : ∀ (w : List SatSym) (k : ℕ), cnt w k ≤ k + w.length
  | [], k => by simp [cnt]
  | sep :: w, k => by have := m3_cnt_le w 0; simp [cnt]; omega
  | zero :: w, k => by have := m3_cnt_le w k; simp [cnt]; omega
  | pos :: w, k => by have := m3_cnt_le w (k + 1); simp [cnt]; omega
  | neg :: w, k => by have := m3_cnt_le w (k + 1); simp [cnt]; omega

theorem m3_exec_cmd (z : Str) :
    ExecLe m3_cmd (init [z]).stk
      (.halt (chk (dec z).1 0 && (mov_chk (dec z).1 false false &&
        run (dec z).1 (dec z).2 [] false))) (m3_T z.length) := by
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
    unfold m3_T Tsat3 Tsat; omega
  · set σ₄ := update (update σ₃ 6 []) 8 (List.replicate (cnt w 0) true)
    have hK' : ExecLe chkLoop σ₃ (.norm σ₄) (7 * w.length + 2) := hK.cast
      (by simp [ckRes, hc, σ₄]) le_rfl
    have hD := exec_drain 8 _ σ₄ rfl
    set σ₅ := update σ₄ 8 []
    have h53 : σ₅ 3 = w.flatMap ic := by simp [σ₅, σ₄, σ₃, h23]
    have hCp2 := exec_copyVia (a := 3) (b := 6) (t := 7) (by decide) (by decide) (by decide) σ₅
      (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, he 7 (by decide)])
    set σ₆ := update σ₅ 6 (σ₅ 3 ++ σ₅ 6)
    have hL := mov_exec_loop w σ₆ false false
      (by simp [σ₆, σ₅, σ₄, σ₃, h23]) (by simp [σ₆, σ₅, CookLevin.fl])
      (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 9 (by decide), CookLevin.fl])
    have hcnt : (List.replicate (cnt w 0) true).length ≤ w.length := by
      have := m3_cnt_le w 0; simp; omega
    have hD' : ExecLe (drain 8) σ₄ (.norm σ₅) (2 * w.length + 2) :=
      (ExecLe.of hD).mono (by simp only [σ₄, update_self] at hcnt ⊢; omega)
    have hCp2' : ExecLe (copyVia 3 6 7) σ₅ (.norm σ₆) (5 * z.length + 4) :=
      (ExecLe.of hCp2).mono (by rw [h53, hw]; omega)
    cases hm : mov_chk w false false
    · have hL' : ExecLe mov_loop σ₆ (.halt false) (7 * w.length + 2) := hL.cast
        (by simp [mov_res, hm]) le_rfl
      refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
        (ExecLe.seq_norm hK' (ExecLe.seq_norm hD' (ExecLe.seq_norm hCp2'
          (ExecLe.seq_halt hL'))))))).cast (by simp) ?_
      unfold m3_T Tsat3 Tsat; omega
    · set σ₇ := update (update (update σ₆ 6 []) 8 (CookLevin.fl (mov_fp w false))) 9
        (CookLevin.fl (mov_fn w false))
      have hL' : ExecLe mov_loop σ₆ (.norm σ₇) (7 * w.length + 2) := hL.cast
        (by simp [mov_res, hm, σ₇]) le_rfl
      have hC := exec_phaseC Y.length w σ₇ Y [] false
        (by simp [σ₇, σ₆, h53]) (by simp [σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁])
        (by simp [σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 5 (by decide)])
        (by simp [σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, he 4 (by decide), CookLevin.fl]) (by simp)
      refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) (ExecLe.seq_norm (ExecLe.of hCp)
        (ExecLe.seq_norm hK' (ExecLe.seq_norm hD' (ExecLe.seq_norm hCp2'
          (ExecLe.seq_norm hL' hC))))))).cast (by simp) ?_
      have : Y.length ≤ z.length := by omega
      have : w.length * (2 * Y.length + 8) + 2 ≤ z.length * (2 * z.length + 8) + 2 := by
        nlinarith
      unfold m3_T Tsat3 Tsat; omega

/-- The checking relation of MONOTONE 3SAT. -/
def m3_R (w : List SatSym) (y : List Bool) : Prop :=
  Is3 w ∧ (∀ c ∈ clauses w, Mono c) ∧ SatRel w y

theorem m3_lang_iff (w : List SatSym) :
    Mono3Lang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ m3_R w y := by
  unfold Mono3Lang m3_R
  rw [satLang_iff]
  constructor
  · rintro ⟨hm, h3, y, hy, hR⟩; exact ⟨y, hy, h3, hm, hR⟩
  · rintro ⟨y, hy, h3, hm, hR⟩; exact ⟨hm, h3, y, hy, hR⟩

/-- **MONOTONE 3SAT ∈ NP** for the official class `NP`. -/
theorem mono3_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      Mono3Lang := by
  classical
  have hrun := fun z => ((m3_exec_cmd z).mono (m3_T_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg m3_cmd) (tb 5 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg m3_cmd, 5, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) m3_R := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq, Bool.and_eq_true]
    rw [run_eq y w y [] false 0 (by simp) (by simp) (by simp), ← is3_iff_chk, ← mov_mono_iff]
    rfl
  refine ⟨Bool, inferInstance, m3_R, 1, hR, fun w => ?_⟩
  rw [m3_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.Mono3
