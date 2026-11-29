import Pnp.Karp.IndMatchVerC
import Pnp.Karp.IndSetNP

/-!
# INDUCED MATCHING ∈ NP: the whole verifier

The INDEPENDENT SET verifier (`Pnp/Karp/IndSetVer.lean`) with the check phase `imv_CHK`
(`Pnp/Karp/IndMatchVerC.lean`) inserted after the first row is read; the main loop then runs
on the second part `A = y.drop n` of the certificate.

* `imv_exec_ver`: the program halts with `imv_vres (dec z).1 (dec z).2` within `imv_Tver |z|`;
* `imv_Tver_le`: `imv_Tver n ≤ tb 21 n`.
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp Pnp.Karp.TFIS Pnp.Karp.IndSet

/-- The verifier. -/
def imv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq frLoop (.seq imv_CHK
    (.seq srC (mainLoopI false))))))

/-- The answer of the verifier on `(w, y)`. -/
def imv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => imv_chkB rows y && goI false kr.length rows (y.drop rows.length) [] 0

/-- Time bound of the verifier. -/
def imv_Tver (n : ℕ) : ℕ := TverI n + 20000 * (n + 2) ^ 5

/-! ## The cost of the check phase -/

theorem imv_TlB (Nb Q T c k : ℕ) (hn : Nb ≤ 2 * Q) (hQ : 2 ≤ Q) (hk : 1 ≤ k)
    (hT : T ≤ c * Q ^ k) : imv_Tl Nb T ≤ (2 * c + 20) * Q ^ (k + 1) := by
  unfold imv_Tl
  have hB : Q ^ (k + 1) = Q * Q ^ k := by ring
  have hQk : Q ^ 2 ≤ Q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm : Nb * (T + 3) ≤ 2 * Q * (c * Q ^ k + 3) := Nat.mul_le_mul hn (by omega)
  have e : 2 * Q * (c * Q ^ k + 3) = 2 * c * Q ^ (k + 1) + 6 * Q := by rw [hB]; ring
  have hq : 20 * Q + 12 ≤ 20 * Q ^ 2 := by nlinarith
  rw [add_mul]
  omega

theorem imv_TC_le (K : ℕ) (rows : List (List SatSym)) (y : Str) (Q : ℕ) (hQ : 2 ≤ Q)
    (hK : K ≤ Q) (hn : rows.length ≤ Q) (hS : (rows.map List.length).sum ≤ Q)
    (hL : (enc rows).length ≤ 2 * Q) (hy : y.length ≤ Q) :
    imv_TC K rows y ≤ 20000 * Q ^ 5 := by
  set n := rows.length
  set Lm := (enc rows).length
  set Nb := y.length + n
  have hNb : Nb ≤ 2 * Q := by omega
  have hl : Lm = 2 * (rows.flatMap (· ++ [sep])).length := by
    simp only [Lm, enc, length_flatMap_ic]
  have he : (rows.flatMap (· ++ [sep])).length ≤ Q := by omega
  have hTsc : hv_Tsc Nb rows ≤ 50 * Q ^ 2 := by
    rw [hv_Tsc_eq]
    have := Nat.mul_le_mul hn (show 7 * Nb + 20 ≤ 14 * Q + 20 by omega)
    nlinarith
  have hTb : imv_Tb Nb rows Lm ≤ 500 * Q ^ 2 := by
    unfold imv_Tb imv_Tst tfv_Tp; nlinarith
  have h1 := imv_TlB Nb Q _ 500 2 hNb hQ (by omega) hTb
  have h2 := imv_TlB Nb Q _ _ 3 hNb hQ (by omega) h1
  have h3 := imv_TlB Nb Q _ _ 4 hNb hQ (by omega) h2
  have hT3 : imv_TT3 Nb rows ≤ 4140 * Q ^ 5 := by
    unfold imv_TT3; norm_num at h3; exact h3
  have hA1 : 10 * Lm + 52 * Nb + 2 * hv_Tsc Nb rows + 50 ≤ 300 * Q ^ 2 := by nlinarith
  have hL1 := imv_TlB Nb Q _ 300 2 hNb hQ (by omega) hA1
  have hT1 : imv_TL1 Nb rows ≤ 620 * Q ^ 3 := by unfold imv_TL1; norm_num at hL1; exact hL1
  have h35 : Q ^ 3 ≤ Q ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ 4
  have h15 : 16 * Q ≤ Q ^ 5 := by
    have e5 : Q ^ 5 = Q * Q ^ 4 := by ring
    rw [e5]; norm_num at h4; nlinarith
  have hpre : imv_Tpre K rows y ≤ 100 * Q + 100 := by
    unfold imv_Tpre
    simp only [List.length_drop]
    omega
  unfold imv_TC
  have e1 : imv_TL1 (y.length + rows.length) rows = imv_TL1 Nb rows := rfl
  have e2 : imv_TT3 (y.length + rows.length) rows = imv_TT3 Nb rows := rfl
  rw [e1, e2]
  omega

/-! ## The run of the verifier -/

theorem imv_exec_ver (z : Str) :
    ExecLe imv_ver (init [z]).stk (.halt (imv_vres (dec z).1 (dec z).2))
      (imv_Tver z.length) := by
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
  unfold imv_vres imv_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq frLoop (.seq imv_CHK (.seq srC (mainLoopI false))))
        (st1 y (enc []) [] [] 0 0 false) (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil rfl (ExecLe.halt false _)).cast rfl
        le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [htl, imv_Tver, TverI]
    generalize (z.length + 2) ^ 5 = X
    nlinarith
  · rw [hcw] at hsum hcl hsep hpre
    rw [enc_cons] at hpre
    have hF := ex_frLoop y [] [] (enc rows) 0 false kr 0 (hsep kr (by simp))
    have hsr : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have hC := imv_ex_CHK y rows (0 + kr.length) hsr
    have hS := ex_srC (y.drop rows.length) [] (enc rows) (0 + kr.length) 0
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hyd : (y.drop rows.length).length ≤ y.length := by simp
    have hR := ex_rowsI (vc := false) (K := 0 + kr.length) z.length (by omega) rows
      (y.drop rows.length) [] 0 hsr (by simp; omega) (by omega)
    have hen : (enc rows).length = 2 * ((rows.map List.length).sum + rows.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    have hTC := imv_TC_le (0 + kr.length) rows y (z.length + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have h1 : rows.length * (8 * z.length + 30) ≤ z.length * (8 * z.length + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    by_cases ht : imv_chkB rows y = true
    · rw [if_pos ht] at hC
      refine (hpre _ _ _ (hF.seq_norm (hC.seq_norm (hS.seq_norm hR)))).cast
        (by simp [ht]) ?_
      rw [TrowsI_le]
      simp only [htl, imv_Tver, TverI, List.length_nil]
      nlinarith
    · rw [if_neg ht] at hC
      refine (hpre _ _ _ (hF.seq_norm (ExecLe.seq_halt hC))).cast (by simp [ht]) ?_
      simp only [htl, imv_Tver, TverI]
      nlinarith

theorem imv_Tver_le (n : ℕ) : imv_Tver n ≤ tb 21 n := by
  have h6 := TverI_le n
  unfold imv_Tver
  unfold tb at h6 ⊢
  have h15 : 2 ^ 15 ≤ (n + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
  have h56 : (n + 2) ^ 5 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : (n + 2) ^ 21 = (n + 2) ^ 6 * (n + 2) ^ 15 := by ring
  rw [e]
  have : (n + 2) ^ 6 * 32768 ≤ (n + 2) ^ 6 * (n + 2) ^ 15 :=
    Nat.mul_le_mul_left _ (by simpa using h15)
  omega

end Pnp.Karp.IndMatch
