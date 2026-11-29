import Pnp.Karp.BiConnVerD

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: the whole verifier program

`bcv_ver` parses the instance (`phaseA`, `trimC 2`, `move 2 1`), runs the prefix `bcv_cpre`
(`Pnp/Karp/BiConnVerC.lean`), the vertex loop `bcv_zL` (`Pnp/Karp/BiConnVerD.lean`) and accepts.
`bcv_exec_ver`: the program halts with `bcv_res (dec z).1 (dec z).2` within `bcv_Tver |z|` steps.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def bcv_resR : List (List SatSym) → Str → Bool
  | br :: M, y =>
    decide ((mdv_bl (M.flatMap (· ++ [sep])) y).count pos ≤ br.length ∧ 3 ≤ M.length) &&
      bcv_zF (mdv_rowsB M y) M.length 0 M.length (y.drop (M.flatMap (· ++ [sep])).length)
  | [], _ => false

/-- The answer of the verifier on `(w, y)`. -/
def bcv_res (w : List SatSym) (y : Str) : Bool := bcv_resR (clauses w) y

def bcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq bcv_cpre (.seq bcv_zL (.halt true)))))

theorem bcv_del_flat (z : ℕ) (B : List (List SatSym)) (hsep : ∀ r ∈ B, sep ∉ r) :
    ((bcv_del z B).flatMap (· ++ [sep])).length ≤ (B.flatMap (· ++ [sep])).length := by
  rw [← bcv_dF_rows z B hsep]; exact bcv_dF_olen _ _ _ _

theorem bcv_Tit_le (B : List (List SatSym)) (hsep : ∀ r ∈ B, sep ∉ r) (n z L : ℕ)
    (hn : B.length = n) (hz : z < n) (hL : (B.flatMap (· ++ [sep])).length ≤ L) :
    bcv_Tit B n z ≤ 300 * (L + 2) ^ 3 := by
  have hBl := sum_length_le B
  have hDl := sum_length_le (bcv_del z B)
  have hDf := bcv_del_flat z B hsep
  have hDn : (bcv_del z B).length = n - 1 := by rw [bcv_del_len z B (by omega), hn]
  have heB : (enc B).length = 2 * (B.flatMap (· ++ [sep])).length := by
    rw [siv_length_enc]; omega
  have heD : (enc (bcv_del z B)).length ≤ 2 * L := by
    rw [siv_length_enc]; omega
  have hnL : n ≤ L := by omega
  have hzL : z ≤ L := by omega
  have hsD : ((bcv_del z B).map List.length).sum ≤ L := by omega
  unfold bcv_Tit bcv_Tcore dcv_Tb
  rw [hv_Tsc_eq, hDn]
  set m := n - 1
  have hmL : m ≤ L := by omega
  generalize (enc (bcv_del z B)).length = eD at heD
  generalize ((bcv_del z B).map List.length).sum = sD at hsD
  generalize (B.flatMap (· ++ [sep])).length = lB at hL heB
  rw [heB]
  have e3 : (L + 2) ^ 3 = L * L * L + 6 * (L * L) + 12 * L + 8 := by ring
  rw [e3]
  have h1 : m * m ≤ L * L := Nat.mul_le_mul hmL hmL
  have h2 : n * n ≤ L * L := Nat.mul_le_mul hnL hnL
  have h3 : (lB + 1) * (7 * z + 20) ≤ (L + 1) * (7 * L + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * (7 * m + 20) ≤ L * (7 * L + 20) := Nat.mul_le_mul hmL (by omega)
  have h5 : m * (60 * (m * m) + 200 * m + 10 * eD + 2 * (10 * sD + m * (7 * m + 20) + 2 * m + 8)
      + 200 + 1) ≤ L * (60 * (L * L) + 200 * L + 10 * (2 * L) + 2 * (10 * L + L * (7 * L + 20) +
      2 * L + 8) + 200 + 1) := Nat.mul_le_mul hmL (by nlinarith)
  nlinarith

/-- Cost of the run (`L` bounds all lengths). -/
def bcv_Trun (L : ℕ) : ℕ := 400 * (L + 2) ^ 4

theorem bcv_ex_crun (br : List SatSym) (M : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ br :: M, sep ∉ r) (L : ℕ) (hL : (enc (br :: M)).length ≤ 2 * L) :
    ExecLe (.seq bcv_cpre (.seq bcv_zL (.halt true))) (siv_s0 y (enc (br :: M))).st
      (.halt (bcv_resR (br :: M) y)) (bcv_Trun L) := by
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set l := M.flatMap (· ++ [sep]) with hl
  set n := M.length
  set B := mdv_rowsB M y
  have hsB : ∀ r ∈ B, sep ∉ r := mdv_rowsB_sep M y hsM
  obtain ⟨hBl, hBs⟩ := mdv_rowsB_len M y
  have hlB : (B.flatMap (· ++ [sep])).length = l.length := by
    rw [← sum_length_le, ← sum_length_le, hBl, hBs]
  have hencB : (enc B).length = 2 * l.length := by
    rw [siv_length_enc, hBl, hBs]; simp only [l]; rw [← sum_length_le]
  have hlen := siv_length_enc_cons br M
  have hencM : (enc M).length = 2 * l.length := by simp only [enc, length_flatMap_ic, l]
  have hml : n ≤ l.length := by
    have := sum_length_le M; simp only [l]; omega
  have hbL : br.length ≤ L := by omega
  have hlL : l.length ≤ L := by omega
  have hP := bcv_ex_cpre br M y hsep
  simp only [← hl] at hP
  have hTrun : 400 * (L + 2) ^ 4 = bcv_Trun L := rfl
  have e4 : (L + 2) ^ 4 = (L + 2) * (L + 2) ^ 3 := by ring
  have h3 : 8 ≤ (L + 2) ^ 3 := by
    have := Nat.pow_le_pow_left (show 2 ≤ L + 2 by omega) 3; simpa using this
  have hL3 : L + 2 ≤ (L + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  simp only [bcv_resR, ← hl]
  by_cases hc : (mdv_bl l y).count pos ≤ br.length ∧ 3 ≤ n
  swap
  · rw [if_neg hc] at hP
    rw [decide_eq_false hc, Bool.false_and]
    refine (ExecLe.seq_halt hP).mono ?_
    rw [← hTrun, e4, hencB]; nlinarith
  rw [if_pos hc] at hP
  rw [decide_eq_true hc, Bool.true_and]
  have hZ := bcv_ex_zL B hsB n hBl (by omega) (300 * (L + 2) ^ 3)
    (fun z hz => bcv_Tit_le B hsB n z L hBl hz (by omega)) n 0 (y.drop l.length) (by omega)
  have hH := dcv_chk hZ (fun _ => ExecLe.halt true _)
  refine (hP.seq_norm (hH.cast (by cases bcv_zF B n 0 n (y.drop l.length) <;> rfl)
    le_rfl)).mono ?_
  rw [← hTrun, e4, hencB]
  have : n * (300 * (L + 2) ^ 3 + 1) ≤ L * (300 * (L + 2) ^ 3 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem bcv_ex_run_nil (y : Str) :
    ExecLe (.seq bcv_cpre (.seq bcv_zL (.halt true))) (siv_s0 y (enc [])).st
      (.halt (bcv_resR [] y)) 2 := by
  have h := siv_lift (c := lcv_strip) (by decide) (s := siv_s0 y (enc []))
    (lcv_ex_strip_nil (hv_s0 y (enc [])) rfl)
  simp only [siv_glR_halt] at h
  exact ExecLe.seq_halt (ExecLe.seq_halt (ExecLe.seq_halt (ExecLe.seq_halt h)))

/-- Time bound of the verifier. -/
def bcv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 4

theorem bcv_exec_ver (z : Str) :
    ExecLe bcv_ver (init [z]).stk (.halt (bcv_res (dec z).1 (dec z).2)) (bcv_Tver z.length) := by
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
      (siv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 24
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, siv_S.st, siv_gl, siv_S.ex, hv_HS.st]
    · rw [siv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hq : 8 * (z.length + 2) ≤ (z.length + 2) ^ 4 := by
    have e4 : (z.length + 2) ^ 4 = (z.length + 2) ^ 3 * (z.length + 2) := by ring
    have := Nat.pow_le_pow_left (show 2 ≤ z.length + 2 by omega) 3
    rw [e4]; exact Nat.mul_le_mul_right _ (by simpa using this)
  unfold bcv_res bcv_ver
  rcases hc : clauses w with _ | ⟨br, M⟩
  · have hR := bcv_ex_run_nil y
    rw [hc] at hM
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
    rw [htl]
    unfold bcv_Tver; omega
  rw [hc] at hM hen hsep
  have hR := bcv_ex_crun br M y hsep z.length (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  unfold bcv_Tver bcv_Trun; omega

theorem bcv_Tver_le (n : ℕ) : bcv_Tver n ≤ tb 14 n := by
  unfold bcv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 14 = (n + 2) ^ 10 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.BiConn
