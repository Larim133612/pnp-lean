import Pnp.Karp.MTspVerB

/-!
# TRAVELING SALESMAN with the triangle inequality ∈ NP: the program and its running time

`mtv_ver`: parse the input, read the budget row into `H` (`tv_frL`), count the rows, check
`n ≥ 3`, run the triangle check `mtv_tri`, initialize the certificate blocks as in TSP and run
the main loop `mtv_mainL`.  `mtv_exec_ver`: it halts with `mtv_vres` within `mtv_Tver |z|`.
-/

namespace Pnp.Karp.MTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Tsp

def mtv_pre : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq hv_chk3 (.seq mtv_tri (.seq hv_initI (.seq hv_initS
    (.seq hv_takeN (.seq (copyVia 7 8 10) (hv_mvo 7 6))))))))

def mtv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq tv_frL (.seq (move 10 14)
    (.seq mtv_pre mtv_mainL)))))

/-- The answer of the verifier on `(w, y)`. -/
def mtv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | Bd :: M => decide (3 ≤ M.length) && mtv_triB M M.length &&
      mtv_mainF M M.length (hv_tk M.length y) Bd.length (M.length - 1) (y.drop M.length)
        (hv_tk M.length y) (List.replicate M.length false) 0

/-- Cost of the part after reading the budget. -/
def mtv_Trun (rows : List (List SatSym)) (Lr b : ℕ) : ℕ :=
  10 * (enc rows).length + 60 * rows.length + 3 * Lr + 70 +
    mtv_Ttri rows.length rows (enc rows).length +
    rows.length * (tv_Tb rows.length (enc rows).length (hv_Tsc rows.length rows) 0 + 1) +
    4 * b + 20

theorem mtv_ex_run (rows : List (List SatSym)) (Bd : Str) (y : Str) (Lr : ℕ) (hy : y.length ≤ Lr)
    (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq mtv_pre mtv_mainL) {hv_s0 y (enc rows) with H := Bd}.st
      (.halt (decide (3 ≤ rows.length) && mtv_triB rows rows.length &&
        mtv_mainF rows rows.length (hv_tk rows.length y) Bd.length
        (rows.length - 1) (y.drop rows.length) (hv_tk rows.length y)
        (List.replicate rows.length false) 0)) (mtv_Trun rows Lr Bd.length) := by
  set n := rows.length with hn'
  set s0 : hv_HS := {hv_s0 y (enc rows) with H := Bd}
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s0] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {s0 with Q := enc rows} (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil, s0] at h2
  set s2 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h3 := hv_ex_chk3 n s2 rfl rfl rfl
  have htri := mtv_ex_tri rows n hsep s2 (by constructor <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl
  have hlen : (enc rows).length = 2 * ((rows.map List.length).sum + rows.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  by_cases hn : 3 ≤ n
  · rw [if_pos hn] at h3
    by_cases ht : mtv_triB rows n = true
    · rw [if_pos ht] at htri
      have h4 := hv_ex_initI n s2 rfl rfl rfl
      have h5 := hv_ex_initS n {s2 with I := List.replicate (n - 1) true} rfl rfl rfl
      simp only at h5
      have h6 := hv_ex_takeN n
        {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ []} rfl rfl rfl rfl
      simp only at h6
      have h7 := hv_ex_copy (a := 7) (b := 8) (by decide) (by decide) (by decide)
        {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := hv_tk n y}.st rfl
      simp only [hv_st7, hv_st8, hv_u8] at h7
      have h8 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
        {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := hv_tk n y, Z := hv_tk n y ++ []}.st rfl
      simp only [hv_st7, hv_st6, hv_u7, hv_u6] at h8
      set s9 : hv_HS := {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := [], Z := hv_tk n y ++ [], X := hv_tk n y ++ []}
      have hi : tv_Inv rows n s9 := by
        constructor <;> simp [s9, s2, s0, hv_length_tk]
      have h9 := mtv_ex_mainL rows n Lr hsep (n - 1) s9 hi rfl
        (by simp [s9]; omega) (by simp [s9, hv_length_tk])
      simp only [s9, s2, s0, List.append_nil] at h3 h4 h5 h6 h7 h8 h9 htri
      rw [show (n - 1 + 1) = n by omega] at h9
      refine (ExecLe.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm (htri.seq_norm
        (h4.seq_norm (h5.seq_norm (h6.seq_norm (h7.seq_norm h8)))))))) h9).cast
        (by simp [hn, ht]) ?_
      simp [hv_length_tk, mtv_Trun]
      simp only [← hn']
      omega
    · rw [if_neg ht] at htri
      refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (h3.seq_norm
        (ExecLe.seq_halt htri))))).cast (by simp [hn, ht]) ?_
      simp [mtv_Trun, s2, s0]
      simp only [← hn']
      omega
  · rw [if_neg hn] at h3
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3)))).cast
      (by simp [hn]) ?_
    simp [mtv_Trun]
    omega

/-! ## The running time -/

/-- Time bound of the verifier. -/
def mtv_Tver (L : ℕ) : ℕ := 400 * (L + 2) ^ 5

theorem mtv_loopB (n Q T c k : ℕ) (hn : n ≤ Q) (hQ : 2 ≤ Q) (hk : 1 ≤ k) (hT : T ≤ c * Q ^ k) :
    n * (T + 2) + 7 * n + 12 ≤ (c + 10) * Q ^ (k + 1) := by
  have hB : Q ^ (k + 1) = Q * Q ^ k := by ring
  have hQk : Q ^ 2 ≤ Q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm : n * (T + 2) ≤ Q * (c * Q ^ k + 2) := Nat.mul_le_mul hn (by omega)
  have e : Q * (c * Q ^ k + 2) = c * Q ^ (k + 1) + 2 * Q := by rw [hB]; ring
  have hq : 9 * Q + 12 ≤ 10 * Q ^ 2 := by nlinarith
  rw [add_mul]
  omega

theorem mtv_bound (L W t n S b : ℕ) (rows : List (List SatSym)) (h1 : b + S + (n + 1) = t)
    (h2 : t ≤ W) (h3 : 2 * W ≤ L) (hn : rows.length = n) (hS : (rows.map List.length).sum = S)
    (he : (enc rows).length = 2 * (S + n)) :
    3 * L + 4 + (4 * W + 6 + (2 * (2 * t) + 2 + (3 * b + 3 + (2 * b + 2 +
      mtv_Trun rows L b)))) ≤ mtv_Tver L := by
  set Q := L + 2 with hQ
  have hQ2 : 2 ≤ Q := by omega
  have hnQ : n ≤ Q := by omega
  have hLm : 2 * (S + n) ≤ Q := by omega
  have hTsc : hv_Tsc n rows ≤ 25 * Q ^ 2 := by
    rw [hv_Tsc_eq, hS, hn]
    have := Nat.mul_le_mul hnQ (show 7 * n + 20 ≤ 7 * Q + 20 by omega)
    nlinarith
  have hTs : mtv_Ts n rows (2 * (S + n)) ≤ 200 * Q ^ 2 := by
    unfold mtv_Ts mtv_Te; nlinarith
  have hTin : mtv_Tin n rows (2 * (S + n)) ≤ 210 * Q ^ 3 :=
    mtv_loopB n Q _ 200 2 hnQ hQ2 (by omega) hTs
  have hTmB : mtv_TmB n rows (2 * (S + n)) ≤ 220 * Q ^ 3 := by
    unfold mtv_TmB
    have : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hTmid : mtv_Tmid n rows (2 * (S + n)) ≤ 230 * Q ^ 4 :=
    mtv_loopB n Q _ 220 3 hnQ hQ2 (by omega) hTmB
  have hTtri : mtv_Ttri n rows (2 * (S + n)) ≤ 240 * Q ^ 5 :=
    mtv_loopB n Q _ 230 4 hnQ hQ2 (by omega) hTmid
  have hTb : tv_Tb n (2 * (S + n)) (hv_Tsc n rows) 0 + 1 ≤ 100 * Q ^ 2 := by
    unfold tv_Tb; nlinarith
  have hnb : n * (tv_Tb n (2 * (S + n)) (hv_Tsc n rows) 0 + 1) ≤ Q * (100 * Q ^ 2) :=
    Nat.mul_le_mul hnQ hTb
  have e3 : Q * (100 * Q ^ 2) = 100 * Q ^ 3 := by ring
  have h35 : Q ^ 3 ≤ Q ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h15 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold mtv_Trun mtv_Tver
  rw [he, hn, ← hQ]
  omega

theorem mtv_exec_ver (z : Str) :
    ExecLe mtv_ver (init [z]).stk (.halt (mtv_vres (dec z).1 (dec z).2)) (mtv_Tver z.length) := by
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
      (hv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c (hv_s0 y (enc (clauses w))).st r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 1) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have hsep := sep_not_mem_clauses w
  unfold mtv_vres mtv_ver
  rcases hcw : clauses w with _ | ⟨Bd, M⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq tv_frL (.seq (move 10 14) (.seq mtv_pre mtv_mainL)))
        (hv_s0 y (enc [])).st (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)).cast
        rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    have : z.length + 2 ≤ (z.length + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    simp only [htl, mtv_Tver]; omega
  · rw [hcw] at hsum hsep hpre hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hF := tv_ex_fr (enc M) Bd (hv_s0 y (enc (Bd :: M))) (hsep Bd (by simp))
      (by simp [enc_cons])
    simp only [List.append_nil] at hF
    have hM2 := exec_move (a := 10) (b := 14) (by decide) _
      {hv_s0 y (enc (Bd :: M)) with M := enc M, T := (sv_bits Bd).reverse}.st rfl
    simp only [hv_u10, hv_u14, hv_st10, hv_st14, List.reverse_reverse, List.append_nil] at hM2
    have hR := mtv_ex_run M (sv_bits Bd) y z.length (by omega)
      (fun r hr => hsep r (by simp [hr]))
    have hbl : (sv_bits Bd).length = Bd.length := by simp [sv_bits]
    rw [hbl] at hR
    refine (hpre _ _ _ (hF.seq_norm ((ExecLe.of hM2).seq_norm hR))).cast rfl ?_
    have hen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    simp only [htl, List.length_reverse, hbl]
    exact mtv_bound z.length w.length (trunc w).length M.length (M.map List.length).sum
      Bd.length M (by omega) hw (by omega) rfl rfl hen

theorem mtv_Tver_le (n : ℕ) : mtv_Tver n ≤ tb 14 n := by
  unfold mtv_Tver tb
  have h9 : 2 ^ 9 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have e : (n + 2) ^ 14 = (n + 2) ^ 9 * (n + 2) ^ 5 := by ring
  rw [e]
  have : 400 ≤ (n + 2) ^ 9 := le_trans (by norm_num) h9
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.MTsp
