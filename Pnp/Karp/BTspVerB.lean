import Pnp.Karp.BTspVer

/-!
# BOTTLENECK TRAVELING SALESMAN ∈ NP: the whole verifier and its running time

`btv_ver` is `tv_ver` (`Pnp/Karp/TspVer.lean`) with the main loop `btv_mainL`.
`btv_exec_ver`: it halts with `btv_vres (dec z).1 (dec z).2` within `btv_Tver |z|` steps.
-/

namespace Pnp.Karp.BTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp

def btv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq tv_frL (.seq (move 10 14)
    (.seq hv_pre btv_mainL)))))

/-- The answer of the verifier on `(w, y)`. -/
def btv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | Bd :: M => decide (3 ≤ M.length) &&
      btv_mainF M M.length (hv_tk M.length y) (sv_bits Bd) (M.length - 1) (y.drop M.length)
        (hv_tk M.length y) (List.replicate M.length false)

theorem btv_ex_run (rows : List (List SatSym)) (Bd : Str) (y : Str) (Lr : ℕ) (hy : y.length ≤ Lr)
    (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq hv_pre btv_mainL) {hv_s0 y (enc rows) with H := Bd}.st
      (.halt (decide (3 ≤ rows.length) && btv_mainF rows rows.length (hv_tk rows.length y) Bd
        (rows.length - 1) (y.drop rows.length) (hv_tk rows.length y)
        (List.replicate rows.length false)))
      (10 * (enc rows).length + 60 * rows.length + 3 * Lr + 70 +
        (rows.length * (btv_Tb rows.length (enc rows).length (hv_Tsc rows.length rows)
          Bd.length + 1) + 2 * Lr + 4 * rows.length + 10)) := by
  set n := rows.length
  set s0 : hv_HS := {hv_s0 y (enc rows) with H := Bd}
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s0] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {s0 with Q := enc rows} (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil, s0] at h2
  set s2 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h3 := hv_ex_chk3 n s2 rfl rfl rfl
  have hlen : (enc rows).length = 2 * ((rows.map List.length).sum + rows.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  by_cases hn : 3 ≤ n
  · rw [if_pos hn] at h3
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
    have h9 := btv_ex_mainL rows n Lr hsep (n - 1) s9 hi (by simp [s9, s2, s0]) rfl
      (by simp [s9]; omega) (by simp [s9, hv_length_tk])
    simp only [s9, s2, s0, List.append_nil] at h3 h4 h5 h6 h7 h8 h9
    rw [show (n - 1 + 1) = n by omega] at h9
    refine (ExecLe.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (h6.seq_norm (h7.seq_norm h8))))))) h9).cast (by simp [hn]) ?_
    simp [hv_length_tk]
    omega
  · rw [if_neg hn] at h3
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3)))).cast
      (by simp [hn]) ?_
    simp
    omega

/-- Time bound of the verifier. -/
def btv_Tver (L : ℕ) : ℕ := 400 * (L + 2) ^ 3

theorem btv_exec_ver (z : Str) :
    ExecLe btv_ver (init [z]).stk (.halt (btv_vres (dec z).1 (dec z).2)) (btv_Tver z.length) := by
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
  unfold btv_vres btv_ver
  rcases hcw : clauses w with _ | ⟨Bd, M⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq tv_frL (.seq (move 10 14) (.seq hv_pre btv_mainL)))
        (hv_s0 y (enc [])).st (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)).cast
        rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    have : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    simp only [htl, btv_Tver]; omega
  · rw [hcw] at hsum hsep hpre hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hF := tv_ex_fr (enc M) Bd (hv_s0 y (enc (Bd :: M))) (hsep Bd (by simp))
      (by simp [enc_cons])
    simp only [List.append_nil] at hF
    have hM2 := exec_move (a := 10) (b := 14) (by decide) _
      {hv_s0 y (enc (Bd :: M)) with M := enc M, T := (sv_bits Bd).reverse}.st rfl
    simp only [hv_u10, hv_u14, hv_st10, hv_st14, List.reverse_reverse, List.append_nil] at hM2
    have hR := btv_ex_run M (sv_bits Bd) y z.length (by omega)
      (fun r hr => hsep r (by simp [hr]))
    refine (hpre _ _ _ (hF.seq_norm ((ExecLe.of hM2).seq_norm hR))).cast rfl ?_
    have hen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    rw [hv_Tsc_eq]
    simp only [btv_Tb, htl, hen, sv_bits, List.length_map, List.length_reverse]
    set L := z.length
    set n := M.length
    set S := (M.map List.length).sum
    set b := Bd.length
    have hn : n ≤ L := by omega
    have hD : S + n ≤ L := by omega
    have hb : b ≤ L := by omega
    have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
    have hnD : n * (S + n) ≤ L * L := Nat.mul_le_mul hn hD
    have hnb : n * b ≤ L * L := Nat.mul_le_mul hn hb
    have hnS : n * S ≤ L * L := Nat.mul_le_mul hn (by omega)
    have hnnn : n * (n * n) ≤ L * (L * L) := Nat.mul_le_mul hn hnn
    unfold btv_Tver
    nlinarith

theorem btv_Tver_le (n : ℕ) : btv_Tver n ≤ tb 12 n := by
  unfold btv_Tver tb
  have h9 : 2 ^ 9 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have e : (n + 2) ^ 12 = (n + 2) ^ 9 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 400 ≤ (n + 2) ^ 9 := le_trans (by norm_num) h9
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.BTsp
