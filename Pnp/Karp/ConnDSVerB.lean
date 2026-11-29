import Pnp.Karp.ConnDSVerA

/-!
# CONNECTED DOMINATING SET ∈ NP: the whole verifier program

For the rows `kr :: rows` of the instance (`k = |kr|`, `n = |rows|`) and the certificate `y`
(`P = hsv_pad y n`: bit `u` says `u ∈ D`; the length of `y.drop n` is the number of rounds),
the verifier `cdv_ver`

1. parses and reads `kr` into the unary `k` (stack `6`);
2. runs pass 1 of the DOMINATING SET verifier on `y` (`|P| ≤ k`), keeps `y.drop n` as the
   round counter (stack `11`) and the mask `P` (stack `12`, reversed);
3. computes the start vector `S₀ = cdv_first false P` (the first vertex of `P`) and runs
   pass 1 on it;
4. runs `|y.drop n|` restricted rounds `V ↦ kcv_step rows V ∧ P` from `S₀`, giving `Rch`;
5. runs one unrestricted round and accepts iff `kcv_step rows Rch` is all `true`
   (`Rch` dominates).

`cdv_exec_ver`: the program halts with `cdv_vres (dec z).1 (dec z).2` within
`cdv_Tver |z| ≤ tb 12 |z|` steps.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.KCenter

/-! ## The program -/

def cdv_mid : Cmd :=
  .seq (move 7 3) (.seq (drain 8) (.seq (move 0 11)
    (.seq (move 10 4) (.seq cdv_fL (.seq (drain 9) (.seq (move 13 0) (.seq (move 5 10)
    (.seq (move 10 12) (.seq (.push 6 true) (.seq dsv_aL (.seq (move 7 3) (.seq (move 5 4)
    (move 10 9)))))))))))))

def cdv_main : Cmd :=
  .seq dsv_bL (.seq dsv_aL (.seq cdv_mid (.seq cdv_rL (.seq (kcv_round false) (kcv_fin false)))))

/-- The verifier. -/
def cdv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) cdv_main))

/-- The answer of the verifier on the rows `L` and the certificate `y`. -/
def cdv_lres : List (List SatSym) → Str → Bool
  | kr :: rows, y => decide ((hsv_pad y rows.length).count true ≤ kr.length) &&
      (kcv_step rows (cdv_rit rows (hsv_pad y rows.length) (y.drop rows.length).length
        (cdv_first false (hsv_pad y rows.length)))).all id
  | [], _ => false

/-- The answer of the verifier on `(w, y)`. -/
def cdv_vres (w : List SatSym) (y : Str) : Bool := cdv_lres (clauses w) y

theorem cdv_first_count_true : ∀ (Y : Str), (cdv_first true Y).count true = 0
  | [] => rfl
  | y :: Y => by simp [cdv_first, cdv_first_count_true Y]

theorem cdv_first_count : ∀ (f : Bool) (X : Str), (cdv_first f X).count true ≤ 1
  | _, [] => by simp [cdv_first]
  | f, x :: X => by
    have h := cdv_first_count (f || x) X
    cases f <;> cases x <;> simp_all [cdv_first, cdv_first_count_true]

theorem cdv_pad_self (X : Str) : hsv_pad X X.length = X := by
  have := kcv_pad_app X []; rwa [List.append_nil] at this

/-! ## The middle part -/

theorem cdv_ex_mid (rows : List (List SatSym)) (hrs : ∀ r ∈ rows, sep ∉ r) (yd P Dm : Str)
    (hPl : P.length = rows.length) (a : ℕ) :
    ExecLe cdv_mid (kcv_st yd [] [] P.reverse (List.replicate a true) (enc rows).reverse Dm []
        P.reverse [] [] [])
      (.norm (kcv_st [] (enc rows) (cdv_first false P) []
        (List.replicate (a + 1 - (cdv_first false P).count true) true) []
        (dsv_dm rows (cdv_first false P) []) (cdv_first false P) [] yd.reverse P.reverse []))
      (25 * (enc rows).length + 2 * Dm.length + 2 * yd.length + 40) := by
  set n := rows.length
  set Lr := enc rows
  set K1 := List.replicate a true
  have hEl : Lr.length = 2 * ((rows.map List.length).sum + n) := dsv_enc_length rows
  have hM2 := exec_move (a := 7) (b := 3) (by decide) _ _ (kcv_st_7 (R := yd)
    (Q := []) (V := []) (W := P.reverse) (C := Lr.reverse) (K := K1) (D := Dm) (E := [])
    (F := P.reverse) (G := []) (H := []) (I := []))
  simp only [kcv_u7, kcv_u3, kcv_st_3, List.reverse_reverse, List.append_nil] at hM2
  have hD3 := exec_drain 8 Dm _ (kcv_st_8 (R := yd) (Q := Lr) (V := []) (W := P.reverse)
    (K := K1) (C := []) (E := []) (F := P.reverse) (G := []) (H := []) (I := []))
  rw [kcv_u8] at hD3
  have hM4 := exec_move (a := 0) (b := 11) (by decide) _ _ (kcv_st_0 (Q := Lr)
    (R := yd) (V := []) (W := P.reverse) (K := K1) (C := []) (D := []) (E := [])
    (F := P.reverse) (G := []) (H := []) (I := []))
  simp only [kcv_u0, kcv_u11, kcv_st_11, List.append_nil] at hM4
  have hM5 := exec_move (a := 10) (b := 4) (by decide) _ _ (kcv_st_10 (R := [])
    (Q := Lr) (V := []) (W := P.reverse) (K := K1) (C := []) (D := []) (E := [])
    (F := P.reverse) (G := yd.reverse) (H := []) (I := []))
  simp only [kcv_u10, kcv_u4, kcv_st_4, List.reverse_reverse, List.append_nil] at hM5
  have hF := cdv_ex_fL [] Lr P.reverse K1 [] [] [] yd.reverse [] P false []
  simp only [cdv_fl, Bool.false_eq_true, if_false, Bool.false_or, List.append_nil] at hF
  set S0 := cdv_first false P
  have hS0l : S0.length = n := by rw [cdv_first_length, hPl]
  have hD7 := exec_drain 9 _ _ (kcv_st_9 (R := []) (Q := Lr) (V := []) (W := P.reverse)
    (K := K1) (C := []) (D := []) (E := cdv_fl (P.any id)) (F := []) (G := yd.reverse)
    (H := []) (I := S0.reverse))
  have hfl : (cdv_fl (P.any id)).length ≤ 1 := by unfold cdv_fl; split_ifs <;> simp
  simp only [cdv_fl] at hD7 hfl
  rw [kcv_u9] at hD7
  have hM8 := exec_move (a := 13) (b := 0) (by decide) _ _ (kcv_st_13 (R := [])
    (Q := Lr) (V := []) (W := P.reverse) (K := K1) (C := []) (D := []) (E := []) (F := [])
    (G := yd.reverse) (H := []) (I := S0.reverse))
  simp only [kcv_u13, kcv_u0, kcv_st_0, List.reverse_reverse, List.append_nil] at hM8
  have hM9 := exec_move (a := 5) (b := 10) (by decide) _ _ (kcv_st_5 (R := S0)
    (Q := Lr) (V := []) (W := P.reverse) (K := K1) (C := []) (D := []) (E := []) (F := [])
    (G := yd.reverse) (H := []) (I := []))
  simp only [kcv_u5, kcv_u10, kcv_st_10, List.reverse_reverse, List.append_nil] at hM9
  have hM10 := exec_move (a := 10) (b := 12) (by decide) _ _ (kcv_st_10 (R := S0)
    (Q := Lr) (V := []) (W := []) (K := K1) (C := []) (D := []) (E := []) (F := P)
    (G := yd.reverse) (H := []) (I := []))
  simp only [kcv_u10, kcv_u12, kcv_st_12, List.append_nil] at hM10
  have hP11 := ExecLe.push 6 true (kcv_st S0 Lr [] [] K1 [] [] [] [] yd.reverse P.reverse [])
  rw [kcv_st_6, kcv_u6] at hP11
  have hK1 : true :: K1 = List.replicate (a + 1) true := by simp [K1, List.replicate_succ]
  rw [hK1] at hP11
  have h12 := kcv_frame (c := dsv_aL) (by decide) yd.reverse P.reverse []
    (dsv_ex_pass1 rows S0 [] [] [] [] (a + 1) hrs)
  have hpadS : hsv_pad S0 rows.length = S0 := by
    rw [show rows.length = S0.length from hS0l.symm]; exact cdv_pad_self S0
  have hcS : S0.count true ≤ a + 1 := by
    have : S0.count true ≤ 1 := cdv_first_count false P
    omega
  rw [hpadS, if_pos hcS, show S0.drop rows.length = [] from
    List.drop_eq_nil_of_le (by rw [hS0l])] at h12
  simp only [kcv_gres, kcv_st_glue, List.append_nil] at h12
  set K2 := List.replicate (a + 1 - S0.count true) true
  have hM13a := exec_move (a := 7) (b := 3) (by decide) _ _ (kcv_st_7 (R := [])
    (Q := []) (V := []) (W := S0.reverse) (C := Lr.reverse) (K := K2)
    (D := dsv_dm rows S0 []) (E := []) (F := S0.reverse) (G := yd.reverse)
    (H := P.reverse) (I := []))
  simp only [kcv_u7, kcv_u3, kcv_st_3, List.reverse_reverse, List.append_nil] at hM13a
  have hM13b := exec_move (a := 5) (b := 4) (by decide) _ _ (kcv_st_5 (R := [])
    (Q := Lr) (V := []) (W := S0.reverse) (K := K2) (C := []) (D := dsv_dm rows S0 [])
    (E := []) (F := S0.reverse) (G := yd.reverse) (H := P.reverse) (I := []))
  simp only [kcv_u5, kcv_u4, kcv_st_4, List.reverse_reverse, List.append_nil] at hM13b
  have hM13c := exec_move (a := 10) (b := 9) (by decide) _ _ (kcv_st_10 (R := [])
    (Q := Lr) (V := S0) (W := []) (K := K2) (C := []) (D := dsv_dm rows S0 [])
    (E := []) (F := S0.reverse) (G := yd.reverse) (H := P.reverse) (I := []))
  simp only [kcv_u10, kcv_u9, kcv_st_9, List.reverse_reverse, List.append_nil] at hM13c
  unfold cdv_mid
  refine ((ExecLe.of hM2).seq_norm ((ExecLe.of hD3).seq_norm
    ((ExecLe.of hM4).seq_norm ((ExecLe.of hM5).seq_norm (hF.seq_norm
    ((ExecLe.of hD7).seq_norm ((ExecLe.of hM8).seq_norm ((ExecLe.of hM9).seq_norm
    ((ExecLe.of hM10).seq_norm (hP11.seq_norm (h12.seq_norm ((ExecLe.of hM13a).seq_norm
    ((ExecLe.of hM13b).seq_norm (ExecLe.of hM13c)))))))))))))).cast rfl ?_
  simp only [List.length_reverse, hPl, hS0l]
  omega

/-! ## The main part -/

theorem cdv_ex_main (y : Str) (L : List (List SatSym)) (hL : ∀ c ∈ L, sep ∉ c) :
    ExecLe cdv_main (kcv_st y (enc L) [] [] [] [] [] [] [] [] [] [])
      (.halt (cdv_lres L y))
      (200 * (y.length + (L.map List.length).sum + L.length + 2) ^ 2) := by
  unfold cdv_main
  match L, hL with
  | [], _ =>
    exact (ExecLe.seq_halt (kcv_frameH (by decide) [] [] []
      (dsv_ex_bdEnd y [] [] [] [] [] [] []))).cast rfl (by
        have : 1 ≤ (y.length + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
        simp; omega)
  | kr :: rows, hL =>
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hL r (by simp [hr])
    have hB := kcv_frameN (by decide) [] [] []
      (dsv_ex_bd y (enc rows) [] [] [] [] [] [] kr 0 (hL kr (by simp)))
    simp only [List.replicate_zero, Nat.add_zero, ← enc_cons] at hB
    have hPl : (hsv_pad y rows.length).length = rows.length := hsv_pad_length _ _
    have h1 := kcv_frame (c := dsv_aL) (by decide) [] [] []
      (dsv_ex_pass1 rows y [] [] [] [] kr.length hrs)
    have hEl := dsv_enc_length rows
    have X0 : 1 ≤ (y.length + (kr.length + (rows.map List.length).sum) + (rows.length + 1)
      + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    by_cases hc : (hsv_pad y rows.length).count true ≤ kr.length
    · rw [if_pos hc] at h1
      simp only [kcv_gres, kcv_st_glue, List.append_nil] at h1
      have hM := cdv_ex_mid rows hrs (y.drop rows.length) (hsv_pad y rows.length)
        (dsv_dm rows y []) hPl (kr.length - (hsv_pad y rows.length).count true)
      obtain ⟨k3, hR⟩ := cdv_ex_rL [] rows hrs _ hPl (y.drop rows.length).reverse
        (cdv_first false (hsv_pad y rows.length)) _
        (by rw [cdv_first_length, hPl])
      rw [List.length_reverse] at hR
      have hRl := cdv_rit_length rows (hsv_pad y rows.length) hPl (y.drop rows.length).length
        (cdv_first false (hsv_pad y rows.length)) (by rw [cdv_first_length, hPl])
      have h15 := kcv_ex_round false [] [] rows hrs _ hRl k3 (hsv_pad y rows.length).reverse
      rw [if_pos (by simp [kcv_cost])] at h15
      simp only [show ∀ V, kcv_cost false rows.length V = 0 by simp [kcv_cost],
        List.drop_zero] at h15
      have h16 := kcv_ex_fin _ _ (kcv_st_4 (R := []) (Q := enc rows) (W := [])
        (V := kcv_step rows (cdv_rit rows (hsv_pad y rows.length) (y.drop rows.length).length
          (cdv_first false (hsv_pad y rows.length))))
        (K := List.replicate (rows.length + k3 - (kcv_step rows (cdv_rit rows
          (hsv_pad y rows.length) (y.drop rows.length).length
          (cdv_first false (hsv_pad y rows.length)))).count true) true) (C := [])
        (D := dsv_dm rows (kcv_step rows (cdv_rit rows (hsv_pad y rows.length)
          (y.drop rows.length).length (cdv_first false (hsv_pad y rows.length)))) [])
        (E := kcv_step rows (cdv_rit rows (hsv_pad y rows.length) (y.drop rows.length).length
          (cdv_first false (hsv_pad y rows.length))))
        (F := []) (G := []) (H := (hsv_pad y rows.length).reverse) (I := []))
      refine (hB.seq_norm (h1.seq_norm (hM.seq_norm (hR.seq_norm (h15.seq_norm h16))))).cast
        (by simp [cdv_lres, hc]) ?_
      have hTr : cdv_Tr rows = 40 * (enc rows).length + 40 := rfl
      have hkTr : kcv_Tr rows = 32 * (enc rows).length + 26 := rfl
      have hDm : (dsv_dm rows y []).length ≤ (rows.map List.length).sum := by
        have := kcv_dm_length rows y []; simpa using this
      have hyd : (y.drop rows.length).length ≤ y.length := by simp
      simp only [kcv_step_length]
      generalize (y.drop rows.length).length = d at hyd ⊢
      generalize (dsv_dm rows y []).length = e at hDm ⊢
      generalize hXd : y.length + (kr.length + (rows.map List.length).sum) + (rows.length + 1)
        + 2 = X at X0
      have hX0 : 2 ≤ X := by omega
      have hT1 : cdv_Tr rows + 1 ≤ 81 * X := by rw [hTr, hEl]; omega
      have hX : (d + 1) * (cdv_Tr rows + 1) ≤ 81 * (X * X) := by
        calc (d + 1) * (cdv_Tr rows + 1) ≤ X * (81 * X) := Nat.mul_le_mul (by omega) hT1
          _ = 81 * (X * X) := by ring
      have hX2 : 100 * X ≤ 50 * (X * X) := by nlinarith
      have hsq : X ^ 2 = X * X := sq X
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [show y.length + (kr.length + (rows.map List.length).sum) + (rows.length + 1) + 2 = X
        from hXd, hsq]
      rw [Nat.add_mul, one_mul] at hX
      omega
    · rw [if_neg hc] at h1
      simp only [kcv_gres] at h1
      refine (hB.seq_norm (ExecLe.seq_halt h1)).cast (by simp [cdv_lres, hc]) ?_
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h2 : ∀ x : ℕ, x ≤ x ^ 2 := fun x => by nlinarith
      have := h2 (y.length + (kr.length + (rows.map List.length).sum) + (rows.length + 1) + 2)
      omega

/-! ## The whole verifier -/

/-- Time bound of the verifier. -/
def cdv_Tver (n : ℕ) : ℕ := 1000 * (n + 2) ^ 2

theorem cdv_exec_ver (z : Str) :
    ExecLe cdv_ver (init [z]).stk (.halt (cdv_vres (dec z).1 (dec z).2)) (cdv_Tver z.length) := by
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
      kcv_st y (enc (clauses w)) [] [] [] [] [] [] [] [] [] [] := by
    rw [kcv_st_nil]
    funext j
    simp only [σ₂, σ₁, dsv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hR := cdv_ex_main y (clauses w) (sep_not_mem_clauses w)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [show y.length + ((clauses w).map List.length).sum + (clauses w).length + 2 =
    y.length + (trunc w).length + 2 by omega, htl]
  have h2 : y.length + (trunc w).length + 2 ≤ z.length + 2 := by omega
  have h3 := Nat.pow_le_pow_left h2 2
  unfold cdv_Tver
  nlinarith

theorem cdv_Tver_le (n : ℕ) : cdv_Tver n ≤ tb 12 n := by
  unfold cdv_Tver tb
  have hm : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  norm_num at hm
  have e : (n + 2) ^ 12 = (n + 2) ^ 10 * (n + 2) ^ 2 := by ring
  have : 1024 * (n + 2) ^ 2 ≤ (n + 2) ^ 10 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hm
  nlinarith

end Pnp.Karp.ConnDS
