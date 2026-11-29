import Pnp.Karp.KCenterVerB

/-!
# K-CENTER / K-MEDIAN ∈ NP: the whole verifier program

For the rows `kr :: br :: rows` of the instance (`K = |kr|`, `B = |br|`, `n = |rows|`) and the
certificate `y` (bit `u`: is `u < n` a center), the verifier `kcv_ver m`

1. parses (`phaseA`, `trimC 2`, `move 2 3`), reads `kr` into the unary `K` (stack `6`) and
   `br` into the round counter (stack `11`: `B` rounds for K-center, `B + 1` for K-median)
   and, for K-median, into the budget `H` (stack `12`) (`kcv_mid`); fewer rows: reject;
2. runs pass 1 of the DOMINATING SET verifier on `y` (`P = hsv_pad y n`, `|P| ≤ K`);
3. runs the rounds `kcv_rL` (`Pnp/Karp/KCenterVerB.lean`): the layers `V_0 = P`,
   `V_{t+1} = kcv_step rows V_t`; for K-median every `false` bit of `V_0, …, V_B` costs one
   unit of `H`;
4. K-center: accepts iff `V_B` is all `true` (`kcv_chk`); K-median: accepts.

`kcv_exec_ver`: the program halts with `kcv_vres m (dec z).1 (dec z).2` within
`kcv_Tver |z| ≤ tb 10 |z|` steps.
-/

namespace Pnp.Karp.KCenter

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## The program -/

def kcv_mid : Bool → Cmd
  | false => .seq (move 6 12) (.seq dsv_bL (.seq (move 6 11) (move 12 6)))
  | true => .seq (move 6 13) (.seq dsv_bL (.seq (copyVia 6 12 2) (.seq (move 6 11)
      (.seq (.push 11 true) (move 13 6)))))

def kcv_chk : Cmd := .loop (.pop 4 .brk (.halt false) .skip)

def kcv_fin : Bool → Cmd
  | false => .seq kcv_chk (.halt true)
  | true => .halt true

def kcv_main (m : Bool) : Cmd :=
  .seq dsv_bL (.seq (kcv_mid m) (.seq dsv_aL (.seq (move 7 3) (.seq (move 5 4)
    (.seq (move 10 9) (.seq (kcv_rL m) (kcv_fin m)))))))

/-- The verifier (`m = false`: K-center, `m = true`: K-median). -/
def kcv_ver (m : Bool) : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (kcv_main m)))

/-- The final test on `P = V_0`. -/
def kcv_fres (m : Bool) (rows : List (List SatSym)) (b : ℕ) (P : Str) : Bool :=
  if m then decide (kcv_tc true rows (b + 1) P ≤ b) else (kcv_it rows b P).all id

/-- The answer of the verifier on the rows `L` and the certificate `y`. -/
def kcv_lres (m : Bool) : List (List SatSym) → Str → Bool
  | kr :: br :: rows, y => decide ((hsv_pad y rows.length).count true ≤ kr.length) &&
      kcv_fres m rows br.length (hsv_pad y rows.length)
  | _, _ => false

/-- The answer of the verifier on `(w, y)`. -/
def kcv_vres (m : Bool) (w : List SatSym) (y : Str) : Bool := kcv_lres m (clauses w) y

/-! ## Pieces -/

theorem kcv_tc_false (rows : List (List SatSym)) : ∀ (t : ℕ) (V : Str), kcv_tc false rows t V = 0
  | 0, _ => rfl
  | t + 1, V => by simp [kcv_tc, kcv_cost, kcv_tc_false rows t]

theorem kcv_ex_chk : ∀ (V : Str) (σ : ℕ → Str), σ 4 = V →
    ExecLe kcv_chk σ (if V.all id then .norm (update σ 4 []) else .halt false) (2 * V.length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by simp only [List.all_nil, if_true]; rw [← h, update_eq_self]) (by simp)
  | false :: V, σ, h => (ExecLe.loop_halt (ExecLe.pop_cons h (ExecLe.halt false _))).cast
      (by simp) (by simp)
  | true :: V, σ, h => by
    have ih := kcv_ex_chk V (update σ 4 V) (by simp)
    have hb : ExecLe (.pop 4 .brk (.halt false) .skip) σ (.norm (update σ 4 V)) 2 :=
      ExecLe.pop_cons h (ExecLe.skip _)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [update_idem]

theorem kcv_ex_fin (V : Str) (σ : ℕ → Str) (h : σ 4 = V) :
    ExecLe (kcv_fin false) σ (.halt (V.all id)) (2 * V.length + 3) := by
  have := kcv_ex_chk V σ h
  by_cases hv : V.all id = true
  · rw [if_pos hv] at this
    exact (this.seq_norm (ExecLe.halt true _)).cast (by rw [hv]) le_rfl
  · rw [if_neg hv] at this
    exact (ExecLe.seq_halt this).cast (by simp_all) (by omega)

theorem kcv_ex_mid (m : Bool) (y Q : Str) (br : List SatSym) (hbr : sep ∉ br) (a : ℕ) :
    ExecLe (kcv_mid m)
      (kcv_st y (br.flatMap ic ++ false :: false :: Q) [] [] (List.replicate a true) [] [] [] []
        [] [] [])
      (.norm (kcv_st y Q [] [] (List.replicate a true) [] [] [] []
        (List.replicate (if m then br.length + 1 else br.length) true)
        (if m then List.replicate br.length true else []) []))
      (4 * a + 11 * br.length + 20) := by
  cases m
  · have hM1 := exec_move (a := 6) (b := 12) (by decide) (List.replicate a true)
      (kcv_st y (br.flatMap ic ++ false :: false :: Q) [] [] (List.replicate a true) [] [] [] []
        [] [] []) rfl
    simp only [kcv_u6, kcv_u12, kcv_st_12, List.append_nil, List.reverse_replicate] at hM1
    have hB := kcv_frameN (by decide) [] (List.replicate a true) []
      (dsv_ex_bd y Q [] [] [] [] [] [] br 0 hbr)
    simp only [List.replicate_zero, Nat.add_zero] at hB
    have hM2 := exec_move (a := 6) (b := 11) (by decide) (List.replicate br.length true)
      (kcv_st y Q [] [] (List.replicate br.length true) [] [] [] [] [] (List.replicate a true) [])
      rfl
    simp only [kcv_u6, kcv_u11, kcv_st_11, List.append_nil, List.reverse_replicate] at hM2
    have hM3 := exec_move (a := 12) (b := 6) (by decide) (List.replicate a true)
      (kcv_st y Q [] [] [] [] [] [] [] (List.replicate br.length true) (List.replicate a true) [])
      rfl
    simp only [kcv_u6, kcv_u12, kcv_st_6, List.append_nil, List.reverse_replicate] at hM3
    exact ((ExecLe.of hM1).seq_norm (hB.seq_norm ((ExecLe.of hM2).seq_norm
      (ExecLe.of hM3)))).cast (by simp) (by simp; omega)
  · have hM1 := exec_move (a := 6) (b := 13) (by decide) (List.replicate a true)
      (kcv_st y (br.flatMap ic ++ false :: false :: Q) [] [] (List.replicate a true) [] [] [] []
        [] [] []) rfl
    simp only [kcv_u6, kcv_u13, kcv_st_13, List.append_nil, List.reverse_replicate] at hM1
    have hB := kcv_frameN (by decide) [] [] (List.replicate a true)
      (dsv_ex_bd y Q [] [] [] [] [] [] br 0 hbr)
    simp only [List.replicate_zero, Nat.add_zero] at hB
    have hC := exec_copyVia (a := 6) (b := 12) (t := 2) (by decide) (by decide) (by decide)
      (kcv_st y Q [] [] (List.replicate br.length true) [] [] [] [] [] [] (List.replicate a true))
      rfl
    simp only [kcv_st_6, kcv_st_12, List.append_nil, kcv_u12] at hC
    have hM2 := exec_move (a := 6) (b := 11) (by decide) (List.replicate br.length true)
      (kcv_st y Q [] [] (List.replicate br.length true) [] [] [] [] []
        (List.replicate br.length true) (List.replicate a true)) rfl
    simp only [kcv_u6, kcv_u11, kcv_st_11, List.append_nil, List.reverse_replicate] at hM2
    have hP := ExecLe.push 11 true (kcv_st y Q [] [] [] [] [] [] [] (List.replicate br.length true)
        (List.replicate br.length true) (List.replicate a true))
    rw [kcv_st_11, kcv_u11, ← List.replicate_succ] at hP
    have hM3 := exec_move (a := 13) (b := 6) (by decide) (List.replicate a true)
      (kcv_st y Q [] [] [] [] [] [] [] (List.replicate (br.length + 1) true)
        (List.replicate br.length true) (List.replicate a true)) rfl
    simp only [kcv_u6, kcv_u13, kcv_st_6, List.append_nil, List.reverse_replicate] at hM3
    exact ((ExecLe.of hM1).seq_norm (hB.seq_norm ((ExecLe.of hC).seq_norm
      ((ExecLe.of hM2).seq_norm (hP.seq_norm (ExecLe.of hM3)))))).cast (by simp)
      (by simp; omega)

theorem kcv_ex_midEnd (m : Bool) (y : Str) (a : ℕ) :
    ExecLe (kcv_mid m) (kcv_st y [] [] [] (List.replicate a true) [] [] [] [] [] [] [])
      (.halt false) (2 * a + 5) := by
  cases m
  · have hM1 := exec_move (a := 6) (b := 12) (by decide) (List.replicate a true)
      (kcv_st y [] [] [] (List.replicate a true) [] [] [] [] [] [] []) rfl
    simp only [kcv_u6, kcv_u12, kcv_st_12, List.append_nil, List.reverse_replicate] at hM1
    exact ((ExecLe.of hM1).seq_norm (ExecLe.seq_halt (kcv_frameH (by decide) [] _ []
      (dsv_ex_bdEnd y [] [] [] [] [] [] [])))).cast rfl (by simp)
  · have hM1 := exec_move (a := 6) (b := 13) (by decide) (List.replicate a true)
      (kcv_st y [] [] [] (List.replicate a true) [] [] [] [] [] [] []) rfl
    simp only [kcv_u6, kcv_u13, kcv_st_13, List.append_nil, List.reverse_replicate] at hM1
    exact ((ExecLe.of hM1).seq_norm (ExecLe.seq_halt (kcv_frameH (by decide) [] [] _
      (dsv_ex_bdEnd y [] [] [] [] [] [] [])))).cast rfl (by simp)

/-! ## The main part -/

theorem kcv_ex_main (m : Bool) (y : Str) (L : List (List SatSym)) (hL : ∀ c ∈ L, sep ∉ c) :
    ExecLe (kcv_main m) (kcv_st y (enc L) [] [] [] [] [] [] [] [] [] [])
      (.halt (kcv_lres m L y)) (100 * ((L.map List.length).sum + L.length + 2) ^ 2) := by
  unfold kcv_main
  match L, hL with
  | [], _ =>
    exact (ExecLe.seq_halt (kcv_frameH (by decide) [] [] []
      (dsv_ex_bdEnd y [] [] [] [] [] [] []))).cast rfl (by simp)
  | [kr], hL =>
    have hB := kcv_frameN (by decide) [] [] []
      (dsv_ex_bd y (enc []) [] [] [] [] [] [] kr 0 (hL kr (by simp)))
    simp only [List.replicate_zero, Nat.add_zero, ← enc_cons] at hB
    exact (hB.seq_norm (ExecLe.seq_halt (kcv_ex_midEnd m y kr.length))).cast rfl
      (by simp; nlinarith)
  | kr :: br :: rows, hL =>
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hL r (by simp [hr])
    have hB := kcv_frameN (by decide) [] [] []
      (dsv_ex_bd y (enc (br :: rows)) [] [] [] [] [] [] kr 0 (hL kr (by simp)))
    simp only [List.replicate_zero, Nat.add_zero, ← enc_cons] at hB
    have hM := kcv_ex_mid m y (enc rows) br (hL br (by simp)) kr.length
    rw [← enc_cons] at hM
    set G := List.replicate (if m then br.length + 1 else br.length) true
    set H := if m then List.replicate br.length true else []
    set n := rows.length
    set P := hsv_pad y n
    have hPl : P.length = n := hsv_pad_length _ _
    have h1 := kcv_frame (c := dsv_aL) (by decide) G H []
      (dsv_ex_pass1 rows y [] [] [] [] kr.length hrs)
    have hEl := dsv_enc_length rows
    by_cases hc : P.count true ≤ kr.length
    · rw [if_pos hc] at h1
      simp only [kcv_gres, kcv_st_glue, List.append_nil] at h1
      have hM6 := exec_move (a := 7) (b := 3) (by decide) _ _ (kcv_st_7 (R := y.drop n)
        (Q := []) (V := []) (W := P.reverse) (C := (enc rows).reverse)
        (K := List.replicate (kr.length - P.count true) true)
        (D := dsv_dm rows y []) (E := []) (F := P.reverse) (G := G) (H := H) (I := []))
      simp only [kcv_u7, kcv_u3, kcv_st_3, List.reverse_reverse, List.append_nil] at hM6
      have hM7 := exec_move (a := 5) (b := 4) (by decide) _ _ (kcv_st_5 (R := y.drop n)
        (Q := enc rows) (V := []) (W := P.reverse)
        (K := List.replicate (kr.length - P.count true) true) (C := [])
        (D := dsv_dm rows y []) (E := []) (F := P.reverse) (G := G) (H := H) (I := []))
      simp only [kcv_u5, kcv_u4, kcv_st_4, List.reverse_reverse, List.append_nil] at hM7
      have hM8 := exec_move (a := 10) (b := 9) (by decide) _ _ (kcv_st_10 (R := y.drop n)
        (Q := enc rows) (V := P) (W := []) (K := List.replicate (kr.length - P.count true) true)
        (C := []) (D := dsv_dm rows y []) (E := []) (F := P.reverse) (G := G) (H := H) (I := []))
      simp only [kcv_u10, kcv_u9, kcv_st_9, List.reverse_reverse, List.append_nil] at hM8
      obtain ⟨k', hR⟩ := kcv_ex_rL m (y.drop n) rows hrs
        (if m then br.length + 1 else br.length) P (kr.length - P.count true) H hPl
      have hdm : dsv_dm rows P [] = dsv_dm rows y [] := kcv_dm_pad rows y []
      rw [hdm] at hR
      have hEl' : (enc rows).length = 2 * ((rows.map List.length).sum + n) := hEl
      have hTR : ∀ t, t ≤ br.length + 1 → t * (kcv_Tr rows + 1) + 30 * (kr.length + br.length +
          (rows.map List.length).sum + rows.length) + 50 ≤
          100 * (kr.length + (br.length + (rows.map List.length).sum) + (rows.length + 1 + 1) + 2) ^ 2 := by
        intro t ht
        have h1 : t * (kcv_Tr rows + 1) ≤ (br.length + 1) * (64 * ((rows.map List.length).sum + n) + 27) :=
          Nat.mul_le_mul ht (by simp only [kcv_Tr]; omega)
        nlinarith
      cases m
      · simp only [Bool.false_eq_true, if_false, kcv_tc_false, H, List.length_nil, le_refl,
          if_true, List.drop_zero] at hR
        have hF := kcv_ex_fin (kcv_it rows br.length P) _ (kcv_st_4 (R := y.drop n)
          (Q := enc rows) (W := []) (K := List.replicate k' true) (C := [])
          (D := dsv_dm rows (kcv_it rows br.length P) []) (E := kcv_it rows br.length P)
          (F := []) (G := []) (H := []) (I := []))
        have := hB.seq_norm (hM.seq_norm (h1.seq_norm ((ExecLe.of hM6).seq_norm
          ((ExecLe.of hM7).seq_norm ((ExecLe.of hM8).seq_norm (hR.seq_norm hF))))))
        refine this.cast (by simp [kcv_lres, kcv_fres, P, n, hc]) ?_
        have := hTR br.length (by omega)
        rw [kcv_it_length rows _ _ hPl]
        simp only [List.length_reverse, hPl, List.map_cons, List.sum_cons, List.length_cons, hEl']
        omega
      · simp only [if_true, H, List.length_replicate] at hR
        have := hTR (br.length + 1) le_rfl
        by_cases ht : kcv_tc true rows (br.length + 1) P ≤ br.length
        · rw [if_pos ht] at hR
          have := hB.seq_norm (hM.seq_norm (h1.seq_norm ((ExecLe.of hM6).seq_norm
            ((ExecLe.of hM7).seq_norm ((ExecLe.of hM8).seq_norm
              (hR.seq_norm (ExecLe.halt true _)))))))
          refine this.cast (by simp [kcv_lres, kcv_fres, P, n, hc, ht]) ?_
          simp only [List.length_reverse, hPl, List.map_cons, List.sum_cons, List.length_cons,
            hEl']
          omega
        · rw [if_neg ht] at hR
          have := hB.seq_norm (hM.seq_norm (h1.seq_norm ((ExecLe.of hM6).seq_norm
            ((ExecLe.of hM7).seq_norm ((ExecLe.of hM8).seq_norm (ExecLe.seq_halt (d := kcv_fin true) hR))))))
          refine this.cast (by simp [kcv_lres, kcv_fres, P, n, hc, ht]) ?_
          simp only [List.length_reverse, hPl, List.map_cons, List.sum_cons, List.length_cons,
            hEl']
          omega
    · rw [if_neg hc] at h1
      simp only [kcv_gres] at h1
      have := hB.seq_norm (hM.seq_norm (ExecLe.seq_halt (d := (move 7 3).seq ((move 5 4).seq
        ((move 10 9).seq ((kcv_rL m).seq (kcv_fin m))))) h1))
      refine this.cast (by simp [kcv_lres, P, n, hc]) ?_
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h2 : ∀ x : ℕ, x ≤ x ^ 2 := fun x => by nlinarith
      have := h2 (kr.length + (br.length + (rows.map List.length).sum) + (rows.length + 1 + 1) + 2)
      omega

/-! ## The whole verifier -/

theorem kcv_st_nil (R Q V W K C D E F : Str) :
    kcv_st R Q V W K C D E F [] [] [] = dsv_st R Q V W K C D E F := by
  rw [← kcv_st_glue]
  funext j
  unfold kcv_glue kcv_X
  by_cases h : j < 11
  · rw [if_pos h]
  · rw [if_neg h]
    simp only [ite_self]
    unfold dsv_st
    repeat rw [if_neg (by omega)]

/-- Time bound of the verifier. -/
def kcv_Tver (n : ℕ) : ℕ := 200 * (n + 2) ^ 2

theorem kcv_exec_ver (m : Bool) (z : Str) :
    ExecLe (kcv_ver m) (init [z]).stk (.halt (kcv_vres m (dec z).1 (dec z).2))
      (kcv_Tver z.length) := by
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
  have hR := kcv_ex_main m y (clauses w) (sep_not_mem_clauses w)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [hsum, htl]
  have h2 : (trunc w).length + 2 ≤ z.length + 2 := by omega
  have h3 := Nat.pow_le_pow_left h2 2
  unfold kcv_Tver
  nlinarith

theorem kcv_Tver_le (n : ℕ) : kcv_Tver n ≤ tb 10 n := by
  unfold kcv_Tver tb
  have hm : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  norm_num at hm
  have e : (n + 2) ^ 10 = (n + 2) ^ 8 * (n + 2) ^ 2 := by ring
  have : 256 * (n + 2) ^ 2 ≤ (n + 2) ^ 8 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hm
  nlinarith

end Pnp.Karp.KCenter
