import Pnp.Karp.DomaticVerA

/-!
# DOMATIC NUMBER ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(`Pnp/Karp/Domatic.lean`, rows `kr :: rows`, `K = |kr|` classes, `n = |rows|` vertices) and a
certificate `y : List Bool`, read as `K` blocks of `n` bits: block `i` is the indicator vector
`Vᵢ` of the class `i` (missing bits are `false`).  The verifier accepts iff every `Vᵢ`
dominates the graph and the `Vᵢ` are pairwise disjoint; for `K = 0` it accepts iff `n = 0`.
Stack layout: see `Pnp/Karp/DomaticVerA.lean`.

Program (`dmv_ver`):
1. `phaseA`, `trimC 2`, `move 2 3`: parse the code of `w`, drop the unfinished tail;
2. `dsv_bL`: read the first row `kr` into the unary `K` on stack `6` (halt `false` if there is
   no row), `move 6 11`: it becomes the class counter;
3. `dmv_k0`: if `K = 0`, halt with "there is no row left";
4. `copyVia 3 12 14`: keep the code of the rows; `dmv_tL`: turn the code into `true^L`;
5. `dmv_cL`: per class (popping the counter; at the end accept): restore the code of the rows
   and the budget `true^L` (`L ≥ n`, so the budget never runs out), run pass 1 of the
   DOMINATING SET verifier (reading the next `n` certificate bits), the stack moves of
   `dsv_ver`, the second pass `dmv_mL` (halt `false` if a vertex is not dominated), the
   disjointness check and union with `U` (`dmv_uL`, halt `false` on a common vertex), and clear
   the work stacks.

`dmv_exec_ver`: the program halts with `dmv_vres (dec z).1 (dec z).2` on every input `z`,
within `dmv_Tver |z|` steps.
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## Semantics -/

/-- What the class loop computes: `k` classes left, `R` the unread certificate bits, `U` the
union of the classes so far. -/
def dmv_go (rows : List (List SatSym)) : ℕ → Str → Str → Bool
  | 0, _, _ => true
  | k + 1, R, U =>
      (dsv_go (hsv_pad R rows.length) rows (dsv_dm rows R []) (hsv_pad R rows.length) &&
        !dmv_meet (hsv_pad R rows.length) U) &&
      dmv_go rows k (R.drop rows.length) (dmv_un (hsv_pad R rows.length) U)

/-- The answer of the verifier on `(w, y)`. -/
def dmv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => if kr.length = 0 then decide (rows = []) else dmv_go rows kr.length y []

theorem dmv_or_length (r : List SatSym) (D : Str) :
    (dsv_or r D).length ≤ r.length + D.length := by
  simp only [dsv_or, List.length_append, dsv_orP_length, List.length_drop]; omega

theorem dmv_dm_length : ∀ (rows : List (List SatSym)) (R D : Str),
    (dsv_dm rows R D).length ≤ D.length + (rows.map List.length).sum
  | [], _, D => by simp [dsv_dm]
  | r :: rows, R, D => by
    simp only [dsv_dm, List.map_cons, List.sum_cons]
    have ih1 := dmv_dm_length rows R.tail (dsv_or r D)
    have ih2 := dmv_dm_length rows R.tail D
    have := dmv_or_length r D
    split_ifs <;> omega

theorem dmv_unP_length : ∀ (V U : Str), (dmv_unP V U).length = V.length
  | [], _ => rfl
  | _ :: V, U => by simp [dmv_unP, dmv_unP_length V U.tail]

/-! ## One class -/

def dmv_body : Cmd :=
  .seq (copyVia 12 3 14) (.seq (copyVia 16 6 14) (.seq dsv_aL (.seq (move 7 3)
    (.seq (move 5 4) (.seq (move 10 9) (.seq dmv_mL (.seq dmv_uL (.seq (move 14 13)
      (.seq (drain 6) (.seq (drain 8) (drain 9)))))))))))

/-- Cost of one class. -/
def dmv_Tb (L S n : ℕ) : ℕ := 14 * L + 18 * S + 39 * n + 28

theorem dmv_ex_body (rows : List (List SatSym)) (hrows : ∀ r ∈ rows, sep ∉ r) (R U X : Str) :
    ExecLe dmv_body
      (dmv_st R [] [] [] [] [] [] [] [] X (enc rows) U []
        (List.replicate (enc rows).length true))
      (if (dsv_go (hsv_pad R rows.length) rows (dsv_dm rows R []) (hsv_pad R rows.length) &&
          !dmv_meet (hsv_pad R rows.length) U) = true then
        .norm (dmv_st (R.drop rows.length) [] [] [] [] [] [] [] [] X (enc rows)
          (dmv_un (hsv_pad R rows.length) U) [] (List.replicate (enc rows).length true))
      else .halt false)
      (dmv_Tb (enc rows).length (rows.map List.length).sum rows.length) := by
  set Y := enc rows
  set L := Y.length
  set Bs := List.replicate L true
  set n := rows.length
  set S := (rows.map List.length).sum
  set P := hsv_pad R n
  set dm := dsv_dm rows R []
  have hPl : P.length = n := hsv_pad_length _ _
  have hBs : Bs.length = L := List.length_replicate
  have hL : L = 2 * (S + n) := dsv_enc_length rows
  have hcnt : P.count true ≤ L := (List.count_le_length).trans (by omega)
  have hdm : dm.length ≤ S := by simpa using dmv_dm_length rows R []
  -- the copies
  have h1 := exec_copyVia (a := 12) (b := 3) (t := 14) (by decide) (by decide) (by decide)
    (dmv_st R [] [] [] [] [] [] [] [] X Y U [] Bs) rfl
  simp only [dmv_st_12, dmv_st_3, List.append_nil, dmv_u3] at h1
  have h2 := exec_copyVia (a := 16) (b := 6) (t := 14) (by decide) (by decide) (by decide)
    (dmv_st R Y [] [] [] [] [] [] [] X Y U [] Bs) rfl
  simp only [dmv_st_16, dmv_st_6, List.append_nil, dmv_u6] at h2
  -- pass 1
  have h3 := dmv_lift (X := X) (Y := Y) (U := U) (T := []) (B := Bs) (by rfl)
    (dsv_ex_pass1 rows R [] [] [] [] L hrows)
  rw [if_pos hcnt] at h3
  simp only [List.append_nil, dmv_glR_norm] at h3
  -- the moves
  have h4 := exec_move (a := 7) (b := 3) (by decide) _
    (dmv_st (R.drop n) [] [] P.reverse (List.replicate (L - P.count true) true) Y.reverse dm []
      P.reverse X Y U [] Bs) rfl
  simp only [dmv_u7, dmv_u3, dmv_st_3, dmv_st_7, List.reverse_reverse, List.append_nil] at h4
  have h5 := exec_move (a := 5) (b := 4) (by decide) _
    (dmv_st (R.drop n) Y [] P.reverse (List.replicate (L - P.count true) true) [] dm []
      P.reverse X Y U [] Bs) rfl
  simp only [dmv_u5, dmv_u4, dmv_st_4, dmv_st_5, List.reverse_reverse, List.append_nil] at h5
  have h6 := exec_move (a := 10) (b := 9) (by decide) _
    (dmv_st (R.drop n) Y P [] (List.replicate (L - P.count true) true) [] dm []
      P.reverse X Y U [] Bs) rfl
  simp only [dmv_u10, dmv_u9, dmv_st_9, dmv_st_10, List.reverse_reverse, List.append_nil] at h6
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (dmv_st (R.drop n) Y P [] (List.replicate (L - P.count true) true) [] dm P []
        X Y U [] Bs) r T →
      ExecLe (.seq (copyVia 12 3 14) (.seq (copyVia 16 6 14) (.seq dsv_aL (.seq (move 7 3)
        (.seq (move 5 4) (.seq (move 10 9) c))))))
        (dmv_st R [] [] [] [] [] [] [] [] X Y U [] Bs) r
        (5 * Y.length + 4 + (5 * Bs.length + 4 + (8 * S + 16 * n + 2 +
          (2 * Y.reverse.length + 2 + (2 * P.reverse.length + 2 +
            (2 * P.reverse.length + 2 + T)))))) :=
    fun c r T h => (ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm (h3.seq_norm
      ((ExecLe.of h4).seq_norm ((ExecLe.of h5).seq_norm ((ExecLe.of h6).seq_norm h)))))
  -- pass 2
  have h7 := dmv_lift (X := X) (Y := Y) (U := U) (T := []) (B := Bs) (by rfl)
    (dmv_ex_main (R.drop n) P (List.replicate (L - P.count true) true) rows dm P hrows)
  rw [dmv_glR_ite] at h7
  have hP0 : P.drop n = [] := List.drop_eq_nil_iff.2 (by omega)
  unfold dmv_body
  by_cases hg : dsv_go P rows dm P = true
  · rw [if_pos hg, dmv_glR_norm, hP0] at h7
    have h8 := dmv_ex_uL (R := R.drop n) (Q := []) (W := [])
      (K := List.replicate (L - P.count true) true)
      (C := []) (D := dm.drop n) (E := []) (F := []) (X := X) (Y := Y) (B := Bs) P U []
    by_cases hm : dmv_meet P U = true
    · rw [if_pos hm] at h8
      have := hpre _ _ _ (h7.seq_norm (ExecLe.seq_halt (d := (move 14 13).seq ((drain 6).seq
        ((drain 8).seq (drain 9)))) h8))
      refine this.cast (by simp [hm]) ?_
      unfold dmv_Tb; simp only [List.length_reverse, hPl, hBs]; omega
    · rw [if_neg hm, List.append_nil] at h8
      have h9 := exec_move (a := 14) (b := 13) (by decide) _
        (dmv_st (R.drop n) [] [] [] (List.replicate (L - P.count true) true) [] (dm.drop n) []
          [] X Y (U.drop P.length) (dmv_unP P U).reverse Bs) rfl
      simp only [dmv_u14, dmv_u13, dmv_st_13, dmv_st_14, List.reverse_reverse] at h9
      have h10 := exec_drain 6 _ (dmv_st (R.drop n) [] [] [] (List.replicate (L - P.count true)
        true) [] (dm.drop n) [] [] X Y (dmv_un P U) [] Bs) rfl
      simp only [dmv_u6] at h10
      have h11 := exec_drain 8 _ (dmv_st (R.drop n) [] [] [] [] [] (dm.drop n) [] [] X Y
        (dmv_un P U) [] Bs) rfl
      simp only [dmv_u8] at h11
      have h12 := exec_drain 9 _ (dmv_st (R.drop n) [] [] [] [] [] [] [] [] X Y
        (dmv_un P U) [] Bs) rfl
      simp only [dmv_u9] at h12
      have := hpre _ _ _ (h7.seq_norm (h8.seq_norm ((ExecLe.of h9).seq_norm
        ((ExecLe.of h10).seq_norm ((ExecLe.of h11).seq_norm (ExecLe.of h12))))))
      refine this.cast ?_ ?_
      · rw [if_pos (by simp [hg, hm])]
      · have : (dm.drop n).length ≤ S := by rw [List.length_drop]; omega
        unfold dmv_Tb
        simp only [List.length_reverse, hPl, hBs, dmv_unP_length, dmv_st_6, dmv_st_8, dmv_st_9,
          List.length_replicate, List.length_nil]
        omega
  · rw [if_neg hg] at h7
    have := hpre _ _ _ (ExecLe.seq_halt (d := dmv_uL.seq ((move 14 13).seq ((drain 6).seq
        ((drain 8).seq (drain 9))))) h7)
    refine this.cast (by simp [hg]) ?_
    unfold dmv_Tb; simp only [List.length_reverse, hPl, hBs]; omega

/-! ## The class loop -/

def dmv_cB : Cmd := .pop 11 (.halt true) dmv_body dmv_body

def dmv_cL : Cmd := .loop dmv_cB

theorem dmv_ex_cL (rows : List (List SatSym)) (hrows : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (R U : Str),
    ExecLe dmv_cL
      (dmv_st R [] [] [] [] [] [] [] [] (List.replicate k true) (enc rows) U []
        (List.replicate (enc rows).length true))
      (.halt (dmv_go rows k R U))
      (k * (dmv_Tb (enc rows).length (rows.map List.length).sum rows.length + 1) + 2)
  | 0, R, U => (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.halt true _))).cast
      (by simp [dmv_go]) (by simp)
  | k + 1, R, U => by
    have hb : ExecLe dmv_cB
        (dmv_st R [] [] [] [] [] [] [] [] (List.replicate (k + 1) true) (enc rows) U []
          (List.replicate (enc rows).length true))
        (if (dsv_go (hsv_pad R rows.length) rows (dsv_dm rows R []) (hsv_pad R rows.length) &&
            !dmv_meet (hsv_pad R rows.length) U) = true then
          .norm (dmv_st (R.drop rows.length) [] [] [] [] [] [] [] [] (List.replicate k true)
            (enc rows) (dmv_un (hsv_pad R rows.length) U) []
            (List.replicate (enc rows).length true))
        else .halt false)
        (dmv_Tb (enc rows).length (rows.map List.length).sum rows.length + 1) :=
      ExecLe.pop_cons (b := true) (s := List.replicate k true) rfl
        (by rw [dmv_u11]; exact dmv_ex_body rows hrows R U (List.replicate k true))
    by_cases hc : (dsv_go (hsv_pad R rows.length) rows (dsv_dm rows R []) (hsv_pad R rows.length)
        && !dmv_meet (hsv_pad R rows.length) U) = true
    · rw [if_pos hc] at hb
      have ih := dmv_ex_cL rows hrows k (R.drop rows.length) (dmv_un (hsv_pad R rows.length) U)
      refine (ExecLe.loop_norm hb ih).cast (by simp only [dmv_go, hc, Bool.true_and]) ?_
      rw [Nat.add_mul]; omega
    · rw [if_neg hc] at hb
      refine (ExecLe.loop_halt hb).cast
        (by simp only [dmv_go, Bool.eq_false_iff.mpr hc, Bool.false_and])
        ?_
      rw [Nat.add_mul]; omega

/-! ## No classes -/

def dmv_k0 : Cmd :=
  .pop 11 (.pop 3 (.halt true) (.halt false) (.halt false)) (.push 11 false) (.push 11 true)

theorem dmv_ex_k0_zero (y : Str) (rows : List (List SatSym)) :
    ExecLe dmv_k0 (dmv_st y (enc rows) [] [] [] [] [] [] [] [] [] [] [] [])
      (.halt (decide (rows = []))) 3 := by
  rcases rows with _ | ⟨r, rows⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.pop_nil rfl (ExecLe.halt true _))).cast (by simp)
      (by omega)
  · obtain ⟨b0, s0, hbs⟩ : ∃ b s, r.flatMap ic ++ false :: false :: enc rows = b :: s :=
      List.exists_cons_of_ne_nil (by simp)
    have hk : dmv_st y (enc (r :: rows)) [] [] [] [] [] [] [] [] [] [] [] [] 3 = b0 :: s0 := by
      rw [dmv_st_3, enc_cons]; exact hbs
    cases b0
    · exact (ExecLe.pop_nil rfl (ExecLe.pop_cons hk (ExecLe.halt false _))).cast (by simp)
        (by omega)
    · exact (ExecLe.pop_nil rfl (ExecLe.pop_cons hk (ExecLe.halt false _))).cast (by simp)
        (by omega)

theorem dmv_ex_k0_succ (y Q : Str) (k : ℕ) :
    ExecLe dmv_k0 (dmv_st y Q [] [] [] [] [] [] [] (List.replicate (k + 1) true) [] [] [] [])
      (.norm (dmv_st y Q [] [] [] [] [] [] [] (List.replicate (k + 1) true) [] [] [] [])) 2 :=
  (ExecLe.pop_cons (b := true) (s := List.replicate k true) rfl
    (by rw [dmv_u11]; exact ExecLe.push 11 true _)).cast
    (by rw [dmv_st_11, dmv_u11, List.replicate_succ]) le_rfl

/-! ## The whole verifier -/

def dmv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq dsv_bL (.seq (move 6 11)
    (.seq dmv_k0 (.seq (copyVia 3 12 14) (.seq dmv_tL dmv_cL)))))))

/-- Time bound of the verifier. -/
def dmv_Tver (n : ℕ) : ℕ := 70 * n * n + 70 * n + 40

theorem dmv_exec_ver (z : Str) :
    ExecLe dmv_ver (init [z]).stk (.halt (dmv_vres (dec z).1 (dec z).2))
      (dmv_Tver z.length) := by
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
      dmv_st y (enc (clauses w)) [] [] [] [] [] [] [] [] [] [] [] [] := by
    funext j
    simp only [dmv_st, SubIso.siv_gl]
    split_ifs with hj
    · simp only [σ₂, σ₁, dsv_st, update_apply, enc, trunc]
      split_ifs <;> simp_all
    · have h1 : j ≠ 0 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 3 := by omega
      simp only [σ₂, σ₁, update_apply, h1, h2, h3, if_false, he j h1, dmv_e]
      split_ifs <;> rfl
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (dmv_st y (enc (clauses w)) [] [] [] [] [] [] [] [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  unfold dmv_vres dmv_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    have hB := dmv_lift (X := []) (Y := []) (U := []) (T := []) (B := []) (by rfl)
      (dsv_ex_bdEnd y [] [] [] [] [] [] [])
    refine (hpre _ _ _ (ExecLe.seq_halt hB)).cast rfl ?_
    simp only [htl, dmv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hb0 := dsv_ex_bd y (enc rows) [] [] [] [] [] [] kr 0 (hsep kr (by simp))
    simp only [List.replicate_zero, Nat.add_zero] at hb0
    have hB := dmv_lift (X := []) (Y := []) (U := []) (T := []) (B := []) (by rfl) hb0
    rw [dmv_glR_norm] at hB
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have hM6 := exec_move (a := 6) (b := 11) (by decide) _
      (dmv_st y (enc rows) [] [] (List.replicate kr.length true) [] [] [] [] [] [] [] [] []) rfl
    simp only [dmv_u6, dmv_u11, dmv_st_6, dmv_st_11, List.reverse_replicate,
      List.append_nil] at hM6
    have hEl := dsv_enc_length rows
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    by_cases hK : kr.length = 0
    · rw [hK, List.replicate_zero] at hM6 hB
      have := hB.seq_norm ((ExecLe.of hM6).seq_norm (ExecLe.seq_halt
        (d := (copyVia 3 12 14).seq (dmv_tL.seq dmv_cL)) (dmv_ex_k0_zero y rows)))
      refine (hpre _ _ _ this).cast (by simp [hK]) ?_
      simp only [htl, dmv_Tver, List.length_nil]; nlinarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK
      rw [hk] at hM6 hB
      have hC := exec_copyVia (a := 3) (b := 12) (t := 14) (by decide) (by decide) (by decide)
        (dmv_st y (enc rows) [] [] [] [] [] [] [] (List.replicate (k + 1) true) [] [] [] []) rfl
      simp only [dmv_st_3, dmv_st_12, List.append_nil, dmv_u12] at hC
      have hTL := dmv_ex_tL (R := y) (V := []) (W := []) (K := []) (C := []) (D := [])
        (E := []) (F := []) (X := List.replicate (k + 1) true) (Y := enc rows) (U := []) (T := [])
        (enc rows) []
      rw [List.append_nil] at hTL
      have hCL := dmv_ex_cL rows hrs (k + 1) y []
      have := hB.seq_norm ((ExecLe.of hM6).seq_norm ((dmv_ex_k0_succ y (enc rows) k).seq_norm
        ((ExecLe.of hC).seq_norm (hTL.seq_norm hCL))))
      refine (hpre _ _ _ this).cast (by simp [hk]) ?_
      have hTb : dmv_Tb (enc rows).length (rows.map List.length).sum rows.length + 1 ≤
          67 * z.length + 29 := by
        unfold dmv_Tb; omega
      have hKz : k + 1 ≤ z.length := by omega
      have hKT := Nat.mul_le_mul hKz hTb
      simp only [htl, dmv_Tver, List.length_replicate]
      nlinarith

theorem dmv_Tver_le (n : ℕ) : dmv_Tver n ≤ tb 9 n := by
  unfold dmv_Tver tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  norm_num at hm
  have e : (n + 2) ^ 9 = (n + 2) ^ 7 * (n + 2) ^ 2 := by ring
  have : 128 * (n + 2) ^ 2 ≤ (n + 2) ^ 7 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hm
  nlinarith

end Pnp.Karp.Domatic
