import Pnp.Karp.BipDSVerA
import Pnp.Karp.SubIsoVer

/-!
# Bipartite DOMINATING SET ∈ NP: the whole verifier

`bdv_ver` parses its input as `dsv_ver` does (`Pnp/Karp/DomSetVer.lean`), runs the colouring
check `bdv_chk` (`Pnp/Karp/BipDSVerA.lean`), then the rest of the DOMINATING SET verifier
(`bdv_dsTail`) on the remaining certificate bits.  The colour vector left on stack `11` is
harmless: the DOMINATING SET verifier only uses stacks `< 11` (frame lemma `siv_frameLe`).

`bdv_exec_ver`: it halts with `bdv_vres (dec z).1 (dec z).2` within `bdv_Tver |z|` steps.
-/

namespace Pnp.Karp.BipDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## The colouring check -/

def bdv_chk : Cmd :=
  .seq (bdv_sL false) (.seq bdv_aL (.seq (move 7 3) (.seq (bdv_sL false) (.seq (move 12 11)
    (.seq (move 13 14) (.seq bdv_bL (move 7 3)))))))

theorem bdv_ex_chkNil (y : Str) :
    ExecLe bdv_chk (bdv_st y [] [] [] [] [] []) (.halt false) 2 :=
  ExecLe.seq_halt (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.halt false _)))

theorem bdv_ex_chk (y : Str) (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ExecLe bdv_chk (bdv_st y (enc (kr :: rows)) [] [] [] [] [])
      (if bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = true then
        .norm (bdv_st (y.drop rows.length) (enc (kr :: rows)) [] (hsv_pad y rows.length) [] [] [])
      else .halt false)
      (40 * (kr.length + (rows.map List.length).sum + rows.length) + 40) := by
  set n := rows.length
  set C := hsv_pad y n
  have hCl : C.length = n := hsv_pad_length _ _
  have hkr : sep ∉ kr := hsep kr (by simp)
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
  have hEl := dsv_enc_length rows
  set K1 := (kr.flatMap ic ++ [false, false]).reverse
  have hK1 : K1.length = 2 * kr.length + 2 := by
    rw [List.length_reverse, List.length_append, length_flatMap_ic]; rfl
  have hQ : ((enc rows).reverse ++ K1).reverse = kr.flatMap ic ++ false :: false :: enc rows := by
    simp [K1]
  have s1 := bdv_ex_scan (R := y) (U := []) (S := []) false (enc rows) kr [] [] [] hkr
  simp only [List.map_nil, hsv_hit_nil, Bool.false_eq_true, if_false, List.drop_nil,
    List.take_nil, List.reverse_nil, List.append_nil, ← enc_cons] at s1
  have s2 := bdv_ex_passA rows y K1 [] [] hrs
  simp only [List.append_nil] at s2
  have s3 := exec_move (a := 7) (b := 3) (by decide) _ _ (bdv_st_7 (R := y.drop n) (Q := [])
    (P := (enc rows).reverse ++ K1) (V := []) (W := C.reverse) (U := C.reverse) (S := []))
  simp only [bdv_u7, bdv_u3, bdv_st_3, List.append_nil] at s3
  rw [hQ] at s3
  have s4 := bdv_ex_scan (R := y.drop n) (U := C.reverse) (S := []) false (enc rows) kr [] []
    C.reverse hkr
  simp only [List.map_nil, hsv_hit_nil, Bool.false_eq_true, if_false, List.drop_nil,
    List.take_nil, List.reverse_nil, List.append_nil, List.nil_append] at s4
  have s5 := exec_move (a := 12) (b := 11) (by decide) _ _ (bdv_st_12 (R := y.drop n)
    (Q := enc rows) (P := K1) (V := []) (W := C.reverse) (U := C.reverse) (S := []))
  simp only [bdv_u12, bdv_u11, bdv_st_11, List.reverse_reverse, List.append_nil] at s5
  have s6 := exec_move (a := 13) (b := 14) (by decide) _ _ (bdv_st_13 (R := y.drop n)
    (Q := enc rows) (P := K1) (V := C) (W := []) (U := C.reverse) (S := []))
  simp only [bdv_u13, bdv_u14, bdv_st_14, List.reverse_reverse, List.append_nil] at s6
  have s7 := bdv_ex_passB (y.drop n) C rows K1 C hrs hCl
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (bdv_st (y.drop n) (enc rows) K1 C [] [] C) r T →
      ExecLe (.seq (bdv_sL false) (.seq bdv_aL (.seq (move 7 3) (.seq (bdv_sL false)
        (.seq (move 12 11) (.seq (move 13 14) c))))))
        (bdv_st y (enc (kr :: rows)) [] [] [] [] []) r
        (6 * kr.length + 5 + (6 * (rows.map List.length).sum + 12 * n + 2 +
          (2 * ((enc rows).reverse ++ K1).length + 2 + (6 * kr.length + 5 +
          (2 * C.reverse.length + 2 + (2 * C.reverse.length + 2 + T)))))) := by
    intro c r T h
    exact s1.seq_norm (s2.seq_norm ((ExecLe.of s3).seq_norm (s4.seq_norm
      ((ExecLe.of s5).seq_norm ((ExecLe.of s6).seq_norm h)))))
  unfold bdv_chk
  by_cases hok : bdv_ok C rows C = true
  · rw [if_pos hok] at s7
    have s8 := exec_move (a := 7) (b := 3) (by decide) _ _ (bdv_st_7 (R := y.drop n) (Q := [])
      (P := (enc rows).reverse ++ K1) (V := C) (W := []) (U := []) (S := []))
    simp only [bdv_u7, bdv_u3, bdv_st_3, List.append_nil] at s8
    have := hpre _ _ _ (s7.seq_norm (ExecLe.of s8))
    rw [if_pos hok]
    refine this.cast ?_ ?_
    · simp [K1, enc_cons]
    · simp only [List.length_append, List.length_reverse, hK1, hEl, hCl]; omega
  · rw [if_neg hok] at s7 ⊢
    refine (hpre _ _ _ (ExecLe.seq_halt s7)).cast rfl ?_
    simp only [List.length_append, List.length_reverse, hK1, hEl, hCl]; omega

/-! ## The rest of the DOMINATING SET verifier -/

def bdv_dsTail : Cmd :=
  .seq dsv_bL (.seq dsv_aL (.seq (move 7 3) (.seq (move 5 4) (.seq (move 10 9) dsv_mL))))

theorem bdv_ex_dsTail (w : List SatSym) (y : Str) :
    ExecLe bdv_dsTail (dsv_st y (enc (clauses w)) [] [] [] [] [] [] [])
      (.halt (dsv_vres w y)) (50 * (trunc w).length + 40) := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  unfold dsv_vres bdv_dsTail
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · exact (ExecLe.seq_halt (dsv_ex_bdEnd y [] [] [] [] [] [] [])).cast rfl (by omega)
  · rw [hcw] at hsum hsep
    rw [enc_cons]
    have hB := dsv_ex_bd y (enc rows) [] [] [] [] [] [] kr 0 (hsep kr (by simp))
    simp only [List.replicate_zero, Nat.add_zero] at hB
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have h1 := dsv_ex_pass1 rows y [] [] [] [] kr.length hrs
    simp only [List.append_nil] at h1
    set P := hsv_pad y rows.length
    have hPl : P.length = rows.length := hsv_pad_length _ _
    have hEl := dsv_enc_length rows
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    by_cases hc : P.count true ≤ kr.length
    · rw [if_pos hc] at h1
      set σ₃ := dsv_st (y.drop rows.length) [] [] P.reverse
        (List.replicate (kr.length - P.count true) true) (enc rows).reverse
        (dsv_dm rows y []) [] P.reverse
      have hM1 := exec_move (a := 7) (b := 3) (by decide) _ σ₃ rfl
      simp only [σ₃, dsv_u7, dsv_u3, dsv_st_3, dsv_st_7, List.reverse_reverse,
        List.append_nil] at hM1
      have hM2 := exec_move (a := 5) (b := 4) (by decide) _ _ (dsv_st_5 (R := y.drop rows.length)
        (Q := enc rows) (V := []) (W := P.reverse)
        (K := List.replicate (kr.length - P.count true) true) (C := []) (D := dsv_dm rows y [])
        (E := []) (F := P.reverse))
      simp only [dsv_u5, dsv_u4, dsv_st_4, List.reverse_reverse, List.append_nil] at hM2
      have hM3 := exec_move (a := 10) (b := 9) (by decide) _ _ (dsv_st_10
        (R := y.drop rows.length) (Q := enc rows) (V := P) (W := [])
        (K := List.replicate (kr.length - P.count true) true) (C := []) (D := dsv_dm rows y [])
        (E := []) (F := P.reverse))
      simp only [dsv_u10, dsv_u9, dsv_st_9, List.reverse_reverse, List.append_nil] at hM3
      have hR := dsv_ex_main (y.drop rows.length) P
        (List.replicate (kr.length - P.count true) true) rows (dsv_dm rows y []) P hrs
      have := hB.seq_norm (h1.seq_norm ((ExecLe.of hM1).seq_norm ((ExecLe.of hM2).seq_norm
        ((ExecLe.of hM3).seq_norm hR))))
      refine this.cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      simp only [List.length_reverse, hPl, hEl]
      omega
    · rw [if_neg hc] at h1
      have := hB.seq_norm (ExecLe.seq_halt
        (d := (move 7 3).seq ((move 5 4).seq ((move 10 9).seq dsv_mL))) h1)
      refine this.cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      omega

theorem bdv_ok_dsTail : SubIso.siv_ok 11 bdv_dsTail = true := by decide

theorem bdv_st_gl (R Q C : Str) :
    bdv_st R Q [] C [] [] [] =
      SubIso.siv_gl 11 (dsv_st R Q [] [] [] [] [] [] []) (fun j => if j = 11 then C else []) := by
  funext j
  simp only [bdv_st, SubIso.siv_gl, dsv_st]
  split_ifs <;> simp_all

/-! ## The whole verifier -/

def bdv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq bdv_chk bdv_dsTail)))

/-- The answer of the verifier on `(w, y)`. -/
def bdv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | _ :: rows => bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) &&
      dsv_vres w (y.drop rows.length)

/-- Time bound of the verifier. -/
def bdv_Tver (n : ℕ) : ℕ := 100 * n + 100

theorem bdv_exec_ver (z : Str) :
    ExecLe bdv_ver (init [z]).stk (.halt (bdv_vres (dec z).1 (dec z).2)) (bdv_Tver z.length) := by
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
      bdv_st y (enc (clauses w)) [] [] [] [] [] := by
    funext j
    simp only [σ₂, σ₁, bdv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (bdv_st y (enc (clauses w)) [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  unfold bdv_ver
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (bdv_ex_chkNil y))).cast
      (by simp [bdv_vres, hcw]) ?_
    simp only [htl, bdv_Tver]; omega
  · rw [hcw] at hsum hsep hpre
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hC := bdv_ex_chk y kr rows hsep
    set C := hsv_pad y rows.length
    by_cases hok : bdv_ok C rows C = true
    · have hok' : bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = true := hok
      rw [if_pos hok] at hC
      have hD := bdv_ex_dsTail w (y.drop rows.length)
      rw [hcw] at hD
      have hD' := SubIso.siv_frameLe (fun j => if j = 11 then C else []) bdv_ok_dsTail hD
      rw [← bdv_st_gl] at hD'
      refine (hpre _ _ _ (hC.seq_norm hD')).cast (by simp [bdv_vres, hcw, hok', SubIso.siv_glR])
        ?_
      simp only [htl, bdv_Tver]; omega
    · have hok' : bdv_ok (hsv_pad y rows.length) rows (hsv_pad y rows.length) = false := by
        simpa using hok
      rw [if_neg hok] at hC
      refine (hpre _ _ _ (ExecLe.seq_halt hC)).cast (by simp [bdv_vres, hcw, hok']) ?_
      simp only [htl, bdv_Tver]; omega

theorem bdv_Tver_le (n : ℕ) : bdv_Tver n ≤ tb 7 n := by
  unfold bdv_Tver tb
  have hm : 2 ^ 5 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  norm_num at hm
  have e : (n + 2) ^ 7 = (n + 2) ^ 5 * (n + 2) ^ 2 := by ring
  have : 32 * (n + 2) ^ 2 ≤ (n + 2) ^ 5 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hm
  nlinarith

end Pnp.Karp.BipDS
