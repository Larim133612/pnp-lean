import Pnp.Karp.OCTVerA

/-!
# ODD CYCLE TRANSVERSAL ∈ NP: the verifier, part B (rows, outer loop, whole program)

As for the FEEDBACK VERTEX SET verifier (`Pnp/Karp/FeedbackVSVer.lean`), with the row check
`ocv_kL` of `Pnp/Karp/OCTVerA.lean`.  `ocv_exec_ver`: the program halts with
`ocv_vres (dec z).1 (dec z).2` on every input `z`, within `fvv_Tver |z|` steps.
-/

namespace Pnp.Karp.OCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS

/-! ## One row -/

def ocv_mode : Cmd := .pop 0 fvv_skR (.seq fvv_rdK ocv_kL) fvv_skR

def ocv_row : Cmd :=
  .seq (copyVia 1 7 8) (.seq (.push 10 false) (.seq (copyVia 9 10 8) (.seq ocv_mode fvv_end)))

/-- Result of a row. -/
def ocv_rres (y R : Str) (r : List SatSym) (c i : ℕ) : Res :=
  if R.head? = some false then
    (if ocv_rowOk (fvv_rk R) r y (List.replicate i true ++ [false]) then
      .norm (fvv_st (fvv_nx R) y [] [] [] [] [] [] []) else .halt false)
  else (if 0 < c then .norm (fvv_st (fvv_nx R) y [] [] [] [] [] [] []) else .halt false)

theorem ocv_ex_row (y Q' R : Str) (r : List SatSym) (c i N : ℕ) (hr : sep ∉ r)
    (hy : y.length ≤ N) (hR : R.length ≤ N) (hi : i + 1 ≤ N) :
    ExecLe ocv_row
      (fvv_st R y (r.flatMap ic ++ false :: false :: Q') [] [] [] (List.replicate i true) []
        (List.replicate c true))
      (if R.head? = some false then
        (if ocv_rowOk (fvv_rk R) r y (List.replicate i true ++ [false]) then
          .norm (fvv_st (fvv_nx R) y Q' [] [] [] (List.replicate (i + 1) true) []
            (List.replicate c true)) else .halt false)
      else (if 0 < c then
          .norm (fvv_st (fvv_nx R) y Q' [] [] [] (List.replicate (i + 1) true) []
            (List.replicate (c - 1) true)) else .halt false))
      (r.length * (5 * N + 16) + 20 * N + 30) := by
  set Q := r.flatMap ic ++ false :: false :: Q'
  set dg := List.replicate i true ++ [false]
  have hC1 := exec_copyVia (a := 1) (b := 7) (t := 8) (by decide) (by decide) (by decide)
    (fvv_st R y Q [] [] [] (List.replicate i true) [] (List.replicate c true)) rfl
  rw [fvv_st_1, fvv_st_7, List.append_nil, fvv_u7] at hC1
  have hP := ExecLe.push 10 false (fvv_st R y Q [] [] y (List.replicate i true) []
    (List.replicate c true))
  rw [fvv_st_10, fvv_u10] at hP
  have hC2 := exec_copyVia (a := 9) (b := 10) (t := 8) (by decide) (by decide) (by decide)
    (fvv_st R y Q [] [] y (List.replicate i true) [false] (List.replicate c true)) rfl
  rw [fvv_st_9, fvv_st_10, fvv_u10] at hC2
  have hpre : ∀ (res : Res) (T : ℕ),
      ExecLe (.seq ocv_mode fvv_end)
        (fvv_st R y Q [] [] y (List.replicate i true) dg (List.replicate c true)) res T →
      ExecLe ocv_row
        (fvv_st R y Q [] [] [] (List.replicate i true) [] (List.replicate c true)) res
        (5 * y.length + 4 + (1 + (5 * i + 4 + T))) := by
    intro res T h
    have hl : (List.replicate i true).length = i := List.length_replicate
    have := (ExecLe.of hC1).seq_norm (hP.seq_norm ((ExecLe.of hC2).seq_norm h))
    rw [hl] at this
    exact this
  have hrep : ∀ k, (List.replicate k true).length = k := fun k => List.length_replicate
  have hdg : dg.length = i + 1 := by simp [dg]
  have hrk := fvv_rk_le R
  -- the skip branch
  have hskip : ∀ R₀ : Str, R₀.length ≤ N → (fvv_units R₀).2 = fvv_nx R →
      (fvv_units R₀).1 = fvv_rk R →
      ExecLe fvv_skR (fvv_st R₀ y Q [] [] y (List.replicate i true) dg (List.replicate c true))
        (if 0 < c then .norm (fvv_st (fvv_nx R) y Q' (List.replicate (fvv_rk R) true) [] y
          (List.replicate i true) dg (List.replicate (c - 1) true)) else .halt false)
        (3 * r.length + 2 * N + 8) := by
    intro R₀ hR₀ e2 e1
    rcases c with _ | c
    · exact (ExecLe.seq_halt (ExecLe.pop_nil rfl (ExecLe.halt false _))).cast (by simp)
        (by omega)
    · have hb : ExecLe fvv_bud
          (fvv_st R₀ y Q [] [] y (List.replicate i true) dg (List.replicate (c + 1) true))
          (.norm (fvv_st R₀ y Q [] [] y (List.replicate i true) dg (List.replicate c true))) 2 :=
        ExecLe.pop_cons (b := true) (s := List.replicate c true) (by simp [List.replicate_succ])
          (by rw [fvv_u6]; exact ExecLe.skip _)
      have hk := fvv_ex_rdK y Q [] y (List.replicate i true) dg (List.replicate c true) R₀ 0
      rw [List.replicate_zero, Nat.add_zero, e1, e2] at hk
      have hs := fvv_ex_sL (fvv_nx R) y Q' (List.replicate (fvv_rk R) true) [] y
        (List.replicate i true) dg (List.replicate c true) r hr
      exact (hb.seq_norm (hk.seq_norm hs)).cast (by simp) (by omega)
  have hpost : ∀ (K Y' D' : Str) (C' : Str), K.length ≤ N → Y'.length ≤ N → D'.length ≤ N →
      ExecLe fvv_end (fvv_st (fvv_nx R) y Q' K [] Y' (List.replicate i true) D' C')
        (.norm (fvv_st (fvv_nx R) y Q' [] [] [] (List.replicate (i + 1) true) [] C'))
        (6 * N + 7) := by
    intro K Y' D' C' hK hY hD
    exact (fvv_ex_end _ _ _ _ _ _ _ _).cast (by simp [List.replicate_succ]) (by omega)
  have h3r : 3 * r.length ≤ r.length * (5 * N + 16) := by nlinarith
  refine (hpre _ (r.length * (5 * N + 16) + 10 * N + 21) ?_).mono (by omega)
  rcases R with _ | ⟨_ | _, s⟩
  · -- missing block
    have hm := hskip [] (by simp) (by simp [fvv_nx, fvv_units]) (by simp [fvv_rk, fvv_units])
    have hmode : ExecLe ocv_mode
        (fvv_st [] y Q [] [] y (List.replicate i true) dg (List.replicate c true)) _ _ :=
      ExecLe.pop_nil rfl hm
    rcases c with _ | c
    · exact (ExecLe.seq_halt hmode).cast (by simp) (by omega)
    · simp only [Nat.lt_add_one_iff, zero_le, if_true] at hmode
      refine (hmode.seq_norm (hpost _ _ _ _ ?_ ?_ ?_)).cast (by simp) ?_
      · simp only [List.length_replicate]; exact hrk.trans hR
      · omega
      · omega
      · omega
  · -- a checked vertex
    have hk := fvv_ex_rdK y Q [] y (List.replicate i true) dg (List.replicate c true) s 0
    rw [List.replicate_zero, Nat.add_zero] at hk
    have hrs : (fvv_units s).1 ≤ N := by
      have := fvv_units_length s; simp at hR; omega
    have hkl := ocv_ex_kL (fvv_units s).2 y Q' (List.replicate i true) (List.replicate c true)
      (fvv_units s).1 N hrs r y dg hr hy
    have hmode := ExecLe.pop_cons (cn := fvv_skR) (ct := fvv_skR) (b := false) (s := s)
      (show fvv_st (false :: s) y Q [] [] y (List.replicate i true) dg (List.replicate c true) 0
        = false :: s from rfl) (by rw [fvv_u0]; exact hk.seq_norm hkl)
    by_cases hok : ocv_rowOk (fvv_units s).1 r y dg = true
    · rw [if_pos hok] at hmode
      refine (hmode.seq_norm (hpost _ _ _ _ ?_ ?_ ?_)).cast ?_ ?_
      · simp only [List.length_replicate]; exact hrs
      · exact (fvv_nx_iter_length _ _).trans hy
      · simp only [List.length_drop, hdg]; omega
      · simp [fvv_rk, fvv_nx, hok, dg]
      · simp only [List.length_cons] at hR; omega
    · rw [if_neg hok] at hmode
      exact (ExecLe.seq_halt hmode).cast (by simp [fvv_rk, hok, dg])
        (by simp only [List.length_cons] at hR; omega)
  · -- a vertex of `F`
    have hm := hskip s (by simp at hR; omega) (by simp [fvv_nx]) (by simp [fvv_rk])
    have hmode := ExecLe.pop_cons (cn := fvv_skR) (cf := .seq fvv_rdK ocv_kL) (b := true)
      (s := s) (show fvv_st (true :: s) y Q [] [] y (List.replicate i true) dg
        (List.replicate c true) 0 = true :: s from rfl) (by rw [fvv_u0]; exact hm)
    rcases c with _ | c
    · exact (ExecLe.seq_halt hmode).cast (by simp) (by omega)
    · simp only [Nat.lt_add_one_iff, zero_le, if_true] at hmode
      refine (hmode.seq_norm (hpost _ _ _ _ ?_ ?_ ?_)).cast (by simp) ?_
      · simp only [List.length_replicate]; exact hrk.trans hR
      · omega
      · omega
      · omega

/-! ## The outer loop -/

def ocv_oB : Cmd := .pop 3 (.halt true) (.seq (.push 3 false) ocv_row) (.seq (.push 3 true) ocv_row)

def ocv_oL : Cmd := .loop ocv_oB
theorem ocv_ex_oL (y : Str) (N : ℕ) (hy : y.length ≤ N) : ∀ (rows : List (List SatSym))
    (R : Str) (c i : ℕ), (∀ r ∈ rows, sep ∉ r) → R.length ≤ N → i + rows.length ≤ N →
    ExecLe ocv_oL (fvv_st R y (enc rows) [] [] [] (List.replicate i true) []
      (List.replicate c true)) (.halt (ocv_go y rows R c i)) (fvv_To N rows)
  | [], R, c, i, _, _, _ => (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.halt true _))).cast
      (by simp [ocv_go]) (by simp [fvv_To])
  | r :: rows, R, c, i, hrows, hR, hi => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [List.length_cons] at hi
    rw [enc_cons]
    obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil
      (show r.flatMap ic ++ false :: false :: enc rows ≠ [] by simp)
    have hrow := ocv_ex_row y (enc rows) R r c i N hr hy hR (by omega)
    have hnx := (fvv_nx_length R).trans hR
    have hpk := fun res T (h : ExecLe ocv_row (fvv_st R y (r.flatMap ic ++ false :: false ::
        enc rows) [] [] [] (List.replicate i true) [] (List.replicate c true)) res T) =>
      fvv_peek (cn := .halt true) (b := b) (s := t) (by rw [fvv_st_3, hbt]) h
    by_cases hF : R.head? = some false
    · rw [if_pos hF] at hrow
      by_cases hok : ocv_rowOk (fvv_rk R) r y (List.replicate i true ++ [false]) = true
      · rw [if_pos hok] at hrow
        have ih := ocv_ex_oL y N hy rows (fvv_nx R) c (i + 1) hrs hnx (by omega)
        exact (ExecLe.loop_norm (hpk _ _ hrow) ih).cast (by simp [ocv_go, hF, hok])
          (by simp [fvv_To])
      · rw [if_neg hok] at hrow
        exact (ExecLe.loop_halt (hpk _ _ hrow)).cast (by simp [ocv_go, hF, hok])
          (by simp [fvv_To])
    · rw [if_neg hF] at hrow
      rcases c with _ | c
      · exact (ExecLe.loop_halt (hpk _ _ hrow)).cast (by simp [ocv_go, hF])
          (by simp [fvv_To])
      · simp only [Nat.lt_add_one_iff, zero_le, if_true, Nat.add_sub_cancel] at hrow
        have ih := ocv_ex_oL y N hy rows (fvv_nx R) c (i + 1) hrs hnx (by omega)
        exact (ExecLe.loop_norm (hpk _ _ hrow) ih).cast (by simp [ocv_go, hF])
          (by simp [fvv_To])

/-! ## The budget row -/

/-! ## The whole verifier -/

def ocv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (copyVia 0 1 8) (.seq dsv_bL ocv_oL))))

theorem ocv_exec_ver (z : Str) :
    ExecLe ocv_ver (init [z]).stk (.halt (ocv_vres (dec z).1 (dec z).2)) (fvv_Tver z.length) := by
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
      fvv_st y [] (enc (clauses w)) [] [] [] [] [] [] := by
    funext j
    simp only [σ₂, σ₁, fvv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hC := exec_copyVia (a := 0) (b := 1) (t := 8) (by decide) (by decide) (by decide)
    (fvv_st y [] (enc (clauses w)) [] [] [] [] [] []) rfl
  rw [fvv_st_0, fvv_st_1, List.append_nil, fvv_u1] at hC
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (fvv_st y y (enc (clauses w)) [] [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (copyVia 0 1 8) c))))
        (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 +
          (5 * y.length + 4 + T)))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm ((ExecLe.of hC).seq_norm h)))
  have hsep := sep_not_mem_clauses w
  have hz2 : z.length * z.length ≤ (z.length + 2) ^ 2 := by nlinarith
  unfold ocv_vres ocv_ver
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.loop_halt
      (ExecLe.pop_nil (σ := fvv_st y y [] [] [] [] [] [] []) rfl (ExecLe.halt false _))))).cast
      rfl ?_
    simp only [htl, fvv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hB := fvv_ex_bd y y (enc rows) kr 0 (hsep kr (by simp))
    rw [List.replicate_zero, Nat.add_zero] at hB
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hO := ocv_ex_oL y z.length (by omega) rows y kr.length 0
      (fun r hr => hsep r (by simp [hr])) (by omega) (by omega)
    refine (hpre _ _ _ (hB.seq_norm hO)).cast rfl ?_
    rw [fvv_To_eq]
    simp only [htl, fvv_Tver]
    have h1 : (rows.map List.length).sum * (5 * z.length + 16) ≤
        z.length * (5 * z.length + 16) := Nat.mul_le_mul_right _ (by omega)
    have h2 : rows.length * (20 * z.length + 32) ≤ z.length * (20 * z.length + 32) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
end Pnp.Karp.OCT
