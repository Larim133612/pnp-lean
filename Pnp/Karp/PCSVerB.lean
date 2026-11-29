import Pnp.Karp.PCSVerA

/-!
# PRECEDENCE CONSTRAINED SCHEDULING ∈ NP: the verifier program, part B

A pass (`pv_passC`), the main loop `pv_mL`, the initialisation of the done vector (`pv_iL`) and
the whole verifier `pv_ver` with its running time (see `Pnp/Karp/PCSVerA.lean`).
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

theorem pv_enc_length (rows : List (List SatSym)) :
    (enc rows).length = 2 * ((rows.map List.length).sum + rows.length) := by
  unfold enc; rw [length_flatMap_ic, sum_length_le]

theorem pv_nb_length (R A : Str) (n : ℕ) : (pv_nb R A n).length = n := by simp [pv_nb]

/-! ## A pass -/

def pv_passC : Cmd :=
  .seq (copyVia 10 3 8) (.seq (copyVia 11 13 8) (.seq pv_rowL (.seq (move 12 11)
    (.seq (drain 13) (.seq (copyVia 15 16 8) (.seq (pkv_dec 14 16 (.halt false)) (drain 16)))))))

/-- The result of a pass. -/
def pv_pres (Qm : Str) (m d : ℕ) : Option (Str × Str × Str × ℕ) → Res
  | some (R', A', B, k) =>
    if k ≤ m then .norm (pv_st R' [] [] Qm (B.reverse ++ A') [] [] 0 m 0 d) else .halt false
  | none => .halt false

/-- Cost of a pass (`L = |A|`). -/
def pv_Tp (rows : List (List SatSym)) (L m : ℕ) : ℕ :=
  5 * (enc rows).length + 7 * L + 4 * (rows.map List.length).sum + rows.length * (7 * L + 20) +
    5 * rows.length + 9 * m + 30

theorem pv_ex_pass (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r) (R A : Str) (m d : ℕ) :
    ExecLe pv_passC (pv_st R [] [] (enc rows) A [] [] 0 m 0 d)
      (pv_pres (enc rows) m d (pv_pass A rows R A [] 0)) (pv_Tp rows A.length m) := by
  have h1 := exec_copyVia (a := 10) (b := 3) (t := 8) (by decide) (by decide) (by decide)
    (pv_st R [] [] (enc rows) A [] [] 0 m 0 d) rfl
  rw [pv_s10, pv_s3, List.append_nil, pv_u3] at h1
  have h2 := exec_copyVia (a := 11) (b := 13) (t := 8) (by decide) (by decide) (by decide)
    (pv_st R (enc rows) [] (enc rows) A [] [] 0 m 0 d) rfl
  rw [pv_s11, pv_s13, List.append_nil, pv_u13] at h2
  have h3 := pv_ex_rowL (Qm := enc rows) (C := A) (m := m) (t := 0) (d := d) rows R A [] 0 hs
  have hpre : ∀ (r : Res) (T : ℕ), ExecLe (.seq pv_rowL (.seq (move 12 11) (.seq (drain 13)
      (.seq (copyVia 15 16 8) (.seq (pkv_dec 14 16 (.halt false)) (drain 16))))))
      (pv_st R (enc rows) [] (enc rows) A [] A 0 m 0 d) r T →
      ExecLe pv_passC (pv_st R [] [] (enc rows) A [] [] 0 m 0 d) r
        (5 * (enc rows).length + 4 + (5 * A.length + 4 + T)) :=
    fun r T h => (ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm h)
  by_cases hok : pv_ok A rows R
  · have e := pv_pass_some A rows R A [] 0 hok
    rw [e] at h3 ⊢
    simp only [pv_rres, List.append_nil] at h3
    set R' := R.drop rows.length
    set A' := A.drop rows.length
    set B := pv_nb R A rows.length
    set k := 0 + pv_cnt R rows.length with hk
    have hkN : k ≤ rows.length := by have := pv_cnt_le R rows.length; omega
    have h4 := exec_move (a := 12) (b := 11) (by decide) B.reverse
      (pv_st R' [] [] (enc rows) A' B.reverse A k m 0 d) rfl
    rw [pv_u12, pv_s11, pv_u11, List.reverse_reverse] at h4
    have hB : B.reverse.length = rows.length := by simp [B, pv_nb_length]
    have h4' : ExecLe (move 12 11) (pv_st R' [] [] (enc rows) A' B.reverse A k m 0 d)
        (.norm (pv_st R' [] [] (enc rows) (B ++ A') [] A k m 0 d)) (2 * rows.length + 2) :=
      (ExecLe.of h4).cast rfl (by rw [hB])
    have h5 := exec_drain 13 A (pv_st R' [] [] (enc rows) (B ++ A') [] A k m 0 d) rfl
    rw [pv_u13] at h5
    have h6 := exec_copyVia (a := 15) (b := 16) (t := 8) (by decide) (by decide) (by decide)
      (pv_st R' [] [] (enc rows) (B ++ A') [] [] k m 0 d) rfl
    rw [pv_s15, pv_s16, List.replicate_zero, List.append_nil, pv_u16] at h6
    have h6' : ExecLe (copyVia 15 16 8) (pv_st R' [] [] (enc rows) (B ++ A') [] [] k m 0 d)
        (.norm (pv_st R' [] [] (enc rows) (B ++ A') [] [] k m m d)) (5 * m + 4) :=
      (ExecLe.of h6).cast rfl (by simp)
    have h7 := pkv_ex_decS (a := 14) (k := 16) (by decide) k m
      (pv_st R' [] [] (enc rows) (B ++ A') [] [] k m m d) rfl rfl
    have hpre2 : ∀ (r : Res) (T : ℕ), ExecLe (.seq (pkv_dec 14 16 (.halt false)) (drain 16))
        (pv_st R' [] [] (enc rows) (B ++ A') [] [] k m m d) r T →
        ExecLe pv_passC (pv_st R [] [] (enc rows) A [] [] 0 m 0 d) r
          (5 * (enc rows).length + 4 + (5 * A.length + 4 + (pv_Tr A rows + (2 * rows.length + 2 +
            (2 * A.length + 2 + (5 * m + 4 + T)))))) := fun r T h =>
      hpre r _ (h3.seq_norm (h4'.seq_norm ((ExecLe.of h5).seq_norm (h6'.seq_norm h))))
    have hT : pv_Tr A rows = 4 * (rows.map List.length).sum + rows.length * (7 * A.length + 20) + 3 :=
      rfl
    by_cases hkm : k ≤ m
    · rw [if_pos hkm, ← List.replicate_zero, pv_u14, pv_u16] at h7
      simp only [List.replicate_zero] at h7
      have h8 := exec_drain 16 (List.replicate (m - k) true)
        (pv_st R' [] [] (enc rows) (B ++ A') [] [] 0 m (m - k) d) rfl
      rw [← List.replicate_zero, pv_u16] at h8
      simp only [List.replicate_zero] at h8
      refine (hpre2 _ _ (h7.seq_norm (ExecLe.of h8))).cast ?_ ?_
      · simp only [pv_pres, ← hk, if_pos hkm, List.reverse_append, List.reverse_nil,
          List.nil_append, List.reverse_reverse]
      · simp only [List.length_replicate, pv_Tp]; rw [hT]; omega
    · rw [if_neg hkm] at h7
      refine (hpre2 _ _ (ExecLe.seq_halt h7)).cast ?_ ?_
      · simp only [pv_pres, ← hk, if_neg hkm]
      · simp only [pv_Tp]; rw [hT]; omega
  · have e := pv_pass_none A rows R A [] 0 hok
    rw [e] at h3 ⊢
    exact (hpre _ _ (ExecLe.seq_halt h3)).cast rfl (by simp only [pv_Tr, pv_Tp]; omega)

/-! ## The main loop -/

def pv_fin : Cmd := .loop (.pop 11 (.halt true) (.halt false) .skip)

theorem pv_ex_fin : ∀ (A : Str) (σ : ℕ → Str), σ 11 = A →
    ExecLe pv_fin σ (.halt (pv_allT A)) (2 * A.length + 2)
  | [], σ, h => (ExecLe.loop_halt (ExecLe.pop_nil h (ExecLe.halt true _))).cast rfl (by simp)
  | false :: A, σ, h => (ExecLe.loop_halt (ExecLe.pop_cons h (ExecLe.halt false _))).cast
      (by simp [pv_allT]) (by simp)
  | true :: A, σ, h => by
    have ih := pv_ex_fin A (update σ 11 A) (by simp)
    exact (ExecLe.loop_norm (ExecLe.pop_cons h (ExecLe.skip _)) ih).cast (by simp [pv_allT])
      (by simp; omega)

def pv_mL : Cmd := .loop (.pop 17 pv_fin pv_passC pv_passC)

theorem pv_ex_mL (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r) (m L : ℕ)
    (hL : rows.length ≤ L) : ∀ (d : ℕ) (R A : Str), A.length = L →
    ExecLe pv_mL (pv_st R [] [] (enc rows) A [] [] 0 m 0 d) (.halt (pv_main m rows d R A))
      (d * (pv_Tp rows L m + 1) + 2 * L + 3)
  | 0, R, A, hA => (ExecLe.loop_halt (ExecLe.pop_nil rfl (pv_ex_fin A _ rfl))).cast
      (by simp [pv_main]) (by omega)
  | d + 1, R, A, hA => by
    have hp := pv_ex_pass rows hs R A m d
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe pv_passC (pv_st R [] [] (enc rows) A [] [] 0 m 0 d) r T →
        ExecLe (.pop 17 pv_fin pv_passC pv_passC) (pv_st R [] [] (enc rows) A [] [] 0 m 0 (d + 1))
          r (T + 1) := fun r T h =>
      ExecLe.pop_same (b := true) (s := List.replicate d true) (by simp [List.replicate_succ])
        (by rw [pv_u17]; exact h)
    rw [hA] at hp
    have hT : (d + 1) * (pv_Tp rows L m + 1) + 2 * L + 3 =
        (pv_Tp rows L m + 1) + (d * (pv_Tp rows L m + 1) + 2 * L + 3) := by ring
    by_cases hok : pv_ok A rows R
    · have e := pv_pass_some A rows R A [] 0 hok
      rw [e] at hp
      simp only [pv_pres] at hp
      by_cases hkm : 0 + pv_cnt R rows.length ≤ m
      · rw [if_pos hkm] at hp
        have hA' : ((pv_nb R A rows.length).reverse ++ []).reverse ++ A.drop rows.length =
            pv_nb R A rows.length ++ A.drop rows.length := by simp
        rw [hA'] at hp
        have ih := pv_ex_mL rows hs m L hL d (R.drop rows.length)
          (pv_nb R A rows.length ++ A.drop rows.length) (by simp [pv_nb_length]; omega)
        refine (ExecLe.loop_norm (hpre _ _ hp) ih).cast ?_ (by rw [hT])
        simp only [pv_main, e, hA', decide_eq_true hkm, Bool.true_and]
      · rw [if_neg hkm] at hp
        refine (ExecLe.loop_halt (hpre _ _ hp)).cast ?_ (by rw [hT]; omega)
        have hkm' : ¬ pv_cnt R rows.length ≤ m := by omega
        simp [pv_main, e, hkm']
    · have e := pv_pass_none A rows R A [] 0 hok
      rw [e] at hp
      refine (ExecLe.loop_halt (hpre _ _ hp)).cast ?_ (by rw [hT]; omega)
      simp [pv_main, e, pv_pres]

/-! ## Initialisation of the done vector -/

def pv_iL : Cmd := .loop (.seq pv_peek (.seq (.push 12 false) (pkv_cnR 13)))

theorem pv_ex_iL {R Qm : Str} {m d : ℕ} : ∀ (rows : List (List SatSym)) (a b : ℕ),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe pv_iL (pv_st R (enc rows) [] Qm [] (List.replicate a false) (List.replicate b true) 0 m 0 d)
      (.norm (pv_st R [] [] Qm [] (List.replicate (a + rows.length) false)
        (List.replicate (b + (rows.map List.length).sum) true) 0 m 0 d))
      (3 * (rows.map List.length).sum + 6 * rows.length + 2)
  | [], a, b, _ => (ExecLe.loop_brk (pv_ex_peekN _ rfl)).cast (by simp [enc]) (by simp)
  | r :: rows, a, b, hs => by
    have hr := hs r (by simp)
    have ih := pv_ex_iL (R := R) (Qm := Qm) (m := m) (d := d) rows (a + 1) (b + r.length) (fun r' h => hs r' (by simp [h]))
    have h1 : ExecLe (.push 12 false)
        (pv_st R (enc (r :: rows)) [] Qm [] (List.replicate a false) (List.replicate b true) 0 m 0 d)
        (.norm (pv_st R (enc (r :: rows)) [] Qm [] (List.replicate (a + 1) false)
          (List.replicate b true) 0 m 0 d)) 1 :=
      (ExecLe.push 12 false _).cast (by rw [pv_s12, ← List.replicate_succ, pv_u12]) le_rfl
    have h2 := pv_cnR (i := 13) (by decide) (L := rows) hr
      (pv_st R (enc (r :: rows)) [] Qm [] (List.replicate (a + 1) false) (List.replicate b true)
        0 m 0 d) rfl
    rw [pv_u3, pv_s13, ← List.replicate_add, pv_u13, Nat.add_comm r.length b] at h2
    refine (ExecLe.loop_norm (pv_peekC.seq_norm (h1.seq_norm h2)) ih).cast ?_ ?_
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [show a + 1 + rows.length = a + (rows.length + 1) by ring,
        show b + r.length + (rows.map List.length).sum =
          b + (r.length + (rows.map List.length).sum) by ring]
    · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

end Pnp.Karp.PCS
