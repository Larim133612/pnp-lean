import Pnp.Karp.POKnapVerA

/-!
# PARTIALLY ORDERED KNAPSACK (unary) ∈ NP: the verifier program, part B

Groups (`pkv_gF`, `pkv_gT`), the main loop `pkv_mL` and the whole verifier `pkv_ver`
(see `Pnp/Karp/POKnapVerA.lean`).
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Groups -/

/-- An unselected group. -/
def pkv_gF : Cmd :=
  .seq (.push 6 false) (.seq pkv_skR (.seq pkv_pk (.seq pkv_skR (.seq pkv_pk pkv_skR))))

/-- A selected group. -/
def pkv_gT : Cmd :=
  .seq (.push 6 true) (.seq (pkv_cnR 10) (.seq pkv_pk (.seq (pkv_cnR 11) (.seq pkv_pk
    (.seq pkv_bY (.seq pkv_clR pkv_cm))))))

section Grp

variable {R Dn : Str} {b k : ℕ} {r0 r1 r2 : List SatSym} {rows : List (List SatSym)}

theorem pkv_gF1 (h0 : sep ∉ r0) : ExecLe pkv_gF (pkv_st R (enc [r0]) Dn [] b k 0 0)
    (.halt (decide (k = 0))) (3 * r0.length + 7) :=
  ((pkv_push6 false).seq_norm ((pkv_sk h0).seq_norm (ExecLe.seq_halt pkv_pkN'))).cast rfl
    (by omega)

theorem pkv_gF2 (h0 : sep ∉ r0) (h1 : sep ∉ r1) :
    ExecLe pkv_gF (pkv_st R (enc [r0, r1]) Dn [] b k 0 0)
    (.halt (decide (k = 0))) (3 * r0.length + 3 * r1.length + 15) :=
  ((pkv_push6 false).seq_norm ((pkv_sk h0).seq_norm (pkv_pkC'.seq_norm ((pkv_sk h1).seq_norm
    (ExecLe.seq_halt pkv_pkN'))))).cast rfl (by omega)

theorem pkv_gF3 (h0 : sep ∉ r0) (h1 : sep ∉ r1) (h2 : sep ∉ r2) :
    ExecLe pkv_gF (pkv_st R (enc (r0 :: r1 :: r2 :: rows)) Dn [] b k 0 0)
    (.norm (pkv_st R (enc rows) (false :: Dn) [] b k 0 0))
    (3 * r0.length + 3 * r1.length + 3 * r2.length + 15) :=
  ((pkv_push6 false).seq_norm ((pkv_sk h0).seq_norm (pkv_pkC'.seq_norm ((pkv_sk h1).seq_norm
    (pkv_pkC'.seq_norm (pkv_sk h2)))))).cast rfl (by omega)

theorem pkv_gT1 (h0 : sep ∉ r0) : ExecLe pkv_gT (pkv_st R (enc [r0]) Dn [] b k 0 0)
    (.halt (decide (k = 0))) (3 * r0.length + 7) :=
  ((pkv_push6 true).seq_norm ((pkv_cn10 h0).seq_norm (ExecLe.seq_halt pkv_pkN'))).cast rfl
    (by omega)

theorem pkv_gT2 (h0 : sep ∉ r0) (h1 : sep ∉ r1) :
    ExecLe pkv_gT (pkv_st R (enc [r0, r1]) Dn [] b k 0 0)
    (.halt (decide (k = 0))) (3 * r0.length + 3 * r1.length + 15) :=
  ((pkv_push6 true).seq_norm ((pkv_cn10 h0).seq_norm (pkv_pkC'.seq_norm ((pkv_cn11 h1).seq_norm
    (ExecLe.seq_halt pkv_pkN'))))).cast rfl (by omega)

theorem pkv_gT3 (h0 : sep ∉ r0) (h1 : sep ∉ r1) (h2 : sep ∉ r2) :
    ExecLe pkv_gT (pkv_st R (enc (r0 :: r1 :: r2 :: rows)) Dn [] b k 0 0)
    (if pkv_cl r2 (Dn.reverse ++ true :: R) && decide (r0.length ≤ b) then
      .norm (pkv_st R (enc rows) (true :: Dn) [] (b - r0.length) (k - r1.length) 0 0)
      else .halt false)
    (6 * r0.length + 6 * r1.length + 4 * r2.length + 7 * R.length + 7 * Dn.length + 60) := by
  have hY : (true :: Dn).reverse ++ R = Dn.reverse ++ true :: R := by simp
  have hb := pkv_ex_bY (R := R) (Q := enc (r2 :: rows)) (Dn := true :: Dn) (b := b) (k := k)
    (s := r0.length) (v := r1.length)
  rw [hY] at hb
  have hpre : ∀ (r : Res) (T : ℕ), ExecLe (.seq pkv_clR pkv_cm)
      (pkv_st R (enc (r2 :: rows)) (true :: Dn) (Dn.reverse ++ true :: R) b k r0.length
        r1.length) r T →
      ExecLe pkv_gT (pkv_st R (enc (r0 :: r1 :: r2 :: rows)) Dn [] b k 0 0) r
        (1 + (3 * r0.length + 3 + (2 + (3 * r1.length + 3 + (2 + (5 * R.length +
          5 * (Dn.length + 1) + 8 + T)))))) := fun r T h =>
    (pkv_push6 true).seq_norm ((pkv_cn10 h0).seq_norm (pkv_pkC'.seq_norm
      ((pkv_cn11 h1).seq_norm (pkv_pkC'.seq_norm (hb.seq_norm h)))))
  have hc := pkv_clS (R := R) (L := rows) (Dn := true :: Dn) (Y := Dn.reverse ++ true :: R)
    (b := b) (k := k) (s := r0.length) (v := r1.length) h2
  have hlen : (Dn.reverse ++ true :: R).length = Dn.length + R.length + 1 := by simp; omega
  cases hcl : pkv_cl r2 (Dn.reverse ++ true :: R)
  · rw [hcl, if_neg (by simp)] at hc
    refine (hpre _ _ (ExecLe.seq_halt hc)).cast (by simp) ?_
    omega
  · rw [hcl, if_pos rfl] at hc
    have hm := pkv_ex_cm (R := R) (Q := enc rows) (Dn := true :: Dn)
      (Y := (Dn.reverse ++ true :: R).drop r2.length) (b := b) (k := k) (s := r0.length)
      (v := r1.length)
    have hd : ((Dn.reverse ++ true :: R).drop r2.length).length ≤ Dn.length + R.length + 1 := by
      rw [List.length_drop]; omega
    refine (hpre _ _ (hc.seq_norm hm)).cast (by simp) ?_
    omega

end Grp

/-! ## The main loop -/

def pkv_mB : Cmd := .seq pkv_pk (.pop 0 pkv_gF pkv_gF pkv_gT)

def pkv_mL : Cmd := .loop pkv_mB

/-- Cost of the main loop. -/
def pkv_Tg (N : ℕ) (rows : List (List SatSym)) : ℕ :=
  10 * (rows.map List.length).sum + rows.length * (20 * N + 60) + 20

theorem pkv_ex_p0 {R Q Dn Y : Str} {b k s v : ℕ} {r : Res} {T : ℕ}
    (hF : ∀ R', ExecLe pkv_gF (pkv_st R' Q Dn Y b k s v) r T)
    (hT : ∀ R', ExecLe pkv_gT (pkv_st R' Q Dn Y b k s v) r T) :
    ExecLe (.pop 0 pkv_gF pkv_gF pkv_gT) (pkv_st R Q Dn Y b k s v) r (T + 1) := by
  rcases R with _ | ⟨_ | _, R'⟩
  · exact ExecLe.pop_nil rfl (hF [])
  · exact ExecLe.pop_cons (b := false) (s := R') rfl (by rw [pkv_u0]; exact hF R')
  · exact ExecLe.pop_cons (b := true) (s := R') rfl (by rw [pkv_u0]; exact hT R')

theorem pkv_ex_mL (N : ℕ) : ∀ (rows : List (List SatSym)) (R Dn : Str) (b k : ℕ),
    (∀ r ∈ rows, sep ∉ r) → R.length + Dn.length + rows.length ≤ N →
    ExecLe pkv_mL (pkv_st R (enc rows) Dn [] b k 0 0) (.halt (pkv_go rows R Dn b k))
      (pkv_Tg N rows)
  | [], R, Dn, b, k, _, _ =>
    (ExecLe.loop_halt (ExecLe.seq_halt pkv_pkN')).cast (by simp [pkv_go]) (by simp [pkv_Tg])
  | [r0], R, Dn, b, k, hs, _ => by
    have h0 := hs r0 (by simp)
    have hp := pkv_ex_p0 (fun _ => pkv_gF1 (Dn := Dn) (b := b) (k := k) h0)
      (fun _ => pkv_gT1 (Dn := Dn) (b := b) (k := k) h0) (R := R)
    exact (ExecLe.loop_halt (pkv_pkC'.seq_norm hp)).cast (by simp [pkv_go])
      (by simp [pkv_Tg]; omega)
  | [r0, r1], R, Dn, b, k, hs, _ => by
    have h0 := hs r0 (by simp)
    have h1 := hs r1 (by simp)
    have hp := pkv_ex_p0 (fun _ => pkv_gF2 (Dn := Dn) (b := b) (k := k) h0 h1)
      (fun _ => pkv_gT2 (Dn := Dn) (b := b) (k := k) h0 h1) (R := R)
    exact (ExecLe.loop_halt (pkv_pkC'.seq_norm hp)).cast (by simp [pkv_go])
      (by simp [pkv_Tg]; omega)
  | r0 :: r1 :: r2 :: rows, R, Dn, b, k, hs, hN => by
    have h0 := hs r0 (by simp)
    have h1 := hs r1 (by simp)
    have h2 := hs r2 (by simp)
    have hs' : ∀ r ∈ rows, sep ∉ r := fun r hr => hs r (by simp [hr])
    have hT : pkv_Tg N (r0 :: r1 :: r2 :: rows) =
        10 * (r0.length + r1.length + r2.length) + 3 * (20 * N + 60) + pkv_Tg N rows := by
      simp only [pkv_Tg, List.map_cons, List.sum_cons, List.length_cons]; ring
    rw [hT]
    simp only [List.length_cons] at hN
    rcases R with _ | ⟨_ | _, R'⟩
    · have ih := pkv_ex_mL N rows [] (false :: Dn) b k hs' (by simp; omega)
      have hb := pkv_pkC'.seq_norm (ExecLe.pop_nil (k := 0) (cf := pkv_gF) (ct := pkv_gT) rfl
        (pkv_gF3 (R := []) (Dn := Dn) (b := b) (k := k) (rows := rows) h0 h1 h2))
      exact (ExecLe.loop_norm hb ih).cast (by simp [pkv_go]) (by omega)
    · have ih := pkv_ex_mL N rows R' (false :: Dn) b k hs' (by simp at hN ⊢; omega)
      have hb := pkv_pkC'.seq_norm (ExecLe.pop_cons (k := 0) (cn := pkv_gF) (cf := pkv_gF) (ct := pkv_gT)
        (b := false) (s := R') rfl (by
          rw [pkv_u0]; exact pkv_gF3 (Dn := Dn) (b := b) (k := k) (rows := rows) h0 h1 h2))
      exact (ExecLe.loop_norm hb ih).cast (by simp [pkv_go]) (by omega)
    · have hg := pkv_gT3 (R := R') (Dn := Dn) (b := b) (k := k) (rows := rows) h0 h1 h2
      have hlen : (R'.length + 1) + Dn.length + (rows.length + 3) ≤ N := by simpa using hN
      cases hc : pkv_cl r2 (Dn.reverse ++ true :: R') && decide (r0.length ≤ b)
      · rw [hc, if_neg (by simp)] at hg
        have hb := pkv_pkC'.seq_norm (ExecLe.pop_cons (k := 0) (cn := pkv_gF) (cf := pkv_gF) (ct := pkv_gT)
          (b := true) (s := R') rfl (by rw [pkv_u0]; exact hg))
        refine (ExecLe.loop_halt hb).cast ?_ (by omega)
        simp only [pkv_go, List.headD_cons, if_true, List.tail_cons]
        rw [hc]; rfl
      · rw [hc, if_pos rfl] at hg
        have ih := pkv_ex_mL N rows R' (true :: Dn) (b - r0.length) (k - r1.length) hs'
          (by simp; omega)
        have hb := pkv_pkC'.seq_norm (ExecLe.pop_cons (k := 0) (cn := pkv_gF) (cf := pkv_gF) (ct := pkv_gT)
          (b := true) (s := R') rfl (by rw [pkv_u0]; exact hg))
        refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
        simp only [pkv_go, List.headD_cons, if_true, List.tail_cons]
        rw [hc]; rfl

/-! ## The whole verifier -/

def pkv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (pkv_cnR 4) (.seq (pkv_cnR 5) pkv_mL))))

/-- Time bound of the verifier. -/
def pkv_Tver (n : ℕ) : ℕ := 100 * (n + 2) ^ 2

theorem pkv_exec_ver (z : Str) :
    ExecLe pkv_ver (init [z]).stk (.halt (pkv_vres (dec z).1 (dec z).2)) (pkv_Tver z.length) := by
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
      pkv_st y (enc (clauses w)) [] [] 0 0 0 0 := by
    funext j
    simp only [σ₂, σ₁, pkv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (pkv_st y (enc (clauses w)) [] [] 0 0 0 0) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hTv : pkv_Tver z.length = 100 * (z.length + 2) ^ 2 := rfl
  unfold pkv_vres pkv_ver
  rcases hcw : clauses w with _ | ⟨br, _ | ⟨kr, items⟩⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq (pkv_cnR 4) (.seq (pkv_cnR 5) pkv_mL))
        (pkv_st y (enc []) [] [] 0 0 0 0) (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [pkv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    rw [htl, hTv]; nlinarith
  · rw [hcw] at hpre hsum hsep
    have hb := pkv_cn4 (R := y) (Dn := []) (Y := []) (k := 0) (s := 0) (v := 0) (L := [])
      (hsep br (by simp))
    have hf : ExecLe (.seq (pkv_cnR 4) (.seq (pkv_cnR 5) pkv_mL))
        (pkv_st y (enc [br]) [] [] 0 0 0 0) (.halt false) (3 * br.length + 3 + 2) :=
      hb.seq_norm (ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [pkv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl)))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hsum
    rw [htl, hTv]; nlinarith
  · rw [hcw] at hpre hsum hsep hcl
    have hb := pkv_cn4 (R := y) (Dn := []) (Y := []) (k := 0) (s := 0) (v := 0)
      (L := kr :: items) (hsep br (by simp))
    have hk := pkv_cn5 (R := y) (Dn := []) (Y := []) (b := br.length) (s := 0) (v := 0)
      (L := items) (hsep kr (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hR := pkv_ex_mL z.length items y [] br.length kr.length
      (fun r hr => hsep r (by simp [hr])) (by simp; omega)
    refine (hpre _ _ _ (hb.seq_norm (hk.seq_norm hR))).cast rfl ?_
    rw [htl, hTv]
    unfold pkv_Tg
    have h1 : items.length * (20 * z.length + 60) ≤ z.length * (20 * z.length + 60) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

theorem pkv_Tver_le (n : ℕ) : pkv_Tver n ≤ tb 9 n := by
  unfold pkv_Tver tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 9 = (n + 2) ^ 7 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 100 ≤ (n + 2) ^ 7 := by norm_num at hm; omega
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.POKnap
