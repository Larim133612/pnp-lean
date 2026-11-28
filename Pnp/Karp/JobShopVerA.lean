import Pnp.Karp.JobShopVer

/-!
# Unary two-processor JOB-SHOP ∈ NP: the verifier program, part 2 (main loop, verifier)

`jsv_ver`: `phaseA`, `trimC 2`, `m2v_kr0` (`D` onto stack `10`), `move 2 3`, `move 10 17`, then
the main loop `jsv_oL` (three rows per task, see `Pnp/Karp/JobShopVer.lean`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.JobShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU Pnp.Karp.WCT
  Pnp.Karp.FlowShop

def jsv_B : Cmd :=
  .seq (srv_rd 5) (srv_pk 3 (.halt false) (.seq (srv_rd 6) (srv_pk 3 (.halt false)
    (.seq (srv_rd 7) jsv_C))))

def jsv_oB : Cmd := srv_pk 3 (.halt true) jsv_B

def jsv_oL : Cmd := .loop jsv_oB

/-- The stacks of the main loop. -/
def jsv_st (Y Q : Str) (P₁ P₂ : List (ℕ × ℕ)) (D e : ℕ) : ℕ → Str := fun j =>
  if j = 0 then Y else if j = 3 then Q else if j = 4 then srv_pe P₁ else
  if j = 17 then tpuv_u D else if j = 18 then srv_pe P₂ else if j = 20 then tpuv_u e else []

theorem jsv_jP_bd {N : ℕ} {P₁ P₂ : List (ℕ × ℕ)} {f : ℕ} {q : ℕ × ℕ}
    (h₁ : ∀ q ∈ P₁, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) (h₂ : ∀ q ∈ P₂, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N)
    (hq : q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) :
    (∀ r ∈ jP (q :: P₁) P₁ f, r.1 ≤ 2 * N ∧ r.2 ≤ 2 * N) ∧
      ∀ r ∈ jP P₂ (q :: P₂) f, r.1 ≤ 2 * N ∧ r.2 ≤ 2 * N := by
  unfold jP
  split_ifs
  · refine ⟨fun r hr => ?_, h₂⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hq
    · exact h₁ r hr
  · refine ⟨h₁, fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hq
    · exact h₂ r hr

theorem jsv_jP_len (q : ℕ × ℕ) (P₁ P₂ : List (ℕ × ℕ)) (f : ℕ) :
    (jP (q :: P₁) P₁ f).length ≤ P₁.length + 1 ∧ (jP P₂ (q :: P₂) f).length ≤ P₂.length + 1 := by
  unfold jP; split_ifs <;> simp

theorem jsv_ex_oL (N D : ℕ) (hD : D ≤ N) :
    ∀ (rs : List (List SatSym)) (e : ℕ) (P₁ P₂ : List (ℕ × ℕ)) (Y : Str),
    (∀ r ∈ rs, sep ∉ r) → (∀ r ∈ rs, r.length ≤ N) → P₁.length + rs.length ≤ N →
    P₂.length + rs.length ≤ N →
    (∀ q ∈ P₁, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) → (∀ q ∈ P₂, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) →
    e ≤ 2 * N → Y.length ≤ N →
    ExecLe jsv_oL (jsv_st Y (enc rs) P₁ P₂ D e) (.halt (jsv_go D e P₁ P₂ rs Y))
      ((rs.length + 1) * wcv_Ti N)
  | [], e, P₁, P₂, Y, _, _, _, _, _, _, _, _ => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simp [jsv_st, enc])
      (ExecLe.halt true _))).cast (by simp [jsv_go]) ?_
    have := wcv_pow3 N
    simp only [wcv_Ti, List.length_nil]; omega
  | [l], e, P₁, P₂, Y, hs, hl, _, _, _, _, _, _ => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l []
    have h1 := srv_ex_rd (k := 5) (by decide) l (jsv_st Y (enc [l]) P₁ P₂ D e) (enc [])
      (hs l (by simp)) (by simp [jsv_st, enc_cons])
    have h2 : ExecLe (srv_pk 3 (.halt false) (.seq (srv_rd 6) (srv_pk 3 (.halt false)
        (.seq (srv_rd 7) jsv_C))))
        (update (update (jsv_st Y (enc [l]) P₁ P₂ D e) 3 (enc []))
        5 (tpuv_u l.length ++ jsv_st Y (enc [l]) P₁ P₂ D e 5)) (.halt false) 2 :=
      ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)
    refine (ExecLe.loop_halt (srv_ex_pk (k := 3) (x := x) (t := t) (by simp [jsv_st, hx])
      (h1.seq_norm h2))).cast (by simp [jsv_go]) ?_
    have := hl l (by simp)
    have := wcv_pow3 N
    simp only [wcv_Ti, List.length_cons, List.length_nil]; omega
  | [l, r], e, P₁, P₂, Y, hs, hl, _, _, _, _, _, _ => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l [r]
    obtain ⟨x', t', hx'⟩ := kv_enc_ne r []
    have h1 := srv_ex_rd (k := 5) (by decide) l (jsv_st Y (enc [l, r]) P₁ P₂ D e) (enc [r])
      (hs l (by simp)) (by simp [jsv_st, enc_cons])
    set σ1 := update (update (jsv_st Y (enc [l, r]) P₁ P₂ D e) 3 (enc [r])) 5
      (tpuv_u l.length ++ jsv_st Y (enc [l, r]) P₁ P₂ D e 5)
    have h2 := srv_ex_rd (k := 6) (by decide) r σ1 (enc [])
      (hs r (by simp)) (by simp [σ1, enc_cons])
    have h3 : ExecLe (srv_pk 3 (.halt false) (.seq (srv_rd 7) jsv_C))
        (update (update σ1 3 (enc [])) 6 (tpuv_u r.length ++ σ1 6)) (.halt false) 2 :=
      ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)
    refine (ExecLe.loop_halt (srv_ex_pk (k := 3) (x := x) (t := t) (by simp [jsv_st, hx])
      (h1.seq_norm (srv_ex_pk (k := 3) (x := x') (t := t') (by simp [σ1, hx'])
        (h2.seq_norm h3))))).cast (by simp [jsv_go]) ?_
    have := hl l (by simp)
    have := hl r (by simp)
    have := wcv_pow3 N
    simp only [wcv_Ti, List.length_cons, List.length_nil]; nlinarith
  | a :: b :: c :: rs, e, P₁, P₂, Y, hs, hl, hl₁, hl₂, hP₁, hP₂, he, hY => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne a (b :: c :: rs)
    obtain ⟨x', t', hx'⟩ := kv_enc_ne b (c :: rs)
    obtain ⟨x'', t'', hx''⟩ := kv_enc_ne c rs
    have hal := hl a (by simp)
    have hbl := hl b (by simp)
    have hcl := hl c (by simp)
    set σ0 := jsv_st Y (enc (a :: b :: c :: rs)) P₁ P₂ D e
    have h1 := srv_ex_rd (k := 5) (by decide) a σ0 (enc (b :: c :: rs))
      (hs a (by simp)) (by simp [σ0, jsv_st, enc_cons])
    set σ1 := update (update σ0 3 (enc (b :: c :: rs))) 5 (tpuv_u a.length ++ σ0 5)
    have h2 := srv_ex_rd (k := 6) (by decide) b σ1 (enc (c :: rs))
      (hs b (by simp)) (by simp [σ1, enc_cons])
    set σ2 := update (update σ1 3 (enc (c :: rs))) 6 (tpuv_u b.length ++ σ1 6)
    have h3 := srv_ex_rd (k := 7) (by decide) c σ2 (enc rs)
      (hs c (by simp)) (by simp [σ2, enc_cons])
    set σ3 := update (update σ2 3 (enc rs)) 7 (tpuv_u c.length ++ σ2 7)
    simp only [List.length_cons] at hl₁ hl₂
    have r1 := srv_rdU_le Y
    have h4 := jsv_ex_C (N := N) (σ := σ3) (Y := Y) (P₁ := P₁) (P₂ := P₂)
      (a := a.length) (b := b.length) (c := c.length) (D := D) (e := e) hY hal hbl hcl hD he
      hP₁ hP₂ (by omega) (by omega)
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st]) (by simp [σ3, σ2, σ1, σ0, jsv_st])
      (by simp [σ3, σ2, σ1, σ0, jsv_st])
    have hB : ExecLe jsv_oB σ0 _ _ := srv_ex_pk (k := 3) (cn := .halt true) (x := x) (t := t)
      (by simp [σ0, jsv_st, hx]) (h1.seq_norm (srv_ex_pk (k := 3) (x := x') (t := t')
        (by simp [σ1, hx']) (h2.seq_norm (srv_ex_pk (k := 3) (x := x'') (t := t'')
          (by simp [σ2, hx'']) (h3.seq_norm h4)))))
    have hc : 3 * a.length + 3 + (2 + (3 * b.length + 3 + (2 + (3 * c.length + 3 +
        jsv_TC N)))) + 2 ≤ wcv_Ti N := by
      have e : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
      simp only [wcv_Ti, jsv_TC, fsv_TS]
      rw [e]; nlinarith
    set s := (srv_rdU Y).1
    set Y' := (srv_rdU Y).2
    rw [show jsv_go D e P₁ P₂ (a :: b :: c :: rs) Y =
      (((decide (c.length = 0) || decide (e ≤ s)) &&
        fsv_ok1 s a.length D (jP P₁ P₂ b.length)) &&
      jsv_go D (s + a.length) (jP ((s, s + a.length) :: P₁) P₁ b.length)
        (jP P₂ ((s, s + a.length) :: P₂) b.length) rs Y') from rfl]
    by_cases hk : ((decide (c.length = 0) || decide (e ≤ s)) &&
        fsv_ok1 s a.length D (jP P₁ P₂ b.length)) = true
    swap
    · rw [Bool.eq_false_iff.2 hk, Bool.false_and]
      rw [if_neg hk] at hB
      refine (ExecLe.loop_halt hB).cast rfl ?_
      simp only [List.length_cons]
      nlinarith
    · rw [hk, Bool.true_and]
      rw [if_pos hk] at hB
      simp only [fsv_ok1, Bool.and_eq_true, decide_eq_true_eq] at hk
      have hsN : s ≤ N := by omega
      have hq : (s, s + a.length).1 ≤ 2 * N ∧ (s, s + a.length).2 ≤ 2 * N := by
        simp; omega
      obtain ⟨b₁, b₂⟩ := jsv_jP_bd (f := b.length) hP₁ hP₂ hq
      obtain ⟨c₁, c₂⟩ := jsv_jP_len (s, s + a.length) P₁ P₂ b.length
      have ih := jsv_ex_oL N D hD rs (s + a.length) (jP ((s, s + a.length) :: P₁) P₁ b.length)
        (jP P₂ ((s, s + a.length) :: P₂) b.length) Y'
        (fun q hq => hs q (by simp [hq])) (fun q hq => hl q (by simp [hq]))
        (by omega) (by omega) b₁ b₂ (by omega) (by omega)
      have e : update (update (update (update (update (update (update σ3
          0 Y') 20 (tpuv_u (s + a.length)))
          4 (srv_pe (jP ((s, s + a.length) :: P₁) P₁ b.length)))
          18 (srv_pe (jP P₂ ((s, s + a.length) :: P₂) b.length)))
          5 []) 6 []) 7 [] =
          jsv_st Y' (enc rs) (jP ((s, s + a.length) :: P₁) P₁ b.length)
            (jP P₂ ((s, s + a.length) :: P₂) b.length) D (s + a.length) := by
        funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ3, σ2, σ1, σ0, jsv_st]
      rw [e] at hB
      refine (ExecLe.loop_norm hB ih).cast rfl ?_
      simp only [List.length_cons]
      nlinarith

/-! ## The whole verifier -/

def jsv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq m2v_kr0 (.seq (move 2 3) (.seq (move 10 17) jsv_oL))))

theorem jsv_exec_ver (z : Str) :
    ExecLe jsv_ver (init [z]).stk (.halt (jsv_vres (dec z).1 (dec z).2)) (fsv_Tver z.length) := by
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
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c σ₂ r T →
      ExecLe (.seq phaseA (.seq (trimC 2) c)) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + T)) :=
    fun c r T h => hA.seq_norm (hT.seq_norm h)
  have hTi : 0 ≤ wcv_Ti z.length := Nat.zero_le _
  unfold jsv_vres jsv_ver
  rcases hcw : (clauses w).reverse with _ | ⟨kr, rr⟩
  · have h2 : σ₂ 2 = [] := by
      simp only [σ₂, update_self, trunc]
      rw [List.reverse_eq_nil_iff.1 hcw]; rfl
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.pop_nil h2 (ExecLe.halt false _)))).cast rfl ?_
    unfold fsv_Tver; nlinarith
  · have hcl : clauses w = rr.reverse ++ [kr] := by
      rw [← List.reverse_reverse (clauses w), hcw]; simp
    set u := rr.reverse.flatMap (· ++ [sep])
    have htr : trunc w = u ++ (kr ++ [sep]) := by simp [trunc, hcl, u]
    have hsep : sep ∉ kr := sep_not_mem_clauses w kr (by simp [hcl])
    have hu : u = [] ∨ ∃ u', u = u' ++ [sep] := by
      rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
      · left; simp only [u, h]; rfl
      · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u, h]; simp⟩
    have h2 : σ₂ 2 = false :: false :: (rc kr.reverse ++ (u.flatMap ic).reverse) := by
      simp only [σ₂, update_self, htr, rc_eq]
      simp [List.flatMap_append, ic]
    set σ' := update σ₂ 2 (rc kr.reverse ++ (u.flatMap ic).reverse)
    have hK := m2v_ex_krL u hu kr.reverse σ' 0 (by simpa using hsep) (by simp [σ'])
      (by simp [σ', σ₂, σ₁, he 10 (by decide)])
    have hK0 : ExecLe m2v_kr0 σ₂ (.norm (update (update σ' 2 ((u.flatMap ic).reverse)) 10
        (List.replicate (kr.reverse.length + 0) true))) (4 * kr.reverse.length + 6 + 1 + 1) :=
      ExecLe.pop_cons (b := false) h2 (ExecLe.pop_cons (b := false)
        (s := rc kr.reverse ++ (u.flatMap ic).reverse) (by simp)
        (by simpa [σ', update_idem] using hK))
    set σ₃ := update (update σ' 2 ((u.flatMap ic).reverse)) 10
        (List.replicate (kr.reverse.length + 0) true)
    have hul : u.length + kr.length + 1 = (trunc w).length := by simp [htr]; omega
    have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₃ rfl
    set σ₆ := update (update σ₃ 2 []) 3 ((σ₃ 2).reverse ++ σ₃ 3)
    have hM2 := exec_move (a := 10) (b := 17) (by decide) (tpuv_u kr.length) σ₆
      (by simp [σ₆, σ₃, tpuv_u])
    set σ₇ := update (update σ₆ 10 []) 17 ((tpuv_u kr.length).reverse ++ σ₆ 17)
    have hσ : σ₇ = jsv_st y (enc rr.reverse) [] [] kr.length 0 := by
      funext j
      rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
        simp [σ₇, σ₆, σ₃, σ', σ₂, σ₁, jsv_st, he, u, enc, tpuv_u, srv_pe]
    have hsum := sum_length_le rr.reverse
    have hul2 : u.length = (rr.reverse.map List.length).sum + rr.reverse.length := by
      rw [hsum]
    have hwz : w.length ≤ z.length := by have := dec_length z; omega
    have hyz : y.length ≤ z.length := by have := dec_length z; omega
    have hrl : rr.length ≤ u.length := by simp at hul2; omega
    have hR := jsv_ex_oL z.length kr.length (by omega) rr.reverse 0 [] [] y
      (fun r hr => sep_not_mem_clauses w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr])))
      (fun r hr => (srv_row_le w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr]))).trans
        (by omega))
      (by simp; omega) (by simp; omega) (by simp) (by simp) (by omega) (by omega)
    rw [← hσ] at hR
    refine (hpre _ _ _ (hK0.seq_norm ((ExecLe.of hM).seq_norm
      ((ExecLe.of hM2).seq_norm hR)))).cast (by simp) ?_
    have hc : (u.flatMap ic).length = 2 * u.length := length_flatMap_ic u
    have h52 : σ₃ 2 = (u.flatMap ic).reverse := by simp [σ₃]
    have hk : (rr.reverse.length + 1) * wcv_Ti z.length ≤ (z.length + 1) * wcv_Ti z.length :=
      Nat.mul_le_mul_right _ (by simp; omega)
    simp only [h52, List.length_reverse, hc, fsv_Tver, tpuv_u_length] at hk ⊢
    omega

end Pnp.Karp.JobShop
