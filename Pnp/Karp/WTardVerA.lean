import Pnp.Karp.WTardVer

/-!
# Unary WEIGHTED TARDINESS ∈ NP: the verifier program, part 2 (main loop, whole verifier)

`wtv_ver`: `phaseA`, `trimC 2`, `m2v_kr0` (`K` onto stack `10`), `move 2 3`, `move 10 17`, then
the main loop `wtv_oL` (three rows per task, see `Pnp/Karp/WTardVer.lean`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.WTard

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU Pnp.Karp.WCT

/-- The final test `C ≤ K`. -/
def wtv_fin : Cmd := tpv_test 20 17 (.halt false) (.halt true)

def wtv_B : Cmd :=
  .seq (srv_rd 5) (srv_pk 3 (.halt false) (.seq (srv_rd 6) (srv_pk 3 (.halt false)
    (.seq (srv_rd 7) wtv_C))))

def wtv_oB : Cmd := srv_pk 3 wtv_fin wtv_B

def wtv_oL : Cmd := .loop wtv_oB

/-- The stacks of the main loop. -/
def wtv_st (Y Q P : Str) (K C : ℕ) : ℕ → Str := fun j =>
  if j = 0 then Y else if j = 3 then Q else if j = 4 then P else if j = 17 then tpuv_u K else
  if j = 20 then tpuv_u C else []

theorem wtv_ex_oL (N K : ℕ) (hK : K ≤ N) :
    ∀ (rs : List (List SatSym)) (P : List (ℕ × ℕ)) (C : ℕ) (Y : Str),
    (∀ r ∈ rs, sep ∉ r) → (∀ r ∈ rs, r.length ≤ N) → P.length + rs.length ≤ N →
    (∀ q ∈ P, q.1 ≤ N * N + 2 * N ∧ q.2 ≤ N * N + 2 * N) → Y.length ≤ N →
    C ≤ P.length * (2 * N * N) →
    ExecLe wtv_oL (wtv_st Y (enc rs) (srv_pe P) K C) (.halt (wtv_go K P C rs Y))
      ((rs.length + 1) * wcv_Ti N)
  | [], P, C, Y, _, _, hPl, _, _, hC => by
    have hT := tpv_ex_test (a := 20) (b := 17) (cn := .halt false) (ct := .halt true)
      (r := .halt (decide (C ≤ K))) (T := 1) (by decide) (by decide) (by decide)
      (σ := wtv_st Y (enc []) (srv_pe P) K C) (X := tpuv_u C) (Y := tpuv_u K) rfl rfl rfl (by
        rw [tpuv_le_u]
        cases decide (C ≤ K) <;> exact ExecLe.halt _ _)
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simp [wtv_st, enc]) hT)).cast
      (by simp [wtv_go]) ?_
    have hPN : P.length ≤ N := by simp at hPl; omega
    have : P.length * (2 * N * N) ≤ N * (2 * N * N) := Nat.mul_le_mul_right _ hPN
    simp only [wcv_Ti, tpuv_u_length, List.length_nil, zero_add, one_mul]
    have e : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
    have e2 : N * (2 * N * N) = 2 * (N * N * N) := by ring
    rw [e]; rw [e2] at this; omega
  | [l], P, C, Y, hs, hl, _, _, _, _ => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l []
    have h1 := srv_ex_rd (k := 5) (by decide) l (wtv_st Y (enc [l]) (srv_pe P) K C) (enc [])
      (hs l (by simp)) (by simp [wtv_st, enc_cons])
    have h2 : ExecLe (srv_pk 3 (.halt false) (.seq (srv_rd 6) (srv_pk 3 (.halt false)
        (.seq (srv_rd 7) wtv_C))))
        (update (update (wtv_st Y (enc [l]) (srv_pe P) K C) 3 (enc []))
        5 (tpuv_u l.length ++ wtv_st Y (enc [l]) (srv_pe P) K C 5)) (.halt false) 2 :=
      ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)
    refine (ExecLe.loop_halt (srv_ex_pk (k := 3) (x := x) (t := t) (by simp [wtv_st, hx])
      (h1.seq_norm h2))).cast (by simp [wtv_go]) ?_
    have := hl l (by simp)
    have := wcv_pow3 N
    simp only [wcv_Ti, List.length_cons, List.length_nil]; omega
  | [l, r], P, C, Y, hs, hl, _, _, _, _ => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l [r]
    obtain ⟨x', t', hx'⟩ := kv_enc_ne r []
    have h1 := srv_ex_rd (k := 5) (by decide) l (wtv_st Y (enc [l, r]) (srv_pe P) K C) (enc [r])
      (hs l (by simp)) (by simp [wtv_st, enc_cons])
    set σ1 := update (update (wtv_st Y (enc [l, r]) (srv_pe P) K C) 3 (enc [r])) 5
      (tpuv_u l.length ++ wtv_st Y (enc [l, r]) (srv_pe P) K C 5)
    have h2 := srv_ex_rd (k := 6) (by decide) r σ1 (enc [])
      (hs r (by simp)) (by simp [σ1, enc_cons])
    have h3 : ExecLe (srv_pk 3 (.halt false) (.seq (srv_rd 7) wtv_C))
        (update (update σ1 3 (enc [])) 6 (tpuv_u r.length ++ σ1 6)) (.halt false) 2 :=
      ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)
    refine (ExecLe.loop_halt (srv_ex_pk (k := 3) (x := x) (t := t) (by simp [wtv_st, hx])
      (h1.seq_norm (srv_ex_pk (k := 3) (x := x') (t := t') (by simp [σ1, hx'])
        (h2.seq_norm h3))))).cast (by simp [wtv_go]) ?_
    have := hl l (by simp)
    have := hl r (by simp)
    have := wcv_pow3 N
    simp only [wcv_Ti, List.length_cons, List.length_nil]; nlinarith
  | l :: wt :: d :: rs, P, C, Y, hs, hl, hPl, hP, hY, hC => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l (wt :: d :: rs)
    obtain ⟨x', t', hx'⟩ := kv_enc_ne wt (d :: rs)
    obtain ⟨x'', t'', hx''⟩ := kv_enc_ne d rs
    have hll := hl l (by simp)
    have hwl := hl wt (by simp)
    have hdl := hl d (by simp)
    set σ0 := wtv_st Y (enc (l :: wt :: d :: rs)) (srv_pe P) K C
    have h1 := srv_ex_rd (k := 5) (by decide) l σ0 (enc (wt :: d :: rs))
      (hs l (by simp)) (by simp [σ0, wtv_st, enc_cons])
    set σ1 := update (update σ0 3 (enc (wt :: d :: rs))) 5 (tpuv_u l.length ++ σ0 5)
    have h2 := srv_ex_rd (k := 6) (by decide) wt σ1 (enc (d :: rs))
      (hs wt (by simp)) (by simp [σ1, enc_cons])
    set σ2 := update (update σ1 3 (enc (d :: rs))) 6 (tpuv_u wt.length ++ σ1 6)
    have h3 := srv_ex_rd (k := 7) (by decide) d σ2 (enc rs)
      (hs d (by simp)) (by simp [σ2, enc_cons])
    set σ3 := update (update σ2 3 (enc rs)) 7 (tpuv_u d.length ++ σ2 7)
    set s := (srv_rdU Y).1
    set Y2 := (srv_rdU Y).2
    have hr1 := srv_rdU_le Y
    have hsN : s ≤ N := by omega
    have hPN : P.length ≤ N := by simp at hPl; omega
    have h4 := wtv_ex_C (M := N * N + 2 * N) (σ := σ3) (Y := Y) (P := P)
      (l := l.length) (wt := wt.length) (d := d.length) (C := C)
      (by nlinarith) hP
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st]) (by simp [σ3, σ2, σ1, σ0, wtv_st])
      (by simp [σ3, σ2, σ1, σ0, wtv_st])
    have hB : ExecLe wtv_oB σ0 _ _ := srv_ex_pk (k := 3) (cn := wtv_fin) (x := x) (t := t)
      (by simp [σ0, wtv_st, hx]) (h1.seq_norm (srv_ex_pk (k := 3) (x := x') (t := t')
        (by simp [σ1, hx']) (h2.seq_norm (srv_ex_pk (k := 3) (x := x'') (t := t'')
          (by simp [σ2, hx'']) (h3.seq_norm h4)))))
    have hTC := wtv_TC_le (P := P) (l := l.length) (wt := wt.length) (d := d.length) (s := s)
      hPN hP hll hwl hdl hsN
    have hc : 3 * l.length + 3 + (2 + (3 * wt.length + 3 + (2 + (3 * d.length + 3 +
        (2 * s + 2 + wtv_TE (N * N + 2 * N) P l.length wt.length d.length s))))) + 2 ≤
        wcv_Ti N := by
      have hX := wcv_pow3 N
      rw [wcv_Ti]
      omega
    rw [show wtv_go K P C (l :: wt :: d :: rs) Y = (srv_ok s (s + l.length) P &&
      wtv_go K ((s, s + l.length) :: P) (wt.length * (s + l.length - d.length) + C) rs Y2)
      from rfl]
    by_cases hk : srv_ok s (s + l.length) P = true
    swap
    · rw [Bool.eq_false_iff.2 hk, Bool.false_and]
      rw [if_neg hk] at hB
      refine (ExecLe.loop_halt hB).cast rfl ?_
      simp only [List.length_cons]
      nlinarith
    · rw [hk, Bool.true_and]
      rw [if_pos hk] at hB
      have ih := wtv_ex_oL N K hK rs ((s, s + l.length) :: P)
        (wt.length * (s + l.length - d.length) + C) Y2
        (fun q hq => hs q (by simp [hq])) (fun q hq => hl q (by simp [hq]))
        (by simp at hPl ⊢; omega) (by
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp; constructor <;> nlinarith
          · exact hP q hq) (by show (srv_rdU Y).2.length ≤ N; omega) (by
          have : wt.length * (s + l.length - d.length) ≤ N * (N + N) :=
            Nat.mul_le_mul hwl (by omega)
          simp only [List.length_cons]
          have e : (P.length + 1) * (2 * N * N) = P.length * (2 * N * N) + N * (N + N) := by
            ring
          rw [e]; omega)
      have e : update (update (update (update (update (update σ3 0 Y2) 4
          (srv_pe ((s, s + l.length) :: P))) 5 []) 6 []) 7 []) 20
          (tpuv_u (wt.length * (s + l.length - d.length) + C)) =
          wtv_st Y2 (enc rs) (srv_pe ((s, s + l.length) :: P)) K
            (wt.length * (s + l.length - d.length) + C) := by
        funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ3, σ2, σ1, σ0, wtv_st]
      rw [e] at hB
      refine (ExecLe.loop_norm hB ih).cast rfl ?_
      simp only [List.length_cons]
      nlinarith

/-! ## The whole verifier -/

def wtv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq m2v_kr0 (.seq (move 2 3) (.seq (move 10 17) wtv_oL))))

/-- Time bound of the verifier. -/
def wtv_Tver (n : ℕ) : ℕ := 30 * n + 60 + (n + 1) * wcv_Ti n

theorem wtv_exec_ver (z : Str) :
    ExecLe wtv_ver (init [z]).stk (.halt (wtv_vres (dec z).1 (dec z).2)) (wtv_Tver z.length) := by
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
  unfold wtv_vres wtv_ver
  rcases hcw : (clauses w).reverse with _ | ⟨kr, rr⟩
  · have h2 : σ₂ 2 = [] := by
      simp only [σ₂, update_self, trunc]
      rw [List.reverse_eq_nil_iff.1 hcw]; rfl
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.pop_nil h2 (ExecLe.halt false _)))).cast rfl ?_
    unfold wtv_Tver; nlinarith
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
    have hσ : σ₇ = wtv_st y (enc rr.reverse) (srv_pe []) kr.length 0 := by
      funext j
      rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
        simp [σ₇, σ₆, σ₃, σ', σ₂, σ₁, wtv_st, he, u, enc, tpuv_u, srv_pe]
    have hsum := sum_length_le rr.reverse
    have hul2 : u.length = (rr.reverse.map List.length).sum + rr.reverse.length := by
      rw [hsum]
    have hwz : w.length ≤ z.length := by have := dec_length z; omega
    have hyz : y.length ≤ z.length := by have := dec_length z; omega
    have hrl : rr.length ≤ u.length := by simp at hul2; omega
    have hR := wtv_ex_oL z.length kr.length (by omega) rr.reverse [] 0 y
      (fun r hr => sep_not_mem_clauses w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr])))
      (fun r hr => (srv_row_le w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr]))).trans
        (by omega))
      (by simp; omega) (by simp) (by omega) (by simp)
    rw [← hσ] at hR
    refine (hpre _ _ _ (hK0.seq_norm ((ExecLe.of hM).seq_norm
      ((ExecLe.of hM2).seq_norm hR)))).cast (by simp) ?_
    have hc : (u.flatMap ic).length = 2 * u.length := length_flatMap_ic u
    have h52 : σ₃ 2 = (u.flatMap ic).reverse := by simp [σ₃]
    have hk : (rr.reverse.length + 1) * wcv_Ti z.length ≤ (z.length + 1) * wcv_Ti z.length :=
      Nat.mul_le_mul_right _ (by simp; omega)
    simp only [h52, List.length_reverse, hc, wtv_Tver, tpuv_u_length] at hk ⊢
    omega

theorem wtv_Tver_le (n : ℕ) : wtv_Tver n ≤ tb 12 n := by
  have := wcv_Tver_le n
  unfold wcv_Tver at this
  unfold wtv_Tver
  exact this

end Pnp.Karp.WTard
