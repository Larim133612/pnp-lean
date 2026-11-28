import Pnp.Karp.WTardVerA
import Pnp.Karp.FlowShop

/-!
# Unary three-machine FLOW-SHOP ∈ NP: the verifier program, part 1 (semantics, one job)

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [Dv]`, job `j` = rows `3 j`, `3 j + 1`, `3 j + 2`: the task lengths on the
machines `1, 2, 3`, see `Pnp/Karp/FlowShop.lean`) and a certificate `y : List Bool`: per job its
three start times `s₁, s₂, s₃` in unary, each closed by a `false` (`srv_rdU`).

`fsv_go` checks per job and machine `k` that the task `(sₖ, sₖ + tₖ)` ends by the next start
time (by `D` for machine `3`) and is disjoint from the earlier tasks on machine `k` (lists
`P₁, P₂, P₃`, as in `Pnp/Karp/SeqRDVer.lean`).

Stacks: `0` certificate, `3` rows, `4`, `18`, `19` the interval lists, `5`, `6`, `7` the task
lengths, `8` the start time, `16` the bound (next start time or `D`), `17` `D`, `9`–`15`
temporaries (as in `srv_iL`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.FlowShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.SeqRD

/-! ## Semantics -/

/-- One machine: the task `(s, s + t)` ends by `b` and is disjoint from the intervals `P`. -/
def fsv_ok1 (s t b : ℕ) (P : List (ℕ × ℕ)) : Bool := decide (s + t ≤ b) && srv_ok s (s + t) P

/-- What the main loop computes (deadline `D`, intervals `P₁, P₂, P₃`). -/
def fsv_go (D : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (List SatSym) →
    Str → Bool
  | _, _, _, [], _ => true
  | _, _, _, [_], _ => false
  | _, _, _, [_, _], _ => false
  | P₁, P₂, P₃, a :: b :: c :: rs, Y =>
    fsv_ok1 (srv_rdU Y).1 a.length (srv_rdU (srv_rdU Y).2).1 P₁ &&
    fsv_ok1 (srv_rdU (srv_rdU Y).2).1 b.length (srv_rdU (srv_rdU (srv_rdU Y).2).2).1 P₂ &&
    fsv_ok1 (srv_rdU (srv_rdU (srv_rdU Y).2).2).1 c.length D P₃ &&
    fsv_go D (((srv_rdU Y).1, (srv_rdU Y).1 + a.length) :: P₁)
      (((srv_rdU (srv_rdU Y).2).1, (srv_rdU (srv_rdU Y).2).1 + b.length) :: P₂)
      (((srv_rdU (srv_rdU (srv_rdU Y).2).2).1,
        (srv_rdU (srv_rdU (srv_rdU Y).2).2).1 + c.length) :: P₃)
      rs (srv_rdU (srv_rdU (srv_rdU Y).2).2).2

/-- The answer of the verifier on `(w, y)`. -/
def fsv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | Dv :: rr => fsv_go Dv.length [] [] [] rr.reverse y
  | _ => false

/-! ## Pushing an interval -/

/-- Push the interval `(s, e)` (stacks `8`, `5`) onto stack `p`. -/
def fsv_push (p : ℕ) : Cmd :=
  .seq (.push p false) (.seq (move 5 p) (.seq (.push p false) (.seq (move 8 p) (.push p true))))

theorem fsv_ex_push {p : ℕ} (hp5 : p ≠ 5) (hp8 : p ≠ 8) {σ : ℕ → Str} {s e : ℕ}
    (h5 : σ 5 = tpuv_u e) (h8 : σ 8 = tpuv_u s) :
    ExecLe (fsv_push p) σ (.norm (update (update (update σ p
      (true :: (tpuv_u s ++ false :: (tpuv_u e ++ false :: σ p)))) 5 []) 8 []))
      (2 * e + 2 * s + 9) := by
  have h1 := ExecLe.push p false σ
  set σ1 := update σ p (false :: σ p)
  have h2 := exec_move (a := 5) (b := p) (Ne.symm hp5) (tpuv_u e) σ1 (by simp [σ1, h5, Ne.symm hp5])
  set σ2 := update (update σ1 5 []) p ((tpuv_u e).reverse ++ σ1 p)
  have h3 := ExecLe.push p false σ2
  set σ3 := update σ2 p (false :: σ2 p)
  have h4 := exec_move (a := 8) (b := p) (Ne.symm hp8) (tpuv_u s) σ3
    (by simp [σ3, σ2, σ1, h8, Ne.symm hp8])
  set σ4 := update (update σ3 8 []) p ((tpuv_u s).reverse ++ σ3 p)
  have h5' := ExecLe.push p true σ4
  refine (h1.seq_norm ((ExecLe.of h2).seq_norm (h3.seq_norm ((ExecLe.of h4).seq_norm
    h5')))).cast ?_ (by simp [tpuv_u_length]; omega)
  congr 1
  funext j; simp only [σ4, σ3, σ2, σ1, update_apply, tpuv_u_rev]
  split_ifs <;> simp_all

/-! ## One machine -/

def fsv_S (p : ℕ) : Cmd :=
  .seq (copyVia 8 5 15) (.seq (copyVia 5 12 15) (.seq (copyVia 16 13 15) (.seq (srv_tst 12 13)
    (.seq (copyVia p 9 15) (.seq srv_iL (fsv_push p))))))

/-- The time bound of one machine. -/
def fsv_TS (N : ℕ) : ℕ := 100 * (N * N) + 200 * N + 100

theorem fsv_ex_S {p N : ℕ} (hp : p ≠ 5 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 ∧ p ≠ 11 ∧ p ≠ 12 ∧ p ≠ 13 ∧
      p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16)
    {σ : ℕ → Str} {P : List (ℕ × ℕ)} {s t b : ℕ}
    (hs : s ≤ N) (ht : t ≤ N) (hb : b ≤ N) (hP : ∀ q ∈ P, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N)
    (hPl : P.length ≤ N)
    (hpP : σ p = srv_pe P) (h5 : σ 5 = tpuv_u t) (h8 : σ 8 = tpuv_u s) (h16 : σ 16 = tpuv_u b)
    (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = []) (h12 : σ 12 = []) (h13 : σ 13 = [])
    (h14 : σ 14 = []) (h15 : σ 15 = []) :
    ExecLe (fsv_S p) σ (if fsv_ok1 s t b P then
      .norm (update (update (update σ p (srv_pe ((s, s + t) :: P))) 5 []) 8 [])
      else .halt false) (fsv_TS N) := by
  obtain ⟨p5, p8, p9, p10, p11, p12, p13, p14, p15, p16⟩ := hp
  have h1 := exec_copyVia (a := 8) (b := 5) (t := 15) (by decide) (by decide) (by decide) σ h15
  set σ1 := update σ 5 (σ 8 ++ σ 5)
  have h2 := exec_copyVia (a := 5) (b := 12) (t := 15) (by decide) (by decide) (by decide) σ1
    (by simp [σ1, h15])
  set σ2 := update σ1 12 (σ1 5 ++ σ1 12)
  have h3 := exec_copyVia (a := 16) (b := 13) (t := 15) (by decide) (by decide) (by decide) σ2
    (by simp [σ2, σ1, h15])
  set σ3 := update σ2 13 (σ2 16 ++ σ2 13)
  have h4 := srv_ex_tst (a := 12) (b := 13) (x := s + t) (y := b) (σ := σ3) (by decide)
    (by decide) (by decide) (by simp [σ3, σ2, σ1, h5, h8, h12, tpuv_u_add])
    (by simp [σ3, σ2, σ1, h16, h13]) (by simp [σ3, σ2, σ1, h14])
  set σ4 := update (update σ3 12 []) 13 []
  have l1 : (σ 8).length = s := by simp [h8, tpuv_u_length]
  have l2 : (σ1 5).length = s + t := by simp [σ1, h8, h5, tpuv_u_length]
  have l3 : (σ2 16).length = b := by simp [σ2, σ1, h16, tpuv_u_length]
  have hpe := srv_pe_length_le (2 * N) P hP
  have e1 : P.length * (2 * (2 * N) + 3) ≤ N * (4 * N + 3) := by
    have := Nat.mul_le_mul_right (2 * (2 * N) + 3) hPl; nlinarith
  have e2 : P.length * (34 * (2 * N) + 40) ≤ N * (68 * N + 40) := by
    have := Nat.mul_le_mul_right (34 * (2 * N) + 40) hPl; nlinarith
  by_cases hst : s + t ≤ b
  · rw [if_pos (decide_eq_true hst)] at h4
    have h5' := exec_copyVia (a := p) (b := 9) (t := 15) p9 p15 (by decide) σ4
      (by simp [σ4, σ3, σ2, σ1, h15])
    set σ5 := update σ4 9 (σ4 p ++ σ4 9)
    have h6 := srv_ex_iL (s := s) (e := s + t) (N := 2 * N) (by omega) (by omega) P σ5 hP
      (by simp [σ5, σ4, σ3, σ2, σ1, h9, hpP, p9, p12, p13, p5, Ne.symm p9, Ne.symm p12, Ne.symm p13,
        Ne.symm p5]) (by simp [σ5, σ4, σ3, σ2, σ1, h8])
      (by simp [σ5, σ4, σ3, σ2, σ1, h8, h5, tpuv_u_add]) (by simp [σ5, σ4, σ3, σ2, σ1, h10])
      (by simp [σ5, σ4, σ3, σ2, σ1, h11]) (by simp [σ5, σ4, σ3, σ2, σ1])
      (by simp [σ5, σ4, σ3, σ2, σ1]) (by simp [σ5, σ4, σ3, σ2, σ1, h14])
      (by simp [σ5, σ4, σ3, σ2, σ1, h15])
    have h7 := fsv_ex_push (p := p) p5 p8 (σ := update σ5 9 []) (s := s) (e := s + t)
      (by simp [σ5, σ4, σ3, σ2, σ1, h8, h5, tpuv_u_add])
      (by simp [σ5, σ4, σ3, σ2, σ1, h8])
    have hx := srv_sq h6 (fun _ => h7)
    have l4 : (σ4 p).length = (srv_pe P).length := by
      simp [σ4, σ3, σ2, σ1, hpP, p5, p12, p13]
    refine ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm ((ExecLe.of h3).seq_norm
      (h4.seq_norm ((ExecLe.of h5').seq_norm hx))))).cast ?_ ?_
    · have hk : fsv_ok1 s t b P = srv_ok s (s + t) P := by simp [fsv_ok1, hst]
      rw [hk]
      congr 2
      funext j
      simp only [σ5, σ4, σ3, σ2, σ1, update_apply]
      split_ifs <;> simp_all [srv_pe, tpuv_u_add]
    · rw [l1, l2, l3, l4, fsv_TS]
      nlinarith
  · rw [if_neg (by simpa using hst)] at h4
    have hk : fsv_ok1 s t b P = false := by simp [fsv_ok1, hst]
    rw [hk, if_neg (by simp)]
    refine ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm ((ExecLe.of h3).seq_norm
      (ExecLe.seq_halt h4)))).cast rfl ?_
    rw [l1, l2, l3, fsv_TS]
    nlinarith

/-! ## One job -/

def fsv_C : Cmd :=
  .seq (srv_ru 0 8) (.seq (srv_ru 0 16) (.seq (fsv_S 4) (.seq (move 16 8) (.seq (move 6 5)
    (.seq (srv_ru 0 16) (.seq (fsv_S 18) (.seq (move 16 8) (.seq (move 7 5)
      (.seq (copyVia 17 16 15) (.seq (fsv_S 19) (drain 16)))))))))))

/-- The time bound of one job. -/
def fsv_TC (N : ℕ) : ℕ := 3 * fsv_TS N + 30 * N + 30

theorem fsv_ex_C {N : ℕ} {σ : ℕ → Str} {Y : Str} {P₁ P₂ P₃ : List (ℕ × ℕ)} {a b c D : ℕ}
    (hY : Y.length ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hD : D ≤ N)
    (hP₁ : ∀ q ∈ P₁, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) (hP₂ : ∀ q ∈ P₂, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N)
    (hP₃ : ∀ q ∈ P₃, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N)
    (hl₁ : P₁.length ≤ N) (hl₂ : P₂.length ≤ N) (hl₃ : P₃.length ≤ N)
    (h0 : σ 0 = Y) (h4 : σ 4 = srv_pe P₁) (h18 : σ 18 = srv_pe P₂) (h19 : σ 19 = srv_pe P₃)
    (h5 : σ 5 = tpuv_u a) (h6 : σ 6 = tpuv_u b) (h7 : σ 7 = tpuv_u c) (h17 : σ 17 = tpuv_u D)
    (h8 : σ 8 = []) (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = []) (h12 : σ 12 = [])
    (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = []) :
    ExecLe fsv_C σ (if (fsv_ok1 (srv_rdU Y).1 a (srv_rdU (srv_rdU Y).2).1 P₁ &&
        fsv_ok1 (srv_rdU (srv_rdU Y).2).1 b (srv_rdU (srv_rdU (srv_rdU Y).2).2).1 P₂ &&
        fsv_ok1 (srv_rdU (srv_rdU (srv_rdU Y).2).2).1 c D P₃) then
      .norm (update (update (update (update (update (update (update σ
        0 (srv_rdU (srv_rdU (srv_rdU Y).2).2).2)
        4 (srv_pe (((srv_rdU Y).1, (srv_rdU Y).1 + a) :: P₁)))
        18 (srv_pe (((srv_rdU (srv_rdU Y).2).1, (srv_rdU (srv_rdU Y).2).1 + b) :: P₂)))
        19 (srv_pe (((srv_rdU (srv_rdU (srv_rdU Y).2).2).1,
          (srv_rdU (srv_rdU (srv_rdU Y).2).2).1 + c) :: P₃)))
        5 []) 6 []) 7 [])
      else .halt false) (fsv_TC N) := by
  have r1 := srv_rdU_le Y
  have r2 := srv_rdU_le (srv_rdU Y).2
  have r3 := srv_rdU_le (srv_rdU (srv_rdU Y).2).2
  set s₁ := (srv_rdU Y).1
  set Y₁ := (srv_rdU Y).2
  set s₂ := (srv_rdU Y₁).1
  set Y₂ := (srv_rdU Y₁).2
  set s₃ := (srv_rdU Y₂).1
  set Y₃ := (srv_rdU Y₂).2
  have hs₁ : s₁ ≤ N := by omega
  have hs₂ : s₂ ≤ N := by omega
  have hs₃ : s₃ ≤ N := by omega
  have g1 := srv_ex_ru (a := 0) (b := 8) (by decide) Y σ h0
  set σ1 := update (update σ 0 Y₁) 8 (tpuv_u s₁ ++ σ 8)
  have g2 := srv_ex_ru (a := 0) (b := 16) (by decide) Y₁ σ1 (by simp [σ1])
  set σ2 := update (update σ1 0 Y₂) 16 (tpuv_u s₂ ++ σ1 16)
  have g3 := fsv_ex_S (p := 4) (N := N) (by decide) (σ := σ2) (P := P₁) (s := s₁) (t := a)
    (b := s₂) hs₁ ha hs₂ hP₁ hl₁ (by simp [σ2, σ1, h4]) (by simp [σ2, σ1, h5])
    (by simp [σ2, σ1, h8]) (by simp [σ2, σ1, h16]) (by simp [σ2, σ1, h9])
    (by simp [σ2, σ1, h10]) (by simp [σ2, σ1, h11]) (by simp [σ2, σ1, h12])
    (by simp [σ2, σ1, h13]) (by simp [σ2, σ1, h14]) (by simp [σ2, σ1, h15])
  have hTS := fsv_TS N
  by_cases k1 : fsv_ok1 s₁ a s₂ P₁ = true
  swap
  · rw [if_neg k1] at g3
    rw [Bool.eq_false_iff.2 k1]
    refine (g1.seq_norm (g2.seq_norm (ExecLe.seq_halt g3))).cast (by simp) ?_
    simp only [fsv_TC]; omega
  rw [if_pos k1] at g3
  set σ3 := update (update (update σ2 4 (srv_pe ((s₁, s₁ + a) :: P₁))) 5 []) 8 []
  have g4 := exec_move (a := 16) (b := 8) (by decide) (tpuv_u s₂) σ3 (by simp [σ3, σ2, σ1, h16])
  set σ4 := update (update σ3 16 []) 8 ((tpuv_u s₂).reverse ++ σ3 8)
  have g5 := exec_move (a := 6) (b := 5) (by decide) (tpuv_u b) σ4
    (by simp [σ4, σ3, σ2, σ1, h6])
  set σ5 := update (update σ4 6 []) 5 ((tpuv_u b).reverse ++ σ4 5)
  have g6 := srv_ex_ru (a := 0) (b := 16) (by decide) Y₂ σ5 (by simp [σ5, σ4, σ3, σ2, σ1])
  set σ6 := update (update σ5 0 Y₃) 16 (tpuv_u s₃ ++ σ5 16)
  have g7 := fsv_ex_S (p := 18) (N := N) (by decide) (σ := σ6) (P := P₂) (s := s₂) (t := b)
    (b := s₃) hs₂ hb hs₃ hP₂ hl₂ (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h18])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, tpuv_u_rev])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, tpuv_u_rev])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h9])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h10]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h11])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h12]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h13])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h14]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h15])
  by_cases k2 : fsv_ok1 s₂ b s₃ P₂ = true
  swap
  · rw [if_neg k2] at g7
    rw [k1, Bool.eq_false_iff.2 k2]
    refine (g1.seq_norm (g2.seq_norm (g3.seq_norm ((ExecLe.of g4).seq_norm
      ((ExecLe.of g5).seq_norm (g6.seq_norm (ExecLe.seq_halt g7))))))).cast (by simp) ?_
    simp only [fsv_TC, tpuv_u_length]; omega
  rw [if_pos k2] at g7
  set σ7 := update (update (update σ6 18 (srv_pe ((s₂, s₂ + b) :: P₂))) 5 []) 8 []
  have g8 := exec_move (a := 16) (b := 8) (by decide) (tpuv_u s₃) σ7
    (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h16])
  set σ8 := update (update σ7 16 []) 8 ((tpuv_u s₃).reverse ++ σ7 8)
  have g9 := exec_move (a := 7) (b := 5) (by decide) (tpuv_u c) σ8
    (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h7])
  set σ9 := update (update σ8 7 []) 5 ((tpuv_u c).reverse ++ σ8 5)
  have g10 := exec_copyVia (a := 17) (b := 16) (t := 15) (by decide) (by decide) (by decide) σ9
    (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h15])
  set σ10 := update σ9 16 (σ9 17 ++ σ9 16)
  have g11 := fsv_ex_S (p := 19) (N := N) (by decide) (σ := σ10) (P := P₃) (s := s₃) (t := c)
    (b := D) hs₃ hc hD hP₃ hl₃ (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h19])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, tpuv_u_rev])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, tpuv_u_rev])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h17])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h9])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h10])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h11])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h12])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h13])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h14])
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h15])
  have l10 : (σ9 17).length = D := by
    simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h17, tpuv_u_length]
  by_cases k3 : fsv_ok1 s₃ c D P₃ = true
  swap
  · rw [if_neg k3] at g11
    rw [k1, k2, Bool.eq_false_iff.2 k3]
    refine (g1.seq_norm (g2.seq_norm (g3.seq_norm ((ExecLe.of g4).seq_norm
      ((ExecLe.of g5).seq_norm (g6.seq_norm (g7.seq_norm ((ExecLe.of g8).seq_norm
      ((ExecLe.of g9).seq_norm ((ExecLe.of g10).seq_norm
        (ExecLe.seq_halt g11))))))))))).cast (by simp) ?_
    simp only [fsv_TC, tpuv_u_length, l10]; omega
  rw [if_pos k3] at g11
  set σ11 := update (update (update σ10 19 (srv_pe ((s₃, s₃ + c) :: P₃))) 5 []) 8 []
  have g12 := exec_drain 16 (tpuv_u D) σ11
    (by simp [σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h17, h16])
  rw [k1, k2, k3]
  refine (g1.seq_norm (g2.seq_norm (g3.seq_norm ((ExecLe.of g4).seq_norm
    ((ExecLe.of g5).seq_norm (g6.seq_norm (g7.seq_norm ((ExecLe.of g8).seq_norm
    ((ExecLe.of g9).seq_norm ((ExecLe.of g10).seq_norm
      (g11.seq_norm (ExecLe.of g12)))))))))))).cast ?_ ?_
  · simp only [Bool.and_self, if_true]
    congr 1
    funext j
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
      simp [σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h8, h9, h10, h11, h12, h13, h14, h15,
        h16]
  · simp only [fsv_TC, tpuv_u_length, l10]; omega

end Pnp.Karp.FlowShop
