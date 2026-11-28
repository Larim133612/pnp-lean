import Pnp.Karp.FlowShopVerA
import Pnp.Karp.JobShop

/-!
# Unary two-processor JOB-SHOP ∈ NP: the verifier program, part 1 (semantics, one task)

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [Dv]`, task `t` = rows `3 t`, `3 t + 1`, `3 t + 2`: length, processor flag,
continuation flag, see `Pnp/Karp/JobShop.lean`) and a certificate `y : List Bool`: per task its
start time `s` in unary, closed by a `false` (`srv_rdU`).

`jsv_go` checks per task: if it continues the previous task then the end `e` of the previous
task is `≤ s`; the task `(s, s + ℓ)` ends by `D` and is disjoint from the earlier tasks on its
processor (lists `P₁`, `P₂`, chosen by `jP`).

Stacks: `0` certificate, `3` rows, `4`, `18` the interval lists, `5`, `6`, `7` the three rows,
`8` the start time, `16` the bound `D`, `17` `D`, `20` the end of the previous task, `9`–`15`
temporaries (as in `srv_iL`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.JobShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.FlowShop

/-! ## Semantics -/

/-- The list of the processor with flag `f` (`0`: processor `1`, otherwise processor `2`). -/
def jP (P₁ P₂ : List (ℕ × ℕ)) (f : ℕ) : List (ℕ × ℕ) := if f = 0 then P₁ else P₂

/-- What the main loop computes (deadline `D`, end `e` of the previous task, intervals
`P₁, P₂`). -/
def jsv_go (D : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (List SatSym) → Str → Bool
  | _, _, _, [], _ => true
  | _, _, _, [_], _ => false
  | _, _, _, [_, _], _ => false
  | e, P₁, P₂, a :: b :: c :: rs, Y =>
    (decide (c.length = 0) || decide (e ≤ (srv_rdU Y).1)) &&
    fsv_ok1 (srv_rdU Y).1 a.length D (jP P₁ P₂ b.length) &&
    jsv_go D ((srv_rdU Y).1 + a.length)
      (jP (((srv_rdU Y).1, (srv_rdU Y).1 + a.length) :: P₁) P₁ b.length)
      (jP P₂ (((srv_rdU Y).1, (srv_rdU Y).1 + a.length) :: P₂) b.length) rs (srv_rdU Y).2

/-- The answer of the verifier on `(w, y)`. -/
def jsv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | Dv :: rr => jsv_go Dv.length 0 [] [] rr.reverse y
  | _ => false

/-! ## The chain test -/

def jsv_chT : Cmd := .seq (copyVia 20 12 15) (.seq (copyVia 8 13 15) (srv_tst 12 13))

theorem jsv_ex_chT {σ : ℕ → Str} {e s : ℕ} (h20 : σ 20 = tpuv_u e) (h8 : σ 8 = tpuv_u s)
    (h12 : σ 12 = []) (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) :
    ExecLe jsv_chT σ (if decide (e ≤ s) then .norm σ else .halt false) (10 * (e + s) + 14) := by
  have h1 := exec_copyVia (a := 20) (b := 12) (t := 15) (by decide) (by decide) (by decide) σ h15
  set σ1 := update σ 12 (σ 20 ++ σ 12)
  have h2 := exec_copyVia (a := 8) (b := 13) (t := 15) (by decide) (by decide) (by decide) σ1
    (by simp [σ1, h15])
  set σ2 := update σ1 13 (σ1 8 ++ σ1 13)
  have h3 := srv_ex_tst (a := 12) (b := 13) (x := e) (y := s) (σ := σ2) (by decide) (by decide)
    (by decide) (by simp [σ2, σ1, h20, h12]) (by simp [σ2, σ1, h8, h13])
    (by simp [σ2, σ1, h14])
  refine ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm h3)).cast ?_ ?_
  · by_cases h : e ≤ s
    · simp only [h, decide_true, if_true]
      congr 1; funext j; simp only [σ2, σ1, update_apply]; split_ifs <;> simp_all
    · simp [h]
  · simp [σ1, h20, h8, tpuv_u_length]; omega

def jsv_ch : Cmd := .seq (.pop 7 .skip jsv_chT jsv_chT) (drain 7)

theorem jsv_ex_ch {σ : ℕ → Str} {c e s : ℕ} (h7 : σ 7 = tpuv_u c) (h20 : σ 20 = tpuv_u e)
    (h8 : σ 8 = tpuv_u s)
    (h12 : σ 12 = []) (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) :
    ExecLe jsv_ch σ (if (decide (c = 0) || decide (e ≤ s)) then .norm (update σ 7 [])
      else .halt false) (10 * (e + s) + 2 * c + 30) := by
  rcases c with _ | c
  · have h7' : σ 7 = [] := by simpa [tpuv_u] using h7
    have hd := exec_drain 7 [] σ h7'
    refine ((ExecLe.pop_nil h7' (ExecLe.skip σ)).seq_norm (ExecLe.of hd)).cast (by simp) ?_
    simp
  · have h7' : σ 7 = true :: tpuv_u c := by simp [h7, tpuv_u, List.replicate_succ]
    have h1 := jsv_ex_chT (σ := update σ 7 (tpuv_u c)) (e := e) (s := s) (by simp [h20])
      (by simp [h8]) (by simp [h12]) (by simp [h13]) (by simp [h14]) (by simp [h15])
    have hp : ExecLe (.pop 7 .skip jsv_chT jsv_chT) σ
        (if decide (e ≤ s) then .norm (update σ 7 (tpuv_u c)) else .halt false)
        (10 * (e + s) + 14 + 1) := ExecLe.pop_same h7' h1
    have hx := srv_sq hp (fun _ => ExecLe.of (exec_drain 7 (tpuv_u c) _ (by simp)))
    refine hx.cast (by simp) ?_
    simp [tpuv_u_length]; omega

/-! ## The end of the task -/

def jsv_en : Cmd := .seq (drain 20) (.seq (copyVia 8 20 15) (copyVia 5 20 15))

theorem jsv_ex_en {σ : ℕ → Str} {e s a : ℕ} (h20 : σ 20 = tpuv_u e) (h8 : σ 8 = tpuv_u s)
    (h5 : σ 5 = tpuv_u a) (h15 : σ 15 = []) :
    ExecLe jsv_en σ (.norm (update σ 20 (tpuv_u (s + a)))) (2 * e + 5 * s + 5 * a + 10) := by
  have h1 := exec_drain 20 _ σ h20
  set σ1 := update σ 20 []
  have h2 := exec_copyVia (a := 8) (b := 20) (t := 15) (by decide) (by decide) (by decide) σ1
    (by simp [σ1, h15])
  set σ2 := update σ1 20 (σ1 8 ++ σ1 20)
  have h3 := exec_copyVia (a := 5) (b := 20) (t := 15) (by decide) (by decide) (by decide) σ2
    (by simp [σ2, σ1, h15])
  refine ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm (ExecLe.of h3))).cast ?_ ?_
  · congr 1; funext j
    simp only [σ2, σ1, update_apply]
    split_ifs <;> simp_all [tpuv_u_add, Nat.add_comm]
  · simp [σ2, σ1, h8, h5, tpuv_u_length]; omega

/-! ## The processor test -/

def jsv_M : Cmd := .seq (copyVia 17 16 15)
  (.seq (.pop 6 (fsv_S 4) (fsv_S 18) (fsv_S 18)) (.seq (drain 6) (drain 16)))

theorem jsv_ex_M {N : ℕ} {σ : ℕ → Str} {P₁ P₂ : List (ℕ × ℕ)} {s a b D : ℕ}
    (hs : s ≤ N) (ha : a ≤ N) (hD : D ≤ N)
    (hP₁ : ∀ q ∈ P₁, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) (hP₂ : ∀ q ∈ P₂, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N)
    (hl₁ : P₁.length ≤ N) (hl₂ : P₂.length ≤ N) (hbN : b ≤ N)
    (h4 : σ 4 = srv_pe P₁) (h18 : σ 18 = srv_pe P₂)
    (h5 : σ 5 = tpuv_u a) (h6 : σ 6 = tpuv_u b) (h8 : σ 8 = tpuv_u s) (h17 : σ 17 = tpuv_u D)
    (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = []) (h12 : σ 12 = []) (h13 : σ 13 = [])
    (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = []) :
    ExecLe jsv_M σ (if fsv_ok1 s a D (jP P₁ P₂ b) then
      .norm (update (update (update (update (update (update σ
        4 (srv_pe (jP ((s, s + a) :: P₁) P₁ b)))
        18 (srv_pe (jP P₂ ((s, s + a) :: P₂) b))) 5 []) 8 []) 6 []) 16 [])
      else .halt false) (fsv_TS N + 10 * N + 20) := by
  have h1 := exec_copyVia (a := 17) (b := 16) (t := 15) (by decide) (by decide) (by decide) σ h15
  set σ1 := update σ 16 (σ 17 ++ σ 16)
  have l1 : σ1 16 = tpuv_u D := by simp [σ1, h17, h16]
  rcases b with _ | b
  · have h6' : σ1 6 = [] := by simp [σ1, h6, tpuv_u]
    have g := fsv_ex_S (p := 4) (N := N) (by decide) (σ := σ1) (P := P₁) (s := s) (t := a)
      (b := D) hs ha hD hP₁ hl₁ (by simp [σ1, h4]) (by simp [σ1, h5]) (by simp [σ1, h8]) l1
      (by simp [σ1, h9]) (by simp [σ1, h10]) (by simp [σ1, h11]) (by simp [σ1, h12])
      (by simp [σ1, h13]) (by simp [σ1, h14]) (by simp [σ1, h15])
    have hp := ExecLe.pop_nil (cf := fsv_S 18) (ct := fsv_S 18) h6' g
    have hx := srv_sq hp (fun _ => (ExecLe.of (exec_drain 6 [] _ (by simp [σ1, h6, tpuv_u]))).seq_norm
      (ExecLe.of (exec_drain 16 (tpuv_u D) _ (by simp [σ1, h17, h16]))))
    refine ((ExecLe.of h1).seq_norm hx).cast ?_ ?_
    · simp only [jP, if_true]
      by_cases hk : fsv_ok1 s a D P₁ = true
      · simp only [hk, if_true]
        congr 1; funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ1, h4, h18, h16, h6, tpuv_u]
      · simp [hk]
    · simp [σ1, h17, tpuv_u_length]; omega
  · have h6' : σ1 6 = true :: tpuv_u b := by simp [σ1, h6, tpuv_u, List.replicate_succ]
    set σ2 := update σ1 6 (tpuv_u b)
    have g := fsv_ex_S (p := 18) (N := N) (by decide) (σ := σ2) (P := P₂) (s := s) (t := a)
      (b := D) hs ha hD hP₂ hl₂ (by simp [σ2, σ1, h18]) (by simp [σ2, σ1, h5])
      (by simp [σ2, σ1, h8]) (by simp [σ2, l1])
      (by simp [σ2, σ1, h9]) (by simp [σ2, σ1, h10]) (by simp [σ2, σ1, h11])
      (by simp [σ2, σ1, h12]) (by simp [σ2, σ1, h13]) (by simp [σ2, σ1, h14])
      (by simp [σ2, σ1, h15])
    have hp := ExecLe.pop_same (cn := fsv_S 4) h6' g
    have hx := srv_sq hp (fun _ => (ExecLe.of (exec_drain 6 (tpuv_u b) _ (by simp [σ2]))).seq_norm
      (ExecLe.of (exec_drain 16 (tpuv_u D) _ (by simp [σ2, σ1, h17, h16]))))
    refine ((ExecLe.of h1).seq_norm hx).cast ?_ ?_
    · simp only [jP, Nat.add_one_ne_zero, if_false]
      by_cases hk : fsv_ok1 s a D P₂ = true
      · simp only [hk, if_true]
        congr 1; funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ2, σ1, h4, h18, h16, h6, tpuv_u]
      · simp [hk]
    · simp [σ1, h17, tpuv_u_length]; omega

/-! ## One task -/

def jsv_C : Cmd := .seq (srv_ru 0 8) (.seq jsv_ch (.seq jsv_en jsv_M))

/-- The time bound of one task. -/
def jsv_TC (N : ℕ) : ℕ := fsv_TS N + 100 * N + 100

theorem jsv_ex_C {N : ℕ} {σ : ℕ → Str} {Y : Str} {P₁ P₂ : List (ℕ × ℕ)} {a b c D e : ℕ}
    (hY : Y.length ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hD : D ≤ N) (he : e ≤ 2 * N)
    (hP₁ : ∀ q ∈ P₁, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N) (hP₂ : ∀ q ∈ P₂, q.1 ≤ 2 * N ∧ q.2 ≤ 2 * N)
    (hl₁ : P₁.length ≤ N) (hl₂ : P₂.length ≤ N)
    (h0 : σ 0 = Y) (h4 : σ 4 = srv_pe P₁) (h18 : σ 18 = srv_pe P₂)
    (h5 : σ 5 = tpuv_u a) (h6 : σ 6 = tpuv_u b) (h7 : σ 7 = tpuv_u c) (h17 : σ 17 = tpuv_u D)
    (h20 : σ 20 = tpuv_u e)
    (h8 : σ 8 = []) (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = []) (h12 : σ 12 = [])
    (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = []) :
    ExecLe jsv_C σ (if ((decide (c = 0) || decide (e ≤ (srv_rdU Y).1)) &&
        fsv_ok1 (srv_rdU Y).1 a D (jP P₁ P₂ b)) then
      .norm (update (update (update (update (update (update (update σ
        0 (srv_rdU Y).2)
        20 (tpuv_u ((srv_rdU Y).1 + a)))
        4 (srv_pe (jP (((srv_rdU Y).1, (srv_rdU Y).1 + a) :: P₁) P₁ b)))
        18 (srv_pe (jP P₂ (((srv_rdU Y).1, (srv_rdU Y).1 + a) :: P₂) b)))
        5 []) 6 []) 7 [])
      else .halt false) (jsv_TC N) := by
  have r1 := srv_rdU_le Y
  set s := (srv_rdU Y).1
  set Y₁ := (srv_rdU Y).2
  have hs : s ≤ N := by omega
  have g1 := srv_ex_ru (a := 0) (b := 8) (by decide) Y σ h0
  set σ1 := update (update σ 0 Y₁) 8 (tpuv_u s ++ σ 8)
  have g2 := jsv_ex_ch (σ := σ1) (c := c) (e := e) (s := s) (by simp [σ1, h7])
    (by simp [σ1, h20]) (by simp [σ1, h8]) (by simp [σ1, h12]) (by simp [σ1, h13])
    (by simp [σ1, h14]) (by simp [σ1, h15])
  have g3 := jsv_ex_en (σ := update σ1 7 []) (e := e) (s := s) (a := a) (by simp [σ1, h20])
    (by simp [σ1, h8]) (by simp [σ1, h5]) (by simp [σ1, h15])
  set σ3 := update (update σ1 7 []) 20 (tpuv_u (s + a))
  have g4 := jsv_ex_M (N := N) (σ := σ3) (P₁ := P₁) (P₂ := P₂) (s := s) (a := a) (b := b)
    (D := D) hs ha hD hP₁ hP₂ hl₁ hl₂ hb
    (by simp [σ3, σ1, h4]) (by simp [σ3, σ1, h18]) (by simp [σ3, σ1, h5])
    (by simp [σ3, σ1, h6]) (by simp [σ3, σ1, h8]) (by simp [σ3, σ1, h17])
    (by simp [σ3, σ1, h9]) (by simp [σ3, σ1, h10]) (by simp [σ3, σ1, h11])
    (by simp [σ3, σ1, h12]) (by simp [σ3, σ1, h13]) (by simp [σ3, σ1, h14])
    (by simp [σ3, σ1, h15]) (by simp [σ3, σ1, h16])
  have hx := g1.seq_norm (srv_sq g2 (fun _ => g3.seq_norm g4))
  refine hx.cast ?_ ?_
  · by_cases k1 : (decide (c = 0) || decide (e ≤ s)) = true
    · by_cases k2 : fsv_ok1 s a D (jP P₁ P₂ b) = true
      · rw [if_pos k1, if_pos k2, if_pos (by rw [k1, k2]; rfl)]
        congr 1; funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ3, σ1, h8, h16]
      · rw [if_pos k1, if_neg k2, if_neg (by rw [Bool.eq_false_iff.2 k2]; simp)]
    · rw [if_neg k1, if_neg (by rw [Bool.eq_false_iff.2 k1]; simp)]
  · simp only [jsv_TC]; nlinarith

end Pnp.Karp.JobShop
