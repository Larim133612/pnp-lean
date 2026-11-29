import Pnp.Karp.MTsp
import Pnp.Karp.TspNP

/-!
# TRAVELING SALESMAN with the triangle inequality ∈ NP: the triangle check

A deterministic triple loop over the cities, in the stack layout `hv_HS` of the HAMILTONIAN
CYCLE verifier, run after the rows of the matrix have been counted (`N = 1^n`).  A city `u` is
represented by the one-hot flag list `mtv_oh u = 0^u 1`.  The unary distance `ud M u v` is the
length of the chunk extracted by the TSP chunk scan `tv_scanCore` with row flags `oh u` and
column flags `oh v`.

* `mtv_forC c f B`: run `B` for `b = 0, …, n - 1` with `oh b` on stack `f` (counter on `c`);
* `mtv_step`: with `u, v, x` on `X, Y, Z`, halt `false` unless `ud u x ≤ ud u v + ud v x`
  (lengths of the extracted codes, compared by `mtv_cmpL`);
* `mtv_eqL`: skip the inner loop when `u = x` (equal flag lengths);
* `mtv_tri = forC 5 6 (forC 9 8 (… forC 11 7 mtv_step))`, `mtv_ex_tri`, `mtv_triB_iff`.
-/

namespace Pnp.Karp.MTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Tsp

/-! ## One-hot flags -/

/-- The one-hot flag list of `a`. -/
def mtv_oh (a : ℕ) : Str := List.replicate a false ++ [true]

theorem mtv_oh_getD : ∀ (a j : ℕ), (mtv_oh a).getD j false = decide (j = a)
  | 0, 0 => rfl
  | 0, j + 1 => by simp [mtv_oh]
  | a + 1, 0 => by simp [mtv_oh, List.replicate_succ]
  | a + 1, j + 1 => by
    rw [show mtv_oh (a + 1) = false :: mtv_oh a from rfl, List.getD_cons_succ, mtv_oh_getD a j]
    simp

@[simp] theorem mtv_length_oh (a : ℕ) : (mtv_oh a).length = a + 1 := by simp [mtv_oh]

theorem mtv_oh_succ (a : ℕ) : false :: mtv_oh a = mtv_oh (a + 1) := rfl

/-! ## A generic loop over the cities -/

def mtv_forL (c f : ℕ) (B : Cmd) : Cmd :=
  .loop (.pop c .brk (.seq B (.push f false)) (.seq B (.push f false)))

/-- The loop with initialization (`f := oh 0`, `c := N`) and cleanup (`f := []`). -/
def mtv_forC (c f : ℕ) (B : Cmd) : Cmd :=
  .seq (.push f true) (.seq (copyVia 4 c 10) (.seq (mtv_forL c f B) (drain f)))

theorem mtv_upd (τ : ℕ → Str) (c f : ℕ) (hcf : c ≠ f) (X Y K : Str) :
    update (update (update τ f X) c K) f Y = update (update τ f Y) c K := by
  funext j; simp only [update_apply]; split_ifs <;> simp_all

theorem mtv_ex_forL (c f : ℕ) (hcf : c ≠ f) (B : Cmd) (τ : ℕ → Str) (P : ℕ → Bool) (Tb Nb : ℕ)
    (hB : ∀ b k, b < Nb → ExecLe B (update (update τ f (mtv_oh b)) c (List.replicate k true))
      (if P b then .norm (update (update τ f (mtv_oh b)) c (List.replicate k true))
        else .halt false) Tb) :
    ∀ k b, b + k ≤ Nb → ExecLe (mtv_forL c f B)
      (update (update τ f (mtv_oh b)) c (List.replicate k true))
      (if (List.range k).all (fun i => P (b + i)) then
        .norm (update (update τ f (mtv_oh (b + k))) c []) else .halt false) (k * (Tb + 2) + 2)
  | 0, b, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast ?_ (by omega)
    simp
  | k + 1, b, hk => by
    have hc : update (update τ f (mtv_oh b)) c (List.replicate (k + 1) true) c =
        true :: List.replicate k true := by simp [List.replicate_succ]
    have hu : update (update (update τ f (mtv_oh b)) c (List.replicate (k + 1) true)) c
        (List.replicate k true) = update (update τ f (mtv_oh b)) c (List.replicate k true) := by
      simp
    have hb := hB b k (by omega)
    have ih := mtv_ex_forL c f hcf B τ P Tb Nb hB k (b + 1) (by omega)
    have hall : (List.range (k + 1)).all (fun i => P (b + i)) =
        (P b && (List.range k).all (fun i => P (b + 1 + i))) := by
      rw [List.range_succ_eq_map]
      simp only [List.all_cons, List.all_map, Nat.add_zero]
      congr 1
      refine List.all_congr rfl (fun i => ?_)
      simp only [comp_apply]; congr 1; omega
    rw [hall]
    cases hP : P b
    · rw [hP] at hb
      simp only [Bool.false_and, Bool.false_eq_true, if_false]
      refine (ExecLe.loop_halt (ExecLe.pop_same hc (by
        rw [hu]; exact ExecLe.seq_halt hb))).cast rfl (by nlinarith)
    · rw [hP, if_pos rfl] at hb
      simp only [Bool.true_and]
      have hp := ExecLe.push f false (update (update τ f (mtv_oh b)) c (List.replicate k true))
      have e : update (update (update τ f (mtv_oh b)) c (List.replicate k true)) f
          (false :: update (update τ f (mtv_oh b)) c (List.replicate k true) f) =
          update (update τ f (mtv_oh (b + 1))) c (List.replicate k true) := by
        rw [update_of_ne (Ne.symm hcf), update_self, mtv_oh_succ, mtv_upd τ c f hcf]
      rw [e] at hp
      rw [show b + (k + 1) = b + 1 + k by omega]
      refine (ExecLe.loop_norm (ExecLe.pop_same hc (by rw [hu]; exact hb.seq_norm hp)) ih).cast
        rfl (by rw [Nat.succ_mul]; omega)

theorem mtv_ex_forC (c f : ℕ) (hcf : c ≠ f) (hc4 : c ≠ 4) (hc10 : c ≠ 10) (hf4 : f ≠ 4)
    (hf10 : f ≠ 10) (B : Cmd) (σ : ℕ → Str) (P : ℕ → Bool) (Tb n : ℕ)
    (hN : σ 4 = List.replicate n true) (hT : σ 10 = []) (hf : σ f = []) (hc : σ c = [])
    (hB : ∀ b k, b < n → ExecLe B (update (update σ f (mtv_oh b)) c (List.replicate k true))
      (if P b then .norm (update (update σ f (mtv_oh b)) c (List.replicate k true))
        else .halt false) Tb) :
    ExecLe (mtv_forC c f B) σ (if (List.range n).all P then .norm σ else .halt false)
      (n * (Tb + 2) + 7 * n + 12) := by
  have h1 := ExecLe.push f true σ
  rw [hf, show [true] = mtv_oh 0 from rfl] at h1
  have h2 := hv_ex_copy (a := 4) (b := c) (Ne.symm hc4) (by decide) hc10
    (update σ f (mtv_oh 0)) (by rw [update_of_ne (Ne.symm hf10), hT])
  rw [update_of_ne (Ne.symm hf4), update_of_ne hcf, hN, hc, List.append_nil] at h2
  have h3 := mtv_ex_forL c f hcf B σ P Tb n hB n 0 (by omega)
  simp only [Nat.zero_add] at h3
  have e : update (update (update σ f (mtv_oh n)) c []) f [] = σ := by
    funext j; simp only [update_apply]; split_ifs <;> simp_all
  cases hP : (List.range n).all P
  · rw [hP] at h3
    simp only [Bool.false_eq_true, if_false] at h3 ⊢
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl (by simp; nlinarith)
  · rw [hP, if_pos rfl] at h3
    have h4 := hv_ex_drain f (update (update σ f (mtv_oh n)) c [])
    rw [e, update_of_ne (Ne.symm hcf), update_self, mtv_length_oh] at h4
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
    simp only [List.length_replicate]; omega

/-! ## Extracting one distance -/

/-- Push the codes of the chunk at (row flags on `a`, column flags on `b`) onto `XC`. -/
def mtv_ext (a b : ℕ) : Cmd := .seq (copyVia a 15 10) (.seq (copyVia b 16 10) tv_scanCore)

/-- Cost bound of one extraction. -/
def mtv_Te (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  5 * Lm + 21 * Nb + hv_Tsc Nb rows + 40

theorem mtv_ex_ext (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (a b : ℕ) (ha : a = 6 ∨ a = 7 ∨ a = 8) (hb : b = 6 ∨ b = 7 ∨ b = 8) (u v : ℕ)
    (s : hv_HS) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = []) (hG : s.G = [])
    (hT : s.T = []) (hRF : s.RF = []) (hCT : s.CT = []) (hu : s.st a = mtv_oh u)
    (hv : s.st b = mtv_oh v) (hun : u < Nb) (hvn : v < Nb) :
    ExecLe (mtv_ext a b) s.st
      (.norm {s with XC := ((wchunk (rows.getD u []) v).flatMap ic).reverse ++ s.XC}.st)
      (mtv_Te Nb rows s.M.length) := by
  have h1 := hv_ex_copy (a := a) (b := 15) (by omega) (by omega) (by decide) s.st (by simpa)
  rw [hv_u15, hu, hv_st15] at h1
  have e1 : ({s with RF := mtv_oh u ++ s.RF} : hv_HS) = {s with RF := mtv_oh u} := by
    rw [hRF, List.append_nil]
  rw [e1] at h1
  have hb' : ({s with RF := mtv_oh u} : hv_HS).st b = mtv_oh v := by
    rw [← hv]; rcases hb with rfl | rfl | rfl <;> rfl
  have h2 := hv_ex_copy (a := b) (b := 16) (by omega) (by omega) (by decide)
    {s with RF := mtv_oh u}.st (by simpa)
  rw [hv_u16, hb', hv_st16] at h2
  have e2 : ({s with RF := mtv_oh u, CT := mtv_oh v ++ s.CT} : hv_HS) =
      {s with RF := mtv_oh u, CT := mtv_oh v} := by
    rw [hCT, List.append_nil]
  rw [e2] at h2
  have h3 := tv_ex_scanCore rows Nb {s with RF := mtv_oh u, CT := mtv_oh v} hsep hM hQ hCC hG hT
    (by simp; omega)
  simp only at h3
  rw [tv_goE_hot _ v (mtv_oh_getD v) rows _ u (mtv_oh_getD u)] at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [mtv_Te, mtv_length_oh]; omega

/-! ## Comparing the distances -/

def mtv_cmpL : Cmd :=
  .loop (.pop 2 .brk (.pop 12 (.halt false) .skip .skip) (.pop 12 (.halt false) .skip .skip))

theorem mtv_ex_cmpL : ∀ (A X : Str) (s : hv_HS), s.P = A → s.XC = X →
    ExecLe mtv_cmpL s.st (if A.length ≤ X.length then .norm {s with P := [], XC := X.drop A.length}.st
      else .halt false) (3 * A.length + 3)
  | [], X, s, hA, hX => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hA) (ExecLe.brk _))).cast ?_ (by simp)
    simp only [List.length_nil, Nat.zero_le, if_true, List.drop_zero]
    congr 1; cases s; simp_all
  | a :: A, [], s, hA, hX => by
    have h : ExecLe (.pop 12 (.halt false) .skip .skip) {s with P := A}.st (.halt false) 2 :=
      (ExecLe.pop_nil (by simpa using hX) (ExecLe.halt false _)).cast rfl (by omega)
    have h' := ExecLe.loop_halt (ExecLe.pop_same (cn := .brk) (b := a) (s := A) (k := 2)
      (σ := s.st) (by simpa using hA) (by rw [hv_u2]; exact h))
    exact h'.cast (by simp) (by simp)
  | a :: A, x :: X, s, hA, hX => by
    have ih := mtv_ex_cmpL A X {s with P := A, XC := X} rfl rfl
    have hbody : ExecLe (.pop 2 .brk (.pop 12 (.halt false) .skip .skip)
        (.pop 12 (.halt false) .skip .skip)) s.st (.norm {s with P := A, XC := X}.st) 3 := by
      refine ExecLe.pop_same (b := a) (s := A) (by simpa using hA) ?_
      rw [hv_u2]
      exact (ExecLe.pop_same (b := x) (s := X) (by simpa using hX)
        (by rw [hv_u12]; exact ExecLe.skip _)).cast
        rfl le_rfl
    refine (ExecLe.loop_norm hbody ih).cast ?_ (by simp; omega)
    simp only [List.length_cons, Nat.add_le_add_iff_right, List.drop_succ_cons]


def mtv_cmp : Cmd := .seq mtv_cmpL (drain 12)

/-! ## The inner step -/

/-- The triangle inequality for `u → v → x`. -/
def mtv_ok (rows : List (List SatSym)) (u v x : ℕ) : Bool :=
  decide (ud rows u x ≤ ud rows u v + ud rows v x)

def mtv_step : Cmd :=
  .seq (mtv_ext 6 8) (.seq (move 12 2) (.seq (mtv_ext 6 7) (.seq (mtv_ext 7 8) mtv_cmp)))

/-- Cost bound of the step. -/
def mtv_Ts (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ := 3 * mtv_Te Nb rows Lm + 30 * Lm + 20

/-- The empty work stacks of the triangle check. -/
structure mtv_Emp (rows : List (List SatSym)) (s : hv_HS) : Prop where
  hM : s.M = enc rows
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hT : s.T = []
  hRF : s.RF = []
  hCT : s.CT = []
  hXC : s.XC = []
  hP : s.P = []

theorem mtv_length_wchunk (rows : List (List SatSym)) (u v : ℕ) :
    (wchunk (rows.getD u []) v).length ≤ (enc rows).length := by
  rw [← tv_goE_hot _ v (mtv_oh_getD v) rows _ u (mtv_oh_getD u)]
  exact tv_length_goE_enc _ _ _

theorem mtv_ex_step (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : mtv_Emp rows s) (u v x : ℕ) (hX : s.X = mtv_oh u) (hY : s.Y = mtv_oh v)
    (hZ : s.Z = mtv_oh x) (hu : u < Nb) (hv : v < Nb) (hx : x < Nb) :
    ExecLe mtv_step s.st (if mtv_ok rows u v x then .norm s.st else .halt false)
      (mtv_Ts Nb rows s.M.length) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hRF, hCT, hXC, hP⟩ := he
  set c1 := (wchunk (rows.getD u []) x).flatMap ic
  set c2 := (wchunk (rows.getD u []) v).flatMap ic
  set c3 := (wchunk (rows.getD v []) x).flatMap ic
  have h1 := mtv_ex_ext rows Nb hsep 6 8 (by omega) (by omega) u x s hM hQ hCC hG hT hRF hCT
    hX hZ hu hx
  rw [hXC, List.append_nil] at h1
  have h2 := exec_move (a := 12) (b := 2) (by decide) _ {s with XC := c1.reverse}.st rfl
  simp only [hv_u12, hv_u2, hv_st12, hv_st2, List.reverse_reverse] at h2
  have e2 : ({s with XC := [], P := c1 ++ s.P} : hv_HS) = {s with XC := [], P := c1} := by
    rw [hP, List.append_nil]
  rw [e2] at h2
  have h3 := mtv_ex_ext rows Nb hsep 6 7 (by omega) (by omega) u v {s with XC := [], P := c1}
    hM hQ hCC hG hT hRF hCT hX hY hu hv
  simp only [List.append_nil] at h3
  have h4 := mtv_ex_ext rows Nb hsep 7 8 (by omega) (by omega) v x
    {s with XC := c2.reverse, P := c1} hM hQ hCC hG hT hRF hCT hY hZ hv hx
  simp only at h4
  have h5 := mtv_ex_cmpL c1 (c3.reverse ++ c2.reverse) {s with XC := c3.reverse ++ c2.reverse, P := c1}
    rfl rfl
  have l1 : c1.length = 2 * ud rows u x := length_flatMap_ic _
  have l2 : c2.length = 2 * ud rows u v := length_flatMap_ic _
  have l3 : c3.length = 2 * ud rows v x := length_flatMap_ic _
  have b1 := mtv_length_wchunk rows u x
  have b2 := mtv_length_wchunk rows u v
  have b3 := mtv_length_wchunk rows v x
  simp only [ud] at l1 l2 l3
  rw [← hM] at b1 b2 b3
  simp only [List.length_append, List.length_reverse] at h5
  unfold mtv_ok
  by_cases hok : ud rows u x ≤ ud rows u v + ud rows v x
  · rw [if_pos (by simp only [ud] at hok; omega)] at h5
    have h6 := hv_ex_drain 12 {s with XC := (c3.reverse ++ c2.reverse).drop c1.length, P := []}.st
    simp only [hv_u12, hv_st12] at h6
    rw [if_pos (by simpa using hok)]
    refine (h1.seq_norm ((ExecLe.of h2).seq_norm (h3.seq_norm (h4.seq_norm
      (h5.seq_norm h6))))).cast ?_ ?_
    · congr 1; cases s; simp_all
    · simp only [mtv_Ts, List.length_drop, List.length_append, List.length_reverse]; omega
  · rw [if_neg (by simp only [ud] at hok; omega)] at h5
    rw [if_neg (by simpa using hok)]
    exact (h1.seq_norm ((ExecLe.of h2).seq_norm (h3.seq_norm (h4.seq_norm
      (ExecLe.seq_halt h5))))).cast rfl (by simp only [mtv_Ts, List.length_reverse]; omega)

/-! ## The inner loop (over `v`) -/

def mtv_inner : Cmd := mtv_forC 11 7 mtv_step

def mtv_Tin (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  n * (mtv_Ts n rows Lm + 2) + 7 * n + 12

theorem mtv_ex_inner (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : mtv_Emp rows s) (u x : ℕ) (hX : s.X = mtv_oh u) (hZ : s.Z = mtv_oh x)
    (hY : s.Y = []) (hK : s.K = []) (hN : s.N = List.replicate n true) (hu : u < n)
    (hx : x < n) :
    ExecLe mtv_inner s.st
      (if (List.range n).all (fun b => mtv_ok rows u b x) then .norm s.st else .halt false)
      (mtv_Tin n rows s.M.length) := by
  refine mtv_ex_forC 11 7 (by decide) (by decide) (by decide) (by decide) (by decide) _ s.st _ _ n
    (by simpa using hN) (by simpa using he.hT) (by simpa using hY) (by simpa using hK)
    (fun b k hb => ?_)
  rw [hv_u7, hv_u11]
  have := mtv_ex_step rows n hsep {s with Y := mtv_oh b, K := List.replicate k true}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u b x hX rfl hZ hu hb hx
  exact this

/-! ## Skipping `u = x` -/

def mtv_D (k : ℕ) : Cmd := .seq (drain k) (.seq mtv_inner .brk)

def mtv_eqB : Cmd :=
  .pop 13 (.pop 7 .brk (mtv_D 7) (mtv_D 7)) (.pop 7 (mtv_D 13) .skip .skip)
    (.pop 7 (mtv_D 13) .skip .skip)

def mtv_eqL : Cmd := .loop mtv_eqB

/-- Run `mtv_D k` as the last body of a loop. -/
theorem mtv_ex_Dl {c : Cmd} (σ0 : ℕ → Str) (k : ℕ) (s t : hv_HS) (q : Bool) (Tin : ℕ)
    (hst : update s.st k [] = t.st)
    (hin : ExecLe mtv_inner t.st (if q then .norm t.st else .halt false) Tin)
    (wrap : ∀ (r : Res) (T : ℕ), ExecLe (mtv_D k) s.st r T → ExecLe c σ0 r (T + 2)) :
    ExecLe (.loop c) σ0 (if q then .norm t.st else .halt false)
      (2 * (s.st k).length + Tin + 5) := by
  have h1 := hv_ex_drain k s.st
  rw [hst] at h1
  cases q
  · exact (ExecLe.loop_halt (wrap _ _ (h1.seq_norm (ExecLe.seq_halt hin)))).cast rfl (by omega)
  · rw [if_pos rfl] at hin ⊢
    exact (ExecLe.loop_brk (wrap _ _ (h1.seq_norm (hin.seq_norm (ExecLe.brk _))))).cast rfl
      (by omega)

theorem mtv_ex_eqL (q : Bool) (Tin : ℕ) (t : hv_HS)
    (hin : ExecLe mtv_inner t.st (if q then .norm t.st else .halt false) Tin) :
    ∀ (L1 L2 : Str) (s : hv_HS), {s with F := [], Y := []} = t → s.F = L1 → s.Y = L2 →
    ExecLe mtv_eqL s.st (if decide (L1.length = L2.length) || q then .norm t.st else .halt false)
      (3 * L1.length + 2 * L2.length + Tin + 10)
  | [], [], s, hs, h1, h2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h1)
      (ExecLe.pop_nil (by simpa using h2) (ExecLe.brk _)))).cast ?_ (by omega)
    simp only [List.length_nil, decide_true, Bool.true_or, if_true]
    rw [← hs]; congr 1; cases s; simp_all
  | [], y :: L2, s, hs, h1, h2 => by
    have hD := mtv_ex_Dl (c := mtv_eqB) s.st 7 {s with Y := L2} t q Tin
      (by rw [hv_u7, ← hs]; congr 1; cases s; simp_all) hin
      (fun r T h => (ExecLe.pop_nil (k := 13) (by simpa using h1) (ExecLe.pop_same (k := 7) (b := y)
        (s := L2) (by simpa using h2) (by rw [hv_u7]; exact h))))
    exact hD.cast (by simp) (by simp; omega)
  | x :: L1, [], s, hs, h1, h2 => by
    have hD := mtv_ex_Dl (c := mtv_eqB) s.st 13 {s with F := L1} t q Tin
      (by rw [hv_u13, ← hs]; congr 1; cases s; simp_all) hin
      (fun r T h => (ExecLe.pop_same (k := 13) (b := x) (s := L1) (by simpa using h1)
        (by rw [hv_u13]; exact ExecLe.pop_nil (k := 7) (by simpa using h2) h)))
    exact hD.cast (by simp) (by simp; omega)
  | x :: L1, y :: L2, s, hs, h1, h2 => by
    have ih := mtv_ex_eqL q Tin t hin L1 L2 {s with F := L1, Y := L2}
      (by rw [← hs]) rfl rfl
    have hbody : ExecLe mtv_eqB s.st (.norm {s with F := L1, Y := L2}.st) 3 := by
      refine ExecLe.pop_same (b := x) (s := L1) (by simpa using h1) ?_
      rw [hv_u13]
      exact ExecLe.pop_same (b := y) (s := L2) (by simpa using h2)
        (by rw [hv_u7]; exact ExecLe.skip _)
    refine (ExecLe.loop_norm hbody ih).cast (by simp) (by simp; omega)

/-! ## The middle loop (over `x`) -/

def mtv_midB : Cmd := .seq (copyVia 6 13 10) (.seq (copyVia 8 7 10) mtv_eqL)

def mtv_TmB (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ := mtv_Tin n rows Lm + 15 * n + 30

theorem mtv_ex_midB (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : mtv_Emp rows s) (u x : ℕ) (hX : s.X = mtv_oh u) (hZ : s.Z = mtv_oh x)
    (hY : s.Y = []) (hK : s.K = []) (hF : s.F = []) (hN : s.N = List.replicate n true)
    (hu : u < n) (hx : x < n) :
    ExecLe mtv_midB s.st
      (if decide (u = x) || (List.range n).all (fun b => mtv_ok rows u b x) then .norm s.st
        else .halt false) (mtv_TmB n rows s.M.length) := by
  have h1 := hv_ex_copy (a := 6) (b := 13) (by decide) (by decide) (by decide) s.st
    (by simpa using he.hT)
  rw [hv_u13, hv_st6, hv_st13] at h1
  have e1 : ({s with F := s.X ++ s.F} : hv_HS) = {s with F := mtv_oh u} := by
    rw [hF, hX, List.append_nil]
  rw [e1] at h1
  have h2 := hv_ex_copy (a := 8) (b := 7) (by decide) (by decide) (by decide)
    {s with F := mtv_oh u}.st (by simpa using he.hT)
  rw [hv_u7, hv_st8, hv_st7] at h2
  have e2 : ({s with F := mtv_oh u, Y := s.Z ++ s.Y} : hv_HS) =
      {s with F := mtv_oh u, Y := mtv_oh x} := by
    rw [hY, hZ, List.append_nil]
  rw [e2] at h2
  have hin := mtv_ex_inner rows n hsep s he u x hX hZ hY hK hN hu hx
  have h3 := mtv_ex_eqL _ _ s hin (mtv_oh u) (mtv_oh x) {s with F := mtv_oh u, Y := mtv_oh x}
    (by cases s; simp_all) rfl rfl
  simp only [mtv_length_oh, Nat.add_right_cancel_iff] at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast rfl ?_
  simp only [mtv_TmB, mtv_length_oh, hZ, hX]; omega

def mtv_mid : Cmd := mtv_forC 9 8 mtv_midB

def mtv_Tmid (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  n * (mtv_TmB n rows Lm + 2) + 7 * n + 12

theorem mtv_ex_mid (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : mtv_Emp rows s) (u : ℕ) (hX : s.X = mtv_oh u) (hZ : s.Z = [])
    (hS : s.S = []) (hY : s.Y = []) (hK : s.K = []) (hF : s.F = [])
    (hN : s.N = List.replicate n true) (hu : u < n) :
    ExecLe mtv_mid s.st
      (if (List.range n).all (fun x => decide (u = x) ||
          (List.range n).all (fun b => mtv_ok rows u b x)) then .norm s.st else .halt false)
      (mtv_Tmid n rows s.M.length) := by
  refine mtv_ex_forC 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) _ s.st _ _ n
    (by simpa using hN) (by simpa using he.hT) (by simpa using hZ) (by simpa using hS)
    (fun x k hx => ?_)
  rw [hv_u8, hv_u9]
  exact mtv_ex_midB rows n hsep {s with Z := mtv_oh x, S := List.replicate k true}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u x hX rfl hY hK hF hN hu hx

/-! ## The outer loop (over `u`) -/

def mtv_tri : Cmd := mtv_forC 5 6 mtv_mid

def mtv_Ttri (n : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  n * (mtv_Tmid n rows Lm + 2) + 7 * n + 12

/-- What the triangle check computes. -/
def mtv_triB (rows : List (List SatSym)) (n : ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun x => decide (u = x) ||
    (List.range n).all fun b => mtv_ok rows u b x

theorem mtv_ex_tri (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : mtv_Emp rows s) (hX : s.X = []) (hI : s.I = []) (hZ : s.Z = [])
    (hS : s.S = []) (hY : s.Y = []) (hK : s.K = []) (hF : s.F = [])
    (hN : s.N = List.replicate n true) :
    ExecLe mtv_tri s.st (if mtv_triB rows n then .norm s.st else .halt false)
      (mtv_Ttri n rows s.M.length) := by
  refine mtv_ex_forC 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) _ s.st _ _ n
    (by simpa using hN) (by simpa using he.hT) (by simpa using hX) (by simpa using hI)
    (fun u k hu => ?_)
  rw [hv_u6, hv_u5]
  exact mtv_ex_mid rows n hsep {s with X := mtv_oh u, I := List.replicate k true}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u rfl hZ hS hY hK hF hN hu

theorem mtv_triB_iff (rows : List (List SatSym)) (n : ℕ) :
    mtv_triB rows n = true ↔ ∀ u < n, ∀ v < n, ∀ x < n, u ≠ v → v ≠ x → u ≠ x →
      ud rows u x ≤ ud rows u v + ud rows v x := by
  simp only [mtv_triB, mtv_ok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h u hu v hv x hx _ _ hux
    exact ((h u hu x hx).resolve_left hux) v hv
  · intro h u hu x hx
    by_cases hux : u = x
    · exact Or.inl hux
    · refine Or.inr fun v hv => ?_
      by_cases huv : u = v
      · subst huv; omega
      by_cases hvx : v = x
      · subst hvx; omega
      exact h u hu v hv x hx huv hvx hux

end Pnp.Karp.MTsp
