import Pnp.Karp.SeqRDVer
import Pnp.Karp.BinPackUVer
import Pnp.Karp.WCT

/-!
# Unary WEIGHTED COMPLETION TIME ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [mv, Kv]`, task `i` = rows `2 i` (length), `2 i + 1` (weight), see
`Pnp/Karp/WCT.lean`) and a certificate `y : List Bool`.

## Certificate

All numbers in unary, each closed by a `false` (`srv_rdU`): first a horizon `H`, then per task
its processor `p` and its start time `s`.

## Semantics (`wcv_go`)

Task `i` is placed at the global time `g = p H + s` (processor `p` owns the window
`[p H, p H + H)`); the verifier checks `p + 1 ≤ m`, that the global interval `(g, g + ℓ)` is
disjoint from the earlier ones (list `P`, as in `Pnp/Karp/SeqRDVer.lean`), and accumulates the
cost `C := w (s + ℓ) + C`; at the end it checks `C ≤ K`.  Disjoint global intervals give
disjoint intervals on each processor; conversely a schedule with all `s + ℓ ≤ H` gives disjoint
global intervals.

## Program (`wcv_ver`)

As for BIN PACKING (`Pnp/Karp/BinPackUVer.lean`): `phaseA`, `trimC 2`, `m2v_kr0` (`K` onto
stack `10`), `tpuv_c0` (`m` onto stack `4`), `move 2 3`; then `K`, `m` go to stacks `17`, `18`,
`H` is read onto stack `19`, the cost is kept on stack `20`, and the main loop `wcv_oL` runs
with the stacks of `Pnp/Karp/SeqRDVer.lean` (`0` certificate, `3` rows, `4` intervals,
`5`–`15` temporaries) plus the temporary `16`.
-/

namespace Pnp.Karp.WCT

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU

/-! ## Semantics -/

/-- What the main loop computes (`m` processors, bound `K`, horizon `H`, intervals `P`,
cost `C`). -/
def wcv_go (m K H : ℕ) : List (ℕ × ℕ) → ℕ → List (List SatSym) → Str → Bool
  | _, C, [], _ => decide (C ≤ K)
  | _, _, [_], _ => false
  | P, C, l :: wt :: rs, Y =>
    decide ((srv_rdU Y).1 + 1 ≤ m) &&
      srv_ok ((srv_rdU Y).1 * H + (srv_rdU (srv_rdU Y).2).1)
        ((srv_rdU Y).1 * H + (srv_rdU (srv_rdU Y).2).1 + l.length) P &&
      wcv_go m K H (((srv_rdU Y).1 * H + (srv_rdU (srv_rdU Y).2).1,
          (srv_rdU Y).1 * H + (srv_rdU (srv_rdU Y).2).1 + l.length) :: P)
        (wt.length * ((srv_rdU (srv_rdU Y).2).1 + l.length) + C) rs (srv_rdU (srv_rdU Y).2).2

/-- The answer of the verifier on `(w, y)`. -/
def wcv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | Kv :: mv :: rr => wcv_go mv.length Kv.length (srv_rdU y).1 [] 0 rr.reverse (srv_rdU y).2
  | _ => false

/-! ## Multiplication in unary -/

/-- For each symbol of stack `a`, append a copy of stack `b` to stack `c`. -/
def wcv_mul (a b c : ℕ) : Cmd := .loop (.pop a .brk (copyVia b c 15) (copyVia b c 15))

theorem wcv_u_succ (k : ℕ) : tpuv_u (k + 1) = true :: tpuv_u k := by
  simp [tpuv_u, List.replicate_succ]

theorem wcv_ex_mul {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ≠ 15)
    (hb : b ≠ 15) (hc : c ≠ 15) (x : ℕ) : ∀ (k : ℕ) (σ : ℕ → Str), σ a = tpuv_u k →
    σ b = tpuv_u x → σ 15 = [] →
    ExecLe (wcv_mul a b c) σ (.norm (update (update σ a []) c (tpuv_u (k * x) ++ σ c)))
      (k * (5 * x + 5) + 2)
  | 0, σ, h1, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h1 (ExecLe.brk _))).cast ?_ (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [tpuv_u]
  | k + 1, σ, h1, h2, h3 => by
    have h1' : σ a = true :: tpuv_u k := by rw [h1, wcv_u_succ]
    have hC := exec_copyVia (a := b) (b := c) (t := 15) hbc hb hc (update σ a (tpuv_u k))
      (by simp [Ne.symm ha, h3])
    set σ' := update (update σ a (tpuv_u k)) c (update σ a (tpuv_u k) b ++
      update σ a (tpuv_u k) c)
    have ih := wcv_ex_mul hab hac hbc ha hb hc x k σ' (by simp [σ', hac]) (by simp [σ', hbc, Ne.symm hab, h2])
      (by simp [σ', Ne.symm hc, Ne.symm ha, h3])
    refine (ExecLe.loop_norm (ExecLe.pop_cons h1' (by simpa using ExecLe.of hC)) ih).cast ?_ ?_
    · congr 1
      funext j
      simp only [σ', update_apply]
      split_ifs <;> simp_all [Ne.symm hab, ← List.append_assoc, tpuv_u_add, Nat.succ_mul, Nat.add_comm]
    · rw [update_of_ne (Ne.symm hab), h2, tpuv_u_length]; ring_nf; omega

/-! ## One task -/

/-- After the processor test: the cost, the global start time and the interval check. -/
def wcv_E : Cmd :=
  .seq (copyVia 5 16 15) (.seq (copyVia 8 16 15) (.seq (wcv_mul 6 16 20) (.seq (drain 16)
    (.seq (wcv_mul 7 19 8) (.seq (copyVia 8 5 15) srv_D)))))

theorem wcv_ex_E {M : ℕ} {σ : ℕ → Str} {P : List (ℕ × ℕ)} {l wt p s H C : ℕ}
    (hg : p * H + s + l ≤ M) (hP : ∀ q ∈ P, q.1 ≤ M ∧ q.2 ≤ M)
    (h4 : σ 4 = srv_pe P) (h5 : σ 5 = tpuv_u l) (h6 : σ 6 = tpuv_u wt) (h7 : σ 7 = tpuv_u p)
    (h8 : σ 8 = tpuv_u s) (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = [])
    (h12 : σ 12 = []) (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = [])
    (h19 : σ 19 = tpuv_u H) (h20 : σ 20 = tpuv_u C) :
    ExecLe wcv_E σ (if srv_ok (p * H + s) (p * H + s + l) P then
      .norm (update (update (update (update (update (update σ 4
        (srv_pe ((p * H + s, p * H + s + l) :: P))) 5 []) 6 []) 7 []) 8 [])
        20 (tpuv_u (wt * (s + l) + C)))
      else .halt false)
      ((5 * l + 4) + (5 * s + 4) + (wt * (5 * (s + l) + 5) + 2) + (2 * (s + l) + 2) +
        (p * (5 * H + 5) + 2) + (5 * (p * H + s) + 4) + (5 * (srv_pe P).length + 4) +
        (P.length * (34 * M + 40) + 2) + (2 * (p * H + s + l) + 2 * (p * H + s) + 9)) := by
  have e1 := exec_copyVia (a := 5) (b := 16) (t := 15) (by decide) (by decide) (by decide) σ h15
  set σ1 := update σ 16 (σ 5 ++ σ 16)
  have e2 := exec_copyVia (a := 8) (b := 16) (t := 15) (by decide) (by decide) (by decide) σ1
    (by simp [σ1, h15])
  set σ2 := update σ1 16 (σ1 8 ++ σ1 16)
  have h2_16 : σ2 16 = tpuv_u (s + l) := by simp [σ2, σ1, h5, h8, h16, tpuv_u_add]
  have e3 := wcv_ex_mul (a := 6) (b := 16) (c := 20) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (s + l) wt σ2 (by simp [σ2, σ1, h6]) h2_16
    (by simp [σ2, σ1, h15])
  set σ3 := update (update σ2 6 []) 20 (tpuv_u (wt * (s + l)) ++ σ2 20)
  have e4 := exec_drain 16 (tpuv_u (s + l)) σ3 (by simp [σ3, h2_16])
  set σ4 := update σ3 16 []
  have e5 := wcv_ex_mul (a := 7) (b := 19) (c := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) H p σ4 (by simp [σ4, σ3, σ2, σ1, h7])
    (by simp [σ4, σ3, σ2, σ1, h19]) (by simp [σ4, σ3, σ2, σ1, h15])
  set σ5 := update (update σ4 7 []) 8 (tpuv_u (p * H) ++ σ4 8)
  have h5_8 : σ5 8 = tpuv_u (p * H + s) := by simp [σ5, σ4, σ3, σ2, σ1, h8, tpuv_u_add]
  have e6 := exec_copyVia (a := 8) (b := 5) (t := 15) (by decide) (by decide) (by decide) σ5
    (by simp [σ5, σ4, σ3, σ2, σ1, h15])
  set σ6 := update σ5 5 (σ5 8 ++ σ5 5)
  have h6_5 : σ6 5 = tpuv_u (p * H + s + l) := by
    simp only [σ6, update_self, h5_8]; simp [σ5, σ4, σ3, σ2, σ1, h5, tpuv_u_add]
  have e7 := exec_copyVia (a := 4) (b := 9) (t := 15) (by decide) (by decide) (by decide) σ6
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h15])
  set σ7 := update σ6 9 (σ6 4 ++ σ6 9)
  have h7_8 : σ7 8 = tpuv_u (p * H + s) := by simp [σ7, σ6, h5_8]
  have e8 := srv_ex_iL (s := p * H + s) (e := p * H + s + l) (N := M) (by omega) hg P σ7 hP
    (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h4, h9]) h7_8 (by simp [σ7, h6_5])
    (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h10]) (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h11])
    (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h12]) (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h13])
    (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h14]) (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h15])
  have e9 := srv_ex_push (σ := update σ7 9 []) (s := p * H + s) (e := p * H + s + l)
    (by simp [σ7, h6_5]) (by simp [h7_8])
  have hx := srv_sq e8 (fun _ => e9)
  have hl6 : (σ6 4).length = (srv_pe P).length := by simp [σ6, σ5, σ4, σ3, σ2, σ1, h4]
  have hl5 : (σ5 8).length = p * H + s := by rw [h5_8, tpuv_u_length]
  have hl1 : (σ1 8).length = s := by simp [σ1, h8, tpuv_u_length]
  refine ((ExecLe.of e1).seq_norm ((ExecLe.of e2).seq_norm (e3.seq_norm ((ExecLe.of e4).seq_norm
    (e5.seq_norm ((ExecLe.of e6).seq_norm ((ExecLe.of e7).seq_norm hx))))))).cast ?_ ?_
  · congr 2
    funext j
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
      simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, srv_pe, h4, h5, h8, h9, h10, h11, h12, h13, h14,
        h16, h20, tpuv_u_add]
  · simp only [hl6, hl5, hl1, h5, tpuv_u_length]
    omega

/-- One task (rows read onto stacks `5`, `6`): read `p`, `s`, test `p + 1 ≤ m`, then `wcv_E`. -/
def wcv_C : Cmd :=
  .seq (srv_ru 0 7) (.seq (srv_ru 0 8) (.seq (copyVia 7 12 15) (.seq (.push 12 true)
    (.seq (copyVia 18 13 15) (.seq (srv_tst 12 13) wcv_E)))))

/-- The time of `wcv_C`. -/
def wcv_TC (M : ℕ) (P : List (ℕ × ℕ)) (l wt p s m H : ℕ) : ℕ :=
  (2 * p + 2) + (2 * s + 2) + (5 * p + 4) + 1 + (5 * m + 4) + (5 * (p + 1 + m) + 6) +
    ((5 * l + 4) + (5 * s + 4) + (wt * (5 * (s + l) + 5) + 2) + (2 * (s + l) + 2) +
      (p * (5 * H + 5) + 2) + (5 * (p * H + s) + 4) + (5 * (srv_pe P).length + 4) +
      (P.length * (34 * M + 40) + 2) + (2 * (p * H + s + l) + 2 * (p * H + s) + 9))

theorem wcv_ex_C {M : ℕ} {σ : ℕ → Str} {Y Y2 : Str} {P : List (ℕ × ℕ)} {l wt p s m H C : ℕ}
    (hp : (srv_rdU Y).1 = p) (hs : (srv_rdU (srv_rdU Y).2).1 = s)
    (hY2 : (srv_rdU (srv_rdU Y).2).2 = Y2)
    (hg : p * H + s + l ≤ M) (hP : ∀ q ∈ P, q.1 ≤ M ∧ q.2 ≤ M)
    (h0 : σ 0 = Y) (h4 : σ 4 = srv_pe P) (h5 : σ 5 = tpuv_u l) (h6 : σ 6 = tpuv_u wt)
    (h7 : σ 7 = []) (h8 : σ 8 = []) (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = [])
    (h12 : σ 12 = []) (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = [])
    (h18 : σ 18 = tpuv_u m) (h19 : σ 19 = tpuv_u H) (h20 : σ 20 = tpuv_u C) :
    ExecLe wcv_C σ (if (decide (p + 1 ≤ m) && srv_ok (p * H + s) (p * H + s + l) P) then
      .norm (update (update (update (update (update σ 0 Y2) 4
        (srv_pe ((p * H + s, p * H + s + l) :: P))) 5 []) 6 []) 20
        (tpuv_u (wt * (s + l) + C)))
      else .halt false) (wcv_TC M P l wt p s m H) := by
  have e1 := srv_ex_ru (a := 0) (b := 7) (by decide) Y σ h0
  rw [hp] at e1
  set σ1 := update (update σ 0 (srv_rdU Y).2) 7 (tpuv_u p ++ σ 7)
  have e2 := srv_ex_ru (a := 0) (b := 8) (by decide) (srv_rdU Y).2 σ1 (by simp [σ1])
  rw [hs, hY2] at e2
  set σ2 := update (update σ1 0 Y2) 8 (tpuv_u s ++ σ1 8)
  have e3 := exec_copyVia (a := 7) (b := 12) (t := 15) (by decide) (by decide) (by decide) σ2
    (by simp [σ2, σ1, h15])
  set σ3 := update σ2 12 (σ2 7 ++ σ2 12)
  have e4 := ExecLe.push 12 true σ3
  set σ4 := update σ3 12 (true :: σ3 12)
  have e5 := exec_copyVia (a := 18) (b := 13) (t := 15) (by decide) (by decide) (by decide) σ4
    (by simp [σ4, σ3, σ2, σ1, h15])
  set σ5 := update σ4 13 (σ4 18 ++ σ4 13)
  have e6 := srv_ex_tst (a := 12) (b := 13) (x := p + 1) (y := m) (σ := σ5) (by decide)
    (by decide) (by decide) (by simp [σ5, σ4, σ3, σ2, σ1, h7, h12, wcv_u_succ])
    (by simp [σ5, σ4, σ3, σ2, σ1, h13, h18]) (by simp [σ5, σ4, σ3, σ2, σ1, h14])
  set σ6 := update (update σ5 12 []) 13 []
  have e7 := wcv_ex_E (M := M) (σ := σ6) (P := P) (l := l) (wt := wt) (p := p) (s := s) (H := H)
    (C := C) hg hP (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h4]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h5])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h6]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h7])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h8]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h9])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h10]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h11])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h14]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h15])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h16]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h19])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h20])
  have hx := srv_sq e6 (fun _ => e7)
  have hl2 : (σ2 7).length = p := by simp [σ2, σ1, h7, tpuv_u_length]
  have hl4 : (σ4 18).length = m := by simp [σ4, σ3, σ2, σ1, h18, tpuv_u_length]
  refine (e1.seq_norm (e2.seq_norm ((ExecLe.of e3).seq_norm (e4.seq_norm ((ExecLe.of e5).seq_norm
    hx))))).cast ?_ ?_
  · cases hb1 : decide (p + 1 ≤ m) <;> cases hb2 : srv_ok (p * H + s) (p * H + s + l) P <;>
      simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
    congr 2
    funext j
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
      simp [σ6, σ5, σ4, σ3, σ2, σ1, h7, h8, h12, h13]
  · simp only [hl2, hl4, wcv_TC]
    omega

theorem wcv_TC_le {N : ℕ} {P : List (ℕ × ℕ)} {l wt p s m H : ℕ} (hP : P.length ≤ N)
    (hPb : ∀ q ∈ P, q.1 ≤ N * N + 2 * N ∧ q.2 ≤ N * N + 2 * N) (hl : l ≤ N) (hw : wt ≤ N)
    (hp : p ≤ N) (hs : s ≤ N) (hm : m ≤ N) (hH : H ≤ N) :
    wcv_TC (N * N + 2 * N) P l wt p s m H ≤ 180 * (N + 2) ^ 3 := by
  have hpe := srv_pe_length_le _ P hPb
  have a1 : P.length * (2 * (N * N + 2 * N) + 3) ≤ N * (2 * (N * N + 2 * N) + 3) :=
    Nat.mul_le_mul_right _ hP
  have a2 : P.length * (34 * (N * N + 2 * N) + 40) ≤ N * (34 * (N * N + 2 * N) + 40) :=
    Nat.mul_le_mul_right _ hP
  have a3 : wt * (5 * (s + l) + 5) ≤ N * (5 * (N + N) + 5) :=
    Nat.mul_le_mul hw (by omega)
  have a4 : p * (5 * H + 5) ≤ N * (5 * N + 5) := Nat.mul_le_mul hp (by omega)
  have a5 : p * H ≤ N * N := Nat.mul_le_mul hp hH
  unfold wcv_TC
  have e : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
  rw [e]
  have b1 : N * (2 * (N * N + 2 * N) + 3) = 2 * (N * N * N) + 4 * (N * N) + 3 * N := by ring
  have b2 : N * (34 * (N * N + 2 * N) + 40) = 34 * (N * N * N) + 68 * (N * N) + 40 * N := by
    ring
  have b3 : N * (5 * (N + N) + 5) = 10 * (N * N) + 5 * N := by ring
  have b4 : N * (5 * N + 5) = 5 * (N * N) + 5 * N := by ring
  rw [b1] at a1; rw [b2] at a2; rw [b3] at a3; rw [b4] at a4
  omega

/-! ## The main loop -/

theorem wcv_pow3 (N : ℕ) : N + 1 ≤ (N + 2) ^ 3 := by
  have e : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
  rw [e]; omega

/-- The final test `C ≤ K`. -/
def wcv_fin : Cmd := tpv_test 20 17 (.halt false) (.halt true)

def wcv_B : Cmd := .seq (srv_rd 5) (srv_pk 3 (.halt false) (.seq (srv_rd 6) wcv_C))

def wcv_oB : Cmd := srv_pk 3 wcv_fin wcv_B

def wcv_oL : Cmd := .loop wcv_oB

/-- The stacks of the main loop. -/
def wcv_st (Y Q P : Str) (K m H C : ℕ) : ℕ → Str := fun j =>
  if j = 0 then Y else if j = 3 then Q else if j = 4 then P else if j = 17 then tpuv_u K else
  if j = 18 then tpuv_u m else if j = 19 then tpuv_u H else if j = 20 then tpuv_u C else []

/-- The time of one iteration of the main loop. -/
def wcv_Ti (N : ℕ) : ℕ := 200 * (N + 2) ^ 3

theorem wcv_ex_oL (N K m H : ℕ) (hK : K ≤ N) (hm : m ≤ N) (hH : H ≤ N) :
    ∀ (rs : List (List SatSym)) (P : List (ℕ × ℕ)) (C : ℕ) (Y : Str),
    (∀ r ∈ rs, sep ∉ r) → (∀ r ∈ rs, r.length ≤ N) → P.length + rs.length ≤ N →
    (∀ q ∈ P, q.1 ≤ N * N + 2 * N ∧ q.2 ≤ N * N + 2 * N) → Y.length ≤ N →
    C ≤ P.length * (2 * N * N) →
    ExecLe wcv_oL (wcv_st Y (enc rs) (srv_pe P) K m H C) (.halt (wcv_go m K H P C rs Y))
      ((rs.length + 1) * wcv_Ti N)
  | [], P, C, Y, _, _, hPl, _, _, hC => by
    have hT := tpv_ex_test (a := 20) (b := 17) (cn := .halt false) (ct := .halt true)
      (r := .halt (decide (C ≤ K))) (T := 1) (by decide) (by decide) (by decide)
      (σ := wcv_st Y (enc []) (srv_pe P) K m H C) (X := tpuv_u C) (Y := tpuv_u K) rfl rfl rfl (by
        rw [tpuv_le_u]
        cases decide (C ≤ K) <;> exact ExecLe.halt _ _)
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simp [wcv_st, enc]) hT)).cast
      (by simp [wcv_go]) ?_
    have hPN : P.length ≤ N := by simp at hPl; omega
    have : P.length * (2 * N * N) ≤ N * (2 * N * N) := Nat.mul_le_mul_right _ hPN
    simp only [wcv_Ti, tpuv_u_length, List.length_nil, zero_add, one_mul]
    have e : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
    have e2 : N * (2 * N * N) = 2 * (N * N * N) := by ring
    rw [e]; rw [e2] at this; omega
  | [l], P, C, Y, hs, hl, _, _, _, _ => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l []
    have h1 := srv_ex_rd (k := 5) (by decide) l (wcv_st Y (enc [l]) (srv_pe P) K m H C) (enc [])
      (hs l (by simp)) (by simp [wcv_st, enc_cons])
    have h2 : ExecLe (srv_pk 3 (.halt false) (.seq (srv_rd 6) wcv_C))
        (update (update (wcv_st Y (enc [l]) (srv_pe P) K m H C) 3 (enc []))
        5 (tpuv_u l.length ++ wcv_st Y (enc [l]) (srv_pe P) K m H C 5)) (.halt false) 2 :=
      ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)
    refine (ExecLe.loop_halt (srv_ex_pk (k := 3) (x := x) (t := t) (by simp [wcv_st, hx])
      (h1.seq_norm h2))).cast (by simp [wcv_go]) ?_
    have := hl l (by simp)
    have := wcv_pow3 N
    simp only [wcv_Ti, List.length_cons, List.length_nil]; omega
  | l :: wt :: rs, P, C, Y, hs, hl, hPl, hP, hY, hC => by
    obtain ⟨x, t, hx⟩ := kv_enc_ne l (wt :: rs)
    obtain ⟨x', t', hx'⟩ := kv_enc_ne wt rs
    have hll := hl l (by simp)
    have hwl := hl wt (by simp)
    set σ0 := wcv_st Y (enc (l :: wt :: rs)) (srv_pe P) K m H C
    have h1 := srv_ex_rd (k := 5) (by decide) l σ0 (enc (wt :: rs))
      (hs l (by simp)) (by simp [σ0, wcv_st, enc_cons])
    set σ1 := update (update σ0 3 (enc (wt :: rs))) 5 (tpuv_u l.length ++ σ0 5)
    have h2 := srv_ex_rd (k := 6) (by decide) wt σ1 (enc rs)
      (hs wt (by simp)) (by simp [σ1, enc_cons])
    set σ2 := update (update σ1 3 (enc rs)) 6 (tpuv_u wt.length ++ σ1 6)
    set p := (srv_rdU Y).1
    set s := (srv_rdU (srv_rdU Y).2).1
    set Y2 := (srv_rdU (srv_rdU Y).2).2
    have hr1 := srv_rdU_le Y
    have hr2 := srv_rdU_le (srv_rdU Y).2
    have hpN : p ≤ N := by omega
    have hsN : s ≤ N := by omega
    have hPN : P.length ≤ N := by simp at hPl; omega
    have hpH : p * H ≤ N * N := Nat.mul_le_mul hpN hH
    have h3 := wcv_ex_C (M := N * N + 2 * N) (σ := σ2) (Y := Y) (Y2 := Y2) (P := P)
      (l := l.length) (wt := wt.length) (p := p) (s := s) (m := m) (H := H) (C := C) rfl rfl rfl
      (by omega) hP
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st]) (by simp [σ2, σ1, σ0, wcv_st])
      (by simp [σ2, σ1, σ0, wcv_st])
    have hB : ExecLe wcv_oB σ0 _ _ := srv_ex_pk (k := 3) (cn := wcv_fin) (x := x) (t := t)
      (by simp [σ0, wcv_st, hx]) (h1.seq_norm (srv_ex_pk (k := 3) (x := x') (t := t')
        (by simp [σ1, hx']) (h2.seq_norm h3)))
    have hTC := wcv_TC_le (P := P) (l := l.length) (wt := wt.length) (p := p) (s := s) (m := m)
      (H := H) hPN hP hll hwl hpN hsN hm hH
    have hc : 3 * l.length + 3 + (2 + (3 * wt.length + 3 + wcv_TC (N * N + 2 * N) P l.length
        wt.length p s m H)) + 2 ≤ wcv_Ti N := by
      have hX := wcv_pow3 N
      rw [wcv_Ti]
      omega
    rw [show wcv_go m K H P C (l :: wt :: rs) Y = (decide (p + 1 ≤ m) &&
      srv_ok (p * H + s) (p * H + s + l.length) P &&
      wcv_go m K H ((p * H + s, p * H + s + l.length) :: P)
        (wt.length * (s + l.length) + C) rs Y2) from rfl]
    by_cases hk : (decide (p + 1 ≤ m) && srv_ok (p * H + s) (p * H + s + l.length) P) = true
    swap
    · rw [Bool.eq_false_iff.2 hk, Bool.false_and]
      rw [if_neg hk] at hB
      refine (ExecLe.loop_halt hB).cast rfl ?_
      simp only [List.length_cons]
      nlinarith
    · rw [hk, Bool.true_and]
      rw [if_pos hk] at hB
      have ih := wcv_ex_oL N K m H hK hm hH rs ((p * H + s, p * H + s + l.length) :: P)
        (wt.length * (s + l.length) + C) Y2
        (fun q hq => hs q (by simp [hq])) (fun q hq => hl q (by simp [hq]))
        (by simp at hPl ⊢; omega) (by
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp; omega
          · exact hP q hq) (by show (srv_rdU (srv_rdU Y).2).2.length ≤ N; omega) (by
          have : wt.length * (s + l.length) ≤ N * (N + N) := Nat.mul_le_mul hwl (by omega)
          simp only [List.length_cons]
          have e : (P.length + 1) * (2 * N * N) = P.length * (2 * N * N) + N * (N + N) := by
            ring
          rw [e]; omega)
      have e : update (update (update (update (update σ2 0 Y2) 4
          (srv_pe ((p * H + s, p * H + s + l.length) :: P))) 5 []) 6 []) 20
          (tpuv_u (wt.length * (s + l.length) + C)) =
          wcv_st Y2 (enc rs) (srv_pe ((p * H + s, p * H + s + l.length) :: P)) K m H
            (wt.length * (s + l.length) + C) := by
        funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ2, σ1, σ0, wcv_st]
      rw [e] at hB
      refine (ExecLe.loop_norm hB ih).cast rfl ?_
      simp only [List.length_cons]
      nlinarith

/-! ## The whole verifier -/

def wcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq m2v_kr0 (.seq tpuv_c0 (.seq (move 2 3) (.seq (move 10 17)
    (.seq (move 4 18) (.seq (srv_ru 0 19) wcv_oL)))))))

/-- Time bound of the verifier. -/
def wcv_Tver (n : ℕ) : ℕ := 30 * n + 60 + (n + 1) * wcv_Ti n

theorem wcv_exec_ver (z : Str) :
    ExecLe wcv_ver (init [z]).stk (.halt (wcv_vres (dec z).1 (dec z).2)) (wcv_Tver z.length) := by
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
  unfold wcv_vres wcv_ver
  rcases hcw : (clauses w).reverse with _ | ⟨kr, rr⟩
  · have h2 : σ₂ 2 = [] := by
      simp only [σ₂, update_self, trunc]
      rw [List.reverse_eq_nil_iff.1 hcw]; rfl
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.pop_nil h2 (ExecLe.halt false _)))).cast rfl ?_
    unfold wcv_Tver; nlinarith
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
    rcases rr with _ | ⟨C, rr⟩
    · have h32 : σ₃ 2 = [] := by simp [σ₃, u]
      refine (hpre _ _ _ (hK0.seq_norm (ExecLe.seq_halt (ExecLe.pop_nil h32
        (ExecLe.halt false _))))).cast rfl ?_
      simp only [List.length_reverse] at *
      unfold wcv_Tver; nlinarith
    · set u2 := rr.reverse.flatMap (· ++ [sep])
      have hu' : u = u2 ++ (C ++ [sep]) := by simp [u, u2]
      have hsepC : sep ∉ C := sep_not_mem_clauses w C (by simp [hcl])
      have hu2 : u2 = [] ∨ ∃ u', u2 = u' ++ [sep] := by
        rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
        · left; simp only [u2, h]; rfl
        · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u2, h]; simp⟩
      have h32 : σ₃ 2 = false :: false :: (rc C.reverse ++ (u2.flatMap ic).reverse) := by
        simp only [σ₃, update_self, update_of_ne (show (2 : ℕ) ≠ 10 by decide), hu', rc_eq]
        simp [List.flatMap_append, ic]
      set σ₄ := update σ₃ 2 (rc C.reverse ++ (u2.flatMap ic).reverse)
      have hC := tpuv_ex_cL u2 hu2 C.reverse σ₄ [] (by simpa using hsepC) (by simp [σ₄])
        (by simp [σ₄, σ₃, σ', σ₂, σ₁, he 4 (by decide)])
      have hC0 : ExecLe tpuv_c0 σ₃ (.norm (update (update σ₄ 2 ((u2.flatMap ic).reverse)) 4
          (tpuv_u C.reverse.length ++ []))) (4 * C.reverse.length + 6 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h32 (ExecLe.pop_cons (b := false)
          (s := rc C.reverse ++ (u2.flatMap ic).reverse) (by simp)
          (by simpa [σ₄, update_idem] using hC))
      set σ₅ := update (update σ₄ 2 ((u2.flatMap ic).reverse)) 4
          (tpuv_u C.reverse.length ++ [])
      have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₅ rfl
      set σ₆ := update (update σ₅ 2 []) 3 ((σ₅ 2).reverse ++ σ₅ 3)
      have hM2 := exec_move (a := 10) (b := 17) (by decide) (tpuv_u kr.length) σ₆
        (by simp [σ₆, σ₅, σ₄, σ₃, tpuv_u])
      set σ₇ := update (update σ₆ 10 []) 17 ((tpuv_u kr.length).reverse ++ σ₆ 17)
      have hM3 := exec_move (a := 4) (b := 18) (by decide) (tpuv_u C.length) σ₇
        (by simp [σ₇, σ₆, σ₅, σ₄, σ₃, tpuv_u])
      set σ₈ := update (update σ₇ 4 []) 18 ((tpuv_u C.length).reverse ++ σ₇ 18)
      have hR0 := srv_ex_ru (a := 0) (b := 19) (by decide) y σ₈
        (by simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ', σ₂, σ₁])
      have hσ : update (update σ₈ 0 (srv_rdU y).2) 19 (tpuv_u (srv_rdU y).1 ++ σ₈ 19) =
          wcv_st (srv_rdU y).2 (enc rr.reverse) (srv_pe []) kr.length C.length
            (srv_rdU y).1 0 := by
        funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ', σ₂, σ₁, wcv_st, he, u2, enc, tpuv_u, srv_pe]
      rw [hσ] at hR0
      have hsum := sum_length_le rr.reverse
      have hu2l : u2.length = (rr.reverse.map List.length).sum + rr.reverse.length := by
        rw [hsum]
      have hu'l : u.length = u2.length + C.length + 1 := by simp [hu']; omega
      have hry := srv_rdU_le y
      have hwz : w.length ≤ z.length := by have := dec_length z; omega
      have hyz : y.length ≤ z.length := by have := dec_length z; omega
      have hrl : rr.length ≤ u2.length := by simp at hu2l; omega
      have hR := wcv_ex_oL z.length kr.length C.length (srv_rdU y).1 (by omega) (by omega)
        (by omega) rr.reverse [] 0 (srv_rdU y).2
        (fun r hr => sep_not_mem_clauses w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr])))
        (fun r hr => (srv_row_le w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr]))).trans
          (by omega))
        (by simp; omega) (by simp) (by omega) (by simp)
      refine (hpre _ _ _ (hK0.seq_norm (hC0.seq_norm ((ExecLe.of hM).seq_norm
        ((ExecLe.of hM2).seq_norm ((ExecLe.of hM3).seq_norm (hR0.seq_norm hR))))))).cast
        (by simp) ?_
      have hc : (u2.flatMap ic).length = 2 * u2.length := length_flatMap_ic u2
      have h52 : σ₅ 2 = (u2.flatMap ic).reverse := by simp [σ₅]
      have hk : (rr.reverse.length + 1) * wcv_Ti z.length ≤ (z.length + 1) * wcv_Ti z.length :=
        Nat.mul_le_mul_right _ (by simp; omega)
      simp only [h52, List.length_reverse, hc, wcv_Tver, tpuv_u_length] at hk ⊢
      omega

theorem wcv_Tver_le (n : ℕ) : wcv_Tver n ≤ tb 12 n := by
  unfold wcv_Tver wcv_Ti tb
  have h8 : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 12 = (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) ^ 8 := by ring
  have e3 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
  have h1 : 30 * n + 60 + (n + 1) * (200 * (n + 2) ^ 3) ≤
      (n + 2) * (n + 2) * (n + 2) * (n + 2) * 256 := by
    rw [e3]; nlinarith [Nat.zero_le (n * n * n * n), Nat.zero_le (n * n * n), Nat.zero_le (n * n)]
  rw [e]
  exact h1.trans (Nat.mul_le_mul_left _ (by simpa using h8))

end Pnp.Karp.WCT
