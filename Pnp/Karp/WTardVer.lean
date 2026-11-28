import Pnp.Karp.WCTVerA
import Pnp.Karp.WTard

/-!
# Unary WEIGHTED TARDINESS ∈ NP: the verifier program, part 1 (semantics, one task)

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [Kv]`, task `i` = rows `3 i` (length), `3 i + 1` (weight), `3 i + 2`
(deadline), see `Pnp/Karp/WTard.lean`) and a certificate `y : List Bool`: per task its start
time `s` in unary, closed by a `false` (`srv_rdU`).

`wtv_go` checks that the interval `(s, s + ℓ)` is disjoint from the earlier ones (list `P`, as
in `Pnp/Karp/SeqRDVer.lean`), accumulates `C := w (s + ℓ - d) + C`, and at the end checks
`C ≤ K`.

Stacks: `0` certificate, `3` rows, `4` intervals, `5` `ℓ`, `6` `w`, `7` `d`, `8` `s`,
`9`–`15` temporaries, `16` temporary, `17` `K`, `20` the cost.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.WTard

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU Pnp.Karp.WCT

/-! ## Semantics -/

/-- What the main loop computes (bound `K`, intervals `P`, cost `C`). -/
def wtv_go (K : ℕ) : List (ℕ × ℕ) → ℕ → List (List SatSym) → Str → Bool
  | _, C, [], _ => decide (C ≤ K)
  | _, _, [_], _ => false
  | _, _, [_, _], _ => false
  | P, C, l :: wt :: d :: rs, Y =>
    srv_ok (srv_rdU Y).1 ((srv_rdU Y).1 + l.length) P &&
      wtv_go K (((srv_rdU Y).1, (srv_rdU Y).1 + l.length) :: P)
        (wt.length * ((srv_rdU Y).1 + l.length - d.length) + C) rs (srv_rdU Y).2

/-- The answer of the verifier on `(w, y)`. -/
def wtv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | Kv :: rr => wtv_go Kv.length [] 0 rr.reverse y
  | _ => false

/-! ## Truncated subtraction -/

/-- For each bit of stack `a`, pop one bit of stack `t` (if any). -/
def wtv_sub (a t : ℕ) : Cmd :=
  .loop (.pop a .brk (.pop t .skip .skip .skip) (.pop t .skip .skip .skip))

theorem wtv_ex_sub {a t : ℕ} (hat : a ≠ t) : ∀ (l : Str) (σ : ℕ → Str), σ a = l →
    ExecLe (wtv_sub a t) σ (.norm (update (update σ a []) t ((σ t).drop l.length)))
      (3 * l.length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: l, σ, h => by
    have h1 : ExecLe (.pop a .brk (.pop t .skip .skip .skip) (.pop t .skip .skip .skip)) σ
        (.norm (update (update σ a l) t ((σ t).drop 1))) 3 := by
      refine ExecLe.pop_same h ?_
      rcases ht : σ t with _ | ⟨y, s⟩
      · refine (ExecLe.pop_nil (by rw [update_of_ne hat.symm, ht]) (ExecLe.skip _)).cast ?_
          (by omega)
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
      · exact (ExecLe.pop_same (b := y) (s := s) (by rw [update_of_ne hat.symm, ht])
          (ExecLe.skip _)).cast rfl (by omega)
    have ih := wtv_ex_sub hat l (update (update σ a l) t ((σ t).drop 1))
      (by rw [update_of_ne hat, update_self])
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [List.drop_drop, Nat.add_comm]

theorem wtv_u_drop (a b : ℕ) : (tpuv_u a).drop b = tpuv_u (a - b) := by
  simp [tpuv_u, List.drop_replicate]

/-! ## One task -/

/-- After reading `s`: the cost and the interval check. -/
def wtv_E : Cmd :=
  .seq (copyVia 5 16 15) (.seq (copyVia 8 16 15) (.seq (wtv_sub 7 16) (.seq (wcv_mul 6 16 20)
    (.seq (drain 16) (.seq (copyVia 8 5 15) srv_D)))))

/-- The time of `wtv_E`. -/
def wtv_TE (M : ℕ) (P : List (ℕ × ℕ)) (l wt d s : ℕ) : ℕ :=
  (5 * l + 4) + (5 * s + 4) + (3 * d + 2) + (wt * (5 * (s + l - d) + 5) + 2) +
    (2 * (s + l - d) + 2) + (5 * s + 4) + (5 * (srv_pe P).length + 4) +
    (P.length * (34 * M + 40) + 2) + (2 * (s + l) + 2 * s + 9)

theorem wtv_ex_E {M : ℕ} {σ : ℕ → Str} {P : List (ℕ × ℕ)} {l wt d s C : ℕ}
    (hg : s + l ≤ M) (hP : ∀ q ∈ P, q.1 ≤ M ∧ q.2 ≤ M)
    (h4 : σ 4 = srv_pe P) (h5 : σ 5 = tpuv_u l) (h6 : σ 6 = tpuv_u wt) (h7 : σ 7 = tpuv_u d)
    (h8 : σ 8 = tpuv_u s) (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = [])
    (h12 : σ 12 = []) (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = [])
    (h20 : σ 20 = tpuv_u C) :
    ExecLe wtv_E σ (if srv_ok s (s + l) P then
      .norm (update (update (update (update (update (update σ 4
        (srv_pe ((s, s + l) :: P))) 5 []) 6 []) 7 []) 8 [])
        20 (tpuv_u (wt * (s + l - d) + C)))
      else .halt false) (wtv_TE M P l wt d s) := by
  have e1 := exec_copyVia (a := 5) (b := 16) (t := 15) (by decide) (by decide) (by decide) σ h15
  set σ1 := update σ 16 (σ 5 ++ σ 16)
  have e2 := exec_copyVia (a := 8) (b := 16) (t := 15) (by decide) (by decide) (by decide) σ1
    (by simp [σ1, h15])
  set σ2 := update σ1 16 (σ1 8 ++ σ1 16)
  have h2_16 : σ2 16 = tpuv_u (s + l) := by simp [σ2, σ1, h5, h8, h16, tpuv_u_add]
  have e2b := wtv_ex_sub (a := 7) (t := 16) (by decide) (tpuv_u d) σ2 (by simp [σ2, σ1, h7])
  set σ2b := update (update σ2 7 []) 16 ((σ2 16).drop (tpuv_u d).length)
  have h2b_16 : σ2b 16 = tpuv_u (s + l - d) := by
    simp only [σ2b, update_self, h2_16, tpuv_u_length, wtv_u_drop]
  have e3 := wcv_ex_mul (a := 6) (b := 16) (c := 20) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (s + l - d) wt σ2b (by simp [σ2b, σ2, σ1, h6]) h2b_16
    (by simp [σ2b, σ2, σ1, h15])
  set σ3 := update (update σ2b 6 []) 20 (tpuv_u (wt * (s + l - d)) ++ σ2b 20)
  have e4 := exec_drain 16 (tpuv_u (s + l - d)) σ3 (by simp [σ3, h2b_16])
  set σ4 := update σ3 16 []
  have e6 := exec_copyVia (a := 8) (b := 5) (t := 15) (by decide) (by decide) (by decide) σ4
    (by simp [σ4, σ3, σ2b, σ2, σ1, h15])
  set σ6 := update σ4 5 (σ4 8 ++ σ4 5)
  have h6_5 : σ6 5 = tpuv_u (s + l) := by
    simp [σ6, σ4, σ3, σ2b, σ2, σ1, h5, h8, tpuv_u_add]
  have e7 := exec_copyVia (a := 4) (b := 9) (t := 15) (by decide) (by decide) (by decide) σ6
    (by simp [σ6, σ4, σ3, σ2b, σ2, σ1, h15])
  set σ7 := update σ6 9 (σ6 4 ++ σ6 9)
  have h7_8 : σ7 8 = tpuv_u s := by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h8]
  have e8 := srv_ex_iL (s := s) (e := s + l) (N := M) (by omega) hg P σ7 hP
    (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h4, h9]) h7_8 (by simp [σ7, h6_5])
    (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h10]) (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h11])
    (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h12]) (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h13])
    (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h14]) (by simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, h15])
  have e9 := srv_ex_push (σ := update σ7 9 []) (s := s) (e := s + l)
    (by simp [σ7, h6_5]) (by simp [h7_8])
  have hx := srv_sq e8 (fun _ => e9)
  have hl6 : (σ6 4).length = (srv_pe P).length := by
    simp [σ6, σ4, σ3, σ2b, σ2, σ1, h4]
  have hl4 : (σ4 8).length = s := by simp [σ4, σ3, σ2b, σ2, σ1, h8, tpuv_u_length]
  have hl1 : (σ1 8).length = s := by simp [σ1, h8, tpuv_u_length]
  refine ((ExecLe.of e1).seq_norm ((ExecLe.of e2).seq_norm (e2b.seq_norm (e3.seq_norm
    ((ExecLe.of e4).seq_norm ((ExecLe.of e6).seq_norm ((ExecLe.of e7).seq_norm hx))))))).cast
    ?_ ?_
  · congr 2
    funext j
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
      simp [σ7, σ6, σ4, σ3, σ2b, σ2, σ1, srv_pe, h4, h5, h7, h8, h9, h10, h11, h12, h13, h14,
        h16, h20, tpuv_u_add]
  · simp only [hl6, hl4, hl1, h5, tpuv_u_length, wtv_TE]
    omega

/-- One task (rows read onto stacks `5`, `6`, `7`): read `s`, then `wtv_E`. -/
def wtv_C : Cmd := .seq (srv_ru 0 8) wtv_E

theorem wtv_ex_C {M : ℕ} {σ : ℕ → Str} {Y : Str} {P : List (ℕ × ℕ)} {l wt d C : ℕ}
    (hg : (srv_rdU Y).1 + l ≤ M) (hP : ∀ q ∈ P, q.1 ≤ M ∧ q.2 ≤ M)
    (h0 : σ 0 = Y) (h4 : σ 4 = srv_pe P) (h5 : σ 5 = tpuv_u l) (h6 : σ 6 = tpuv_u wt)
    (h7 : σ 7 = tpuv_u d) (h8 : σ 8 = []) (h9 : σ 9 = []) (h10 : σ 10 = []) (h11 : σ 11 = [])
    (h12 : σ 12 = []) (h13 : σ 13 = []) (h14 : σ 14 = []) (h15 : σ 15 = []) (h16 : σ 16 = [])
    (h20 : σ 20 = tpuv_u C) :
    ExecLe wtv_C σ (if srv_ok (srv_rdU Y).1 ((srv_rdU Y).1 + l) P then
      .norm (update (update (update (update (update (update σ 0 (srv_rdU Y).2) 4
        (srv_pe (((srv_rdU Y).1, (srv_rdU Y).1 + l) :: P))) 5 []) 6 []) 7 []) 20
        (tpuv_u (wt * ((srv_rdU Y).1 + l - d) + C)))
      else .halt false) (2 * (srv_rdU Y).1 + 2 + wtv_TE M P l wt d (srv_rdU Y).1) := by
  have e1 := srv_ex_ru (a := 0) (b := 8) (by decide) Y σ h0
  set σ1 := update (update σ 0 (srv_rdU Y).2) 8 (tpuv_u (srv_rdU Y).1 ++ σ 8)
  have e2 := wtv_ex_E (M := M) (σ := σ1) (P := P) (l := l) (wt := wt) (d := d)
    (s := (srv_rdU Y).1) (C := C) hg hP (by simp [σ1, h4]) (by simp [σ1, h5])
    (by simp [σ1, h6]) (by simp [σ1, h7]) (by simp [σ1, h8]) (by simp [σ1, h9])
    (by simp [σ1, h10]) (by simp [σ1, h11]) (by simp [σ1, h12]) (by simp [σ1, h13])
    (by simp [σ1, h14]) (by simp [σ1, h15]) (by simp [σ1, h16]) (by simp [σ1, h20])
  refine (e1.seq_norm e2).cast ?_ le_rfl
  split_ifs
  · congr 1
    funext j
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;> simp [σ1, h8]
  · rfl

theorem wtv_TC_le {N : ℕ} {P : List (ℕ × ℕ)} {l wt d s : ℕ} (hP : P.length ≤ N)
    (hPb : ∀ q ∈ P, q.1 ≤ N * N + 2 * N ∧ q.2 ≤ N * N + 2 * N) (hl : l ≤ N) (hw : wt ≤ N)
    (hd : d ≤ N) (hs : s ≤ N) :
    2 * s + 2 + wtv_TE (N * N + 2 * N) P l wt d s ≤ 180 * (N + 2) ^ 3 := by
  have hpe := srv_pe_length_le _ P hPb
  have a1 : P.length * (2 * (N * N + 2 * N) + 3) ≤ N * (2 * (N * N + 2 * N) + 3) :=
    Nat.mul_le_mul_right _ hP
  have a2 : P.length * (34 * (N * N + 2 * N) + 40) ≤ N * (34 * (N * N + 2 * N) + 40) :=
    Nat.mul_le_mul_right _ hP
  have a3 : wt * (5 * (s + l - d) + 5) ≤ N * (5 * (N + N) + 5) :=
    Nat.mul_le_mul hw (by omega)
  unfold wtv_TE
  have e : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
  rw [e]
  have b1 : N * (2 * (N * N + 2 * N) + 3) = 2 * (N * N * N) + 4 * (N * N) + 3 * N := by ring
  have b2 : N * (34 * (N * N + 2 * N) + 40) = 34 * (N * N * N) + 68 * (N * N) + 40 * N := by
    ring
  have b3 : N * (5 * (N + N) + 5) = 10 * (N * N) + 5 * N := by ring
  rw [b1] at a1; rw [b2] at a2; rw [b3] at a3
  omega

end Pnp.Karp.WTard
