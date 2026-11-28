import Pnp.Karp.BinPackUVer
import Pnp.Karp.MinSumSq

/-!
# Unary MINIMUM SUM OF SQUARES ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [Kv, Jv]`, values are row lengths, `Pnp/Karp/MinSumSq.lean`) and a
certificate `y : List Bool`.

The certificate is as for unary BIN PACKING (`Pnp/Karp/BinPackUVer.lean`): one pass per group
(per symbol of `Kv`); in each pass one certificate bit is popped per still unassigned item, a
set bit puts the item into the current group.  The group total `a` is computed in unary on
stack `5` (`tpuv_iL`).  The budget `J` is kept in unary on stack `4`; at the end of a pass
`a²` symbols are popped from it (`msv_sq`: a nested loop over two copies of `a`), halting
`false` as soon as the budget is exhausted.  So all the work is polynomial: each pass costs
`O(n²)`.

## Program (`msv_ver`)

`phaseA`, `trimC 2`, `tpuv_c0` (`tpuv_u |Jv|` on stack `4`), `m2v_kr0` (marks of `Kv` on
stack `10`), `move 2 3`, then the main loop `msv_oL` (per mark: the pass `tpuv_iL`, then
`msv_fin`: `msv_sq` and restore the unassigned items).
-/

namespace Pnp.Karp.MinSumSq

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.BinPackU

/-! ## Semantics -/

/-- What the main loop computes (`c`: the remaining budget, `k` passes, `rows`: unassigned
items). -/
def msv_go : ℕ → ℕ → List (List SatSym) → Str → Bool
  | _, 0, rows, _ => rows.isEmpty
  | c, k + 1, rows, R => decide (tpuv_s rows R * tpuv_s rows R ≤ c) &&
      msv_go (c - tpuv_s rows R * tpuv_s rows R) k (bpv_U rows R) (bpv_rest rows R)

/-- The answer of the verifier on `(w, y)`. -/
def msv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | Jv :: Kv :: rr => msv_go Jv.length Kv.length rr.reverse y
  | _ => false

/-! ## Squaring against the budget -/

/-- Pop one mark of stack `16` and one symbol of the budget (stack `4`); halt `false` if the
budget is empty. -/
def msv_dB : Cmd :=
  .pop 16 .brk (.pop 4 (.halt false) .skip .skip) (.pop 4 (.halt false) .skip .skip)

def msv_dL : Cmd := .loop msv_dB

theorem msv_ex_dL : ∀ (j c : ℕ) (σ : ℕ → Str), σ 16 = tpuv_u j → σ 4 = tpuv_u c →
    ExecLe msv_dL σ (if j ≤ c then .norm (update (update σ 16 []) 4 (tpuv_u (c - j)))
      else .halt false) (3 * j + 2)
  | 0, c, σ, h16, h4 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa [tpuv_u] using h16) (ExecLe.brk _))).cast
      ?_ (by omega)
    simp only [Nat.zero_le, if_true, Nat.sub_zero]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [tpuv_u]
  | j + 1, c, σ, h16, h4 => by
    have h16' : σ 16 = true :: tpuv_u j := by simp [h16, tpuv_u, List.replicate_succ]
    rcases c with _ | c
    · have hp : ExecLe msv_dB σ (.halt false) (1 + 1 + 1) := by
        refine ExecLe.pop_cons (b := true) h16' ?_
        simp only [if_true]
        exact ExecLe.pop_nil (by simpa [tpuv_u] using h4) (ExecLe.halt false _)
      exact (ExecLe.loop_halt hp).cast (by simp) (by omega)
    · have h4' : update σ 16 (tpuv_u j) 4 = true :: tpuv_u c := by
        simp [h4, tpuv_u, List.replicate_succ]
      have hb : ExecLe msv_dB σ (.norm (update (update σ 16 (tpuv_u j)) 4 (tpuv_u c))) 3 := by
        refine ExecLe.pop_cons (b := true) h16' ?_
        simp only [if_true]
        exact ExecLe.pop_cons (b := true) h4' (by simpa using ExecLe.skip _)
      have ih := msv_ex_dL j c (update (update σ 16 (tpuv_u j)) 4 (tpuv_u c)) (by simp)
        (by simp)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
      by_cases h : j ≤ c
      · have h' : j + 1 ≤ c + 1 := by omega
        simp only [h, h', if_true, Nat.add_sub_add_right]
        congr 1; funext i; simp only [update_apply]; split_ifs <;> simp_all
      · have h' : ¬ j + 1 ≤ c + 1 := by omega
        simp only [h, h', if_false]

/-- Per mark of stack `5`: copy `a` (stack `13`) onto `16` and pop that many budget
symbols. -/
def msv_qB : Cmd :=
  .pop 5 .brk (.seq (copyVia 13 16 15) msv_dL) (.seq (copyVia 13 16 15) msv_dL)

def msv_qL : Cmd := .loop msv_qB

theorem msv_ex_qL (a : ℕ) : ∀ (i c : ℕ) (σ : ℕ → Str), σ 5 = tpuv_u i → σ 13 = tpuv_u a →
    σ 16 = [] → σ 15 = [] → σ 4 = tpuv_u c →
    ExecLe msv_qL σ (if i * a ≤ c then .norm (update (update σ 5 []) 4 (tpuv_u (c - i * a)))
      else .halt false) (i * (8 * a + 7) + 2)
  | 0, c, σ, h5, _, _, _, h4 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa [tpuv_u] using h5) (ExecLe.brk _))).cast
      ?_ (by omega)
    simp only [Nat.zero_mul, Nat.zero_le, if_true, Nat.sub_zero]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [tpuv_u]
  | i + 1, c, σ, h5, h13, h16, h15, h4 => by
    have h5' : σ 5 = true :: tpuv_u i := by simp [h5, tpuv_u, List.replicate_succ]
    set σ1 := update σ 5 (tpuv_u i)
    have hc := ExecLe.of (exec_copyVia (a := 13) (b := 16) (t := 15) (by decide) (by decide)
      (by decide) σ1 (by simp [σ1, h15]))
    have e1 : σ1 13 = tpuv_u a := by simp [σ1, h13]
    have e2 : σ1 16 = [] := by simp [σ1, h16]
    rw [e1, e2, List.append_nil, tpuv_u_length] at hc
    have hd := msv_ex_dL a c (update σ1 16 (tpuv_u a)) (by simp) (by simp [σ1, h4])
    have hb : ExecLe msv_qB σ (if a ≤ c then .norm (update (update (update σ1 16 (tpuv_u a))
        16 []) 4 (tpuv_u (c - a))) else .halt false) (8 * a + 7) := by
      refine (ExecLe.pop_cons (b := true) h5' ?_).cast rfl (show 5 * a + 4 + (3 * a + 2) + 1 ≤ _
        by omega)
      simp only [if_true]
      exact hc.seq_norm hd
    by_cases hac : a ≤ c
    · rw [if_pos hac] at hb
      set σ2 := update (update (update σ1 16 (tpuv_u a)) 16 []) 4 (tpuv_u (c - a))
      have ih := msv_ex_qL a i (c - a) σ2 (by simp [σ2, σ1]) (by simp [σ2, σ1, h13])
        (by simp [σ2]) (by simp [σ2, σ1, h15]) (by simp [σ2])
      refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [add_mul, one_mul]; omega)
      by_cases h : i * a ≤ c - a
      · have h' : (i + 1) * a ≤ c := by rw [Nat.succ_mul]; omega
        have e : c - a - i * a = c - (i + 1) * a := by rw [Nat.succ_mul]; omega
        simp only [h, h', if_true, e]
        congr 1; funext j; simp only [σ2, σ1, update_apply]; split_ifs <;> simp_all
      · have h' : ¬ (i + 1) * a ≤ c := by rw [Nat.succ_mul]; omega
        simp only [h, h', if_false]
    · rw [if_neg hac] at hb
      have h' : ¬ (i + 1) * a ≤ c := by
        intro h; apply hac; exact le_trans (Nat.le_mul_of_pos_left a (by omega)) h
      refine (ExecLe.loop_halt hb).cast (by simp [h']) (by rw [add_mul, one_mul]; omega)

/-- Pop `a²` symbols of the budget, `a` the group total on stack `5`. -/
def msv_sq : Cmd := .seq (copyVia 5 13 15) (.seq msv_qL (drain 13))

theorem msv_ex_sq (R Q K B : Str) (c a : ℕ) :
    ExecLe msv_sq (bpv_st R Q (tpuv_u c) (tpuv_u a) K B)
      (if a * a ≤ c then .norm (bpv_st R Q (tpuv_u (c - a * a)) [] K B) else .halt false)
      (a * (8 * a + 7) + 7 * a + 8) := by
  have hc := ExecLe.of (exec_copyVia (a := 5) (b := 13) (t := 15) (by decide) (by decide)
    (by decide) (bpv_st R Q (tpuv_u c) (tpuv_u a) K B) rfl)
  set σ1 := update (bpv_st R Q (tpuv_u c) (tpuv_u a) K B) 13
    (bpv_st R Q (tpuv_u c) (tpuv_u a) K B 5 ++ bpv_st R Q (tpuv_u c) (tpuv_u a) K B 13)
  have l5 : (bpv_st R Q (tpuv_u c) (tpuv_u a) K B 5).length = a := by
    simp [bpv_st, tpuv_u_length]
  rw [l5] at hc
  have hq := msv_ex_qL a a c σ1 (by simp [σ1, bpv_st]) (by simp [σ1, bpv_st])
    (by simp [σ1, bpv_st]) (by simp [σ1, bpv_st]) (by simp [σ1, bpv_st])
  by_cases h : a * a ≤ c
  · rw [if_pos h] at hq
    have hd := exec_drain 13 (tpuv_u a)
      (update (update σ1 5 []) 4 (tpuv_u (c - a * a))) (by simp [σ1, bpv_st])
    refine (hc.seq_norm (hq.seq_norm (ExecLe.of hd))).cast ?_ (by rw [tpuv_u_length]; omega)
    rw [if_pos h]
    congr 1; funext j; simp only [σ1, bpv_st, update_apply]; split_ifs <;> simp_all
  · rw [if_neg h] at hq
    exact (hc.seq_norm (ExecLe.seq_halt hq)).cast (by rw [if_neg h]) (by omega)

/-! ## The main loop -/

/-- End of a pass: pay `a²` from the budget, restore the unassigned items. -/
def msv_fin : Cmd := .seq msv_sq (move 12 3)

theorem msv_ex_fin (R K B : Str) (c a : ℕ) :
    ExecLe msv_fin (bpv_st R [] (tpuv_u c) (tpuv_u a) K B)
      (if a * a ≤ c then .norm (bpv_st R B.reverse (tpuv_u (c - a * a)) [] K []) else .halt false)
      (a * (8 * a + 7) + 7 * a + 8 + (2 * B.length + 2)) := by
  have hs := msv_ex_sq R [] K B c a
  by_cases h : a * a ≤ c
  · rw [if_pos h] at hs
    have hm := exec_move (a := 12) (b := 3) (by decide) B
      (bpv_st R [] (tpuv_u (c - a * a)) [] K B) rfl
    refine (hs.seq_norm (ExecLe.of hm)).cast ?_ le_rfl
    rw [if_pos h, bpv_u12]
    congr 1
    show update (bpv_st R [] (tpuv_u (c - a * a)) [] K []) 3 (B.reverse ++ []) = _
    rw [bpv_u3, List.append_nil]
  · rw [if_neg h] at hs
    exact (ExecLe.seq_halt hs).cast (by rw [if_neg h]) (by omega)

def msv_pass : Cmd := .seq tpuv_iL msv_fin

def msv_oB : Cmd :=
  .pop 10 (.pop 3 (.halt true) (.halt false) (.halt false)) msv_pass msv_pass

def msv_oL : Cmd := .loop msv_oB

/-- Cost of the main loop. -/
def msv_To (N k : ℕ) : ℕ := (k + 1) * ((N + 1) * (24 * N + 40) + 30 * N + 30)

theorem msv_ex_oL (N : ℕ) : ∀ (k c : ℕ)
    (rows : List (List SatSym)) (R : Str), (∀ r ∈ rows, sep ∉ r) →
    (rows.map List.length).sum + rows.length ≤ N →
    ExecLe msv_oL (bpv_st R (enc rows) (tpuv_u c) [] (List.replicate k true) [])
      (.halt (msv_go c k rows R)) (msv_To N k)
  | 0, c, rows, R, _, _ => by
    have h : ExecLe (Cmd.pop 3 (.halt true) (.halt false) (.halt false))
        (bpv_st R (enc rows) (tpuv_u c) [] (List.replicate 0 true) [])
        (.halt (msv_go c 0 rows R)) 2 := by
      rcases rows with _ | ⟨r, rows⟩
      · exact (ExecLe.pop_nil rfl (ExecLe.halt true _)).cast (by simp [msv_go]) (by omega)
      · obtain ⟨x, Q', hQ⟩ := kv_enc_ne r rows
        refine (ExecLe.pop_cons (r := .halt false) (T := 1) (b := x) (s := Q') hQ ?_).cast
          (by simp [msv_go]) (by omega)
        cases x <;> exact ExecLe.halt false _
    exact (ExecLe.loop_halt (ExecLe.pop_nil rfl h)).cast rfl (by unfold msv_To; nlinarith)
  | k + 1, c, rows, R, hrows, hN => by
    have hT : msv_To N (k + 1) = ((N + 1) * (24 * N + 40) + 30 * N + 30) + msv_To N k := by
      simp [msv_To]; ring
    rw [hT]
    have hA := tpuv_s_le rows R
    have hU := bpv_U_size rows R
    have hTi : bpv_Ti N rows ≤ (N + 1) * (16 * N + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    have hI := tpuv_ex_iL (C := tpuv_u c) (K := List.replicate k true) N rows R 0 [] hrows
      (by omega)
    set a := tpuv_s rows R + 0 with ha
    have hF := msv_ex_fin (bpv_rest rows R) (List.replicate k true)
      ((enc (bpv_U rows R)).reverse ++ []) c a
    have hEU := bpv_enc_length (bpv_U rows R)
    have haN : a ≤ N := by omega
    have hsq : a * (8 * a + 7) ≤ (N + 1) * (8 * N + 10) := Nat.mul_le_mul (by omega) (by omega)
    have hP : ExecLe msv_oB (bpv_st R (enc rows) (tpuv_u c) [] (List.replicate (k + 1) true) [])
        (if a * a ≤ c then
          .norm (bpv_st (bpv_rest rows R) (enc (bpv_U rows R)) (tpuv_u (c - a * a)) []
            (List.replicate k true) [])
          else .halt false)
        ((N + 1) * (24 * N + 40) + 30 * N + 30) := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate k true) rfl ?_
      rw [bpv_u10]
      refine ((hI.seq_norm hF).cast (by simp) ?_)
      simp only [List.append_nil, List.length_reverse] at *
      nlinarith
    have ha' : a = tpuv_s rows R := by omega
    by_cases hr : a * a ≤ c
    · rw [if_pos hr] at hP
      have ih := msv_ex_oL N k (c - a * a) (bpv_U rows R) (bpv_rest rows R)
        (bpv_U_sep rows R hrows) (by omega)
      refine (ExecLe.loop_norm hP ih).cast ?_ le_rfl
      rw [ha'] at hr ⊢
      simp [msv_go, hr]
    · rw [if_neg hr] at hP
      refine (ExecLe.loop_halt hP).cast ?_ (by omega)
      rw [ha'] at hr
      simp [msv_go, hr]

/-! ## The whole verifier -/

def msv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq tpuv_c0 (.seq m2v_kr0 (.seq (move 2 3) msv_oL))))

/-- Time bound of the verifier. -/
def msv_Tver (n : ℕ) : ℕ :=
  (3 * n + 4) + (4 * n + 6) + (4 * n + 8) + (4 * n + 8) + (4 * n + 2) + msv_To n n

theorem msv_exec_ver (z : Str) :
    ExecLe msv_ver (init [z]).stk (.halt (msv_vres (dec z).1 (dec z).2)) (msv_Tver z.length) := by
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
  have hTo : msv_To z.length 0 ≤ msv_To z.length z.length :=
    Nat.mul_le_mul_right _ (by omega)
  unfold msv_vres msv_ver
  rcases hcw : (clauses w).reverse with _ | ⟨Jv, rr⟩
  · have h2 : σ₂ 2 = [] := by
      simp only [σ₂, update_self, trunc]
      rw [List.reverse_eq_nil_iff.1 hcw]; rfl
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.pop_nil h2 (ExecLe.halt false _)))).cast rfl ?_
    unfold msv_Tver; omega
  · have hcl : clauses w = rr.reverse ++ [Jv] := by
      rw [← List.reverse_reverse (clauses w), hcw]; simp
    set u := rr.reverse.flatMap (· ++ [sep])
    have htr : trunc w = u ++ (Jv ++ [sep]) := by simp [trunc, hcl, u]
    have hsep : sep ∉ Jv := sep_not_mem_clauses w Jv (by simp [hcl])
    have hu : u = [] ∨ ∃ u', u = u' ++ [sep] := by
      rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
      · left; simp only [u, h]; rfl
      · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u, h]; simp⟩
    have h2 : σ₂ 2 = false :: false :: (rc Jv.reverse ++ (u.flatMap ic).reverse) := by
      simp only [σ₂, update_self, htr, rc_eq]
      simp [List.flatMap_append, ic]
    set σ' := update σ₂ 2 (rc Jv.reverse ++ (u.flatMap ic).reverse)
    have hJ := tpuv_ex_cL u hu Jv.reverse σ' [] (by simpa using hsep) (by simp [σ'])
      (by simp [σ', σ₂, σ₁, he 4 (by decide)])
    have hJ0 : ExecLe tpuv_c0 σ₂ (.norm (update (update σ' 2 ((u.flatMap ic).reverse)) 4
        (tpuv_u Jv.reverse.length ++ []))) (4 * Jv.reverse.length + 6 + 1 + 1) :=
      ExecLe.pop_cons (b := false) h2 (ExecLe.pop_cons (b := false)
        (s := rc Jv.reverse ++ (u.flatMap ic).reverse) (by simp)
        (by simpa [σ', update_idem] using hJ))
    set σ₃ := update (update σ' 2 ((u.flatMap ic).reverse)) 4
        (tpuv_u Jv.reverse.length ++ [])
    have hul : u.length + Jv.length + 1 = (trunc w).length := by simp [htr]; omega
    rcases rr with _ | ⟨Kv, rr⟩
    · have h32 : σ₃ 2 = [] := by simp [σ₃, u]
      refine (hpre _ _ _ (hJ0.seq_norm (ExecLe.seq_halt (ExecLe.pop_nil h32
        (ExecLe.halt false _))))).cast rfl ?_
      simp only [List.length_reverse] at *
      unfold msv_Tver; omega
    · set u2 := rr.reverse.flatMap (· ++ [sep])
      have hu' : u = u2 ++ (Kv ++ [sep]) := by simp [u, u2]
      have hsepK : sep ∉ Kv := sep_not_mem_clauses w Kv (by simp [hcl])
      have hu2 : u2 = [] ∨ ∃ u', u2 = u' ++ [sep] := by
        rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
        · left; simp only [u2, h]; rfl
        · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u2, h]; simp⟩
      have h32 : σ₃ 2 = false :: false :: (rc Kv.reverse ++ (u2.flatMap ic).reverse) := by
        simp only [σ₃, update_self, update_of_ne (show (2 : ℕ) ≠ 4 by decide), hu', rc_eq]
        simp [List.flatMap_append, ic]
      set σ₄ := update σ₃ 2 (rc Kv.reverse ++ (u2.flatMap ic).reverse)
      have hK := m2v_ex_krL u2 hu2 Kv.reverse σ₄ 0 (by simpa using hsepK) (by simp [σ₄])
        (by simp [σ₄, σ₃, σ', σ₂, σ₁, he 10 (by decide)])
      have hK0 : ExecLe m2v_kr0 σ₃ (.norm (update (update σ₄ 2 ((u2.flatMap ic).reverse)) 10
          (List.replicate (Kv.reverse.length + 0) true))) (4 * Kv.reverse.length + 6 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h32 (ExecLe.pop_cons (b := false)
          (s := rc Kv.reverse ++ (u2.flatMap ic).reverse) (by simp)
          (by simpa [σ₄, update_idem] using hK))
      set σ₅ := update (update σ₄ 2 ((u2.flatMap ic).reverse)) 10
          (List.replicate (Kv.reverse.length + 0) true)
      have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₅ rfl
      have hσ : update (update σ₅ 2 []) 3 ((σ₅ 2).reverse ++ σ₅ 3) =
          bpv_st y (enc rr.reverse) (tpuv_u Jv.length) [] (List.replicate Kv.length true) [] := by
        funext j
        rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
          simp [σ₅, σ₄, σ₃, σ', σ₂, σ₁, bpv_st, he, u2, enc]
      rw [hσ] at hM
      have hsum := sum_length_le rr.reverse
      have hu2l : u2.length = (rr.reverse.map List.length).sum + rr.reverse.length := by
        rw [hsum]
      have hu'l : u.length = u2.length + Kv.length + 1 := by simp [hu']; omega
      have hR := msv_ex_oL z.length Kv.length Jv.length
        rr.reverse y (fun r hr => sep_not_mem_clauses w r (by rw [hcl]; exact List.mem_append_left _ (by simp [hr])))
        (by omega)
      refine (hpre _ _ _ (hJ0.seq_norm (hK0.seq_norm ((ExecLe.of hM).seq_norm hR)))).cast
        (by simp) ?_
      have hc : (u2.flatMap ic).length = 2 * u2.length := length_flatMap_ic u2
      have h52 : σ₅ 2 = (u2.flatMap ic).reverse := by simp [σ₅]
      have hk : msv_To z.length Kv.length ≤ msv_To z.length z.length :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [h52, List.length_reverse, hc, msv_Tver]
      omega

theorem msv_Tver_le (n : ℕ) : msv_Tver n ≤ tb 8 n := by
  unfold msv_Tver msv_To tb
  have h2 : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5 : 2 ^ 5 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e : (n + 2) ^ 8 = (n + 2) ^ 3 * (n + 2) ^ 5 := by ring
  have e3 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
  rw [e, e3]
  norm_num at h2 h5
  nlinarith

end Pnp.Karp.MinSumSq
