import Pnp.Karp.BinPackUVer
import Pnp.Karp.RCS

/-!
# Unary RESOURCE CONSTRAINED SCHEDULING ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [Pv, Bv, Dv]`, values are row lengths, `Pnp/Karp/RCS.lean`) and a certificate
`y : List Bool`.

The certificate is as for unary BIN PACKING (`Pnp/Karp/BinPackUVer.lean`): one pass per time
slot (per symbol of `Dv`); in each pass one certificate bit is popped per still unscheduled task,
a set bit puts the task into the current slot.  In a pass the total requirement is accumulated in
unary on stack `5` (as `tpuv_iL`) and, in addition, one mark per selected task is pushed onto
stack `16`.  At the end of a pass (`rcv_fin`) the count (stack `16`) is compared with the
processor bound `P` (kept in unary on stack `17`), then the requirement with the resource bound
`B` (stack `4`, `bpv_fin`).

## Program (`rcv_ver`)

`phaseA`, `trimC 2`, `m2v_kr0` (marks of `Dv` on stack `10`), `tpuv_c0` (`tpuv_u |Bv|` on stack
`4`), `move 4 18`, `tpuv_c0` (`tpuv_u |Pv|` on stack `4`), `move 4 17`, `move 18 4`,
`move 2 3`, then the main loop `rcv_oL` (per mark: the pass `rcv_iL`, then `rcv_fin`).

The stacks `16`, `17` are outside the frame of the BIN PACKING sub-programs, which are lifted
with `kv_mix_le` (`rcv_lift`).
-/

namespace Pnp.Karp.RCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU Pnp.Karp.BinPackU

/-! ## Semantics -/

/-- The number of rows selected by `R`. -/
def rcv_c : List (List SatSym) → Str → ℕ
  | [], _ => 0
  | _ :: rs, R => (if R.headD false then 1 else 0) + rcv_c rs R.tail

theorem rcv_c_le : ∀ (rows : List (List SatSym)) (R : Str), rcv_c rows R ≤ rows.length
  | [], _ => by simp [rcv_c]
  | _ :: rs, R => by
    have := rcv_c_le rs R.tail
    simp only [rcv_c, List.length_cons]
    split_ifs <;> omega

/-- What the main loop computes (`p`: processors, `c`: resource bound, `k` passes, `rows`:
unscheduled tasks). -/
def rcv_go (p c : ℕ) : ℕ → List (List SatSym) → Str → Bool
  | 0, rows, _ => rows.isEmpty
  | k + 1, rows, R => (decide (rcv_c rows R ≤ p) && decide (tpuv_s rows R ≤ c)) &&
      rcv_go p c k (bpv_U rows R) (bpv_rest rows R)

/-- The answer of the verifier on `(w, y)`. -/
def rcv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | Dv :: Bv :: Pv :: rr => rcv_go Pv.length Bv.length Dv.length rr.reverse y
  | _ => false

/-! ## Stack layout -/

/-- The stacks of the main phase: `bpv_st` plus the count `X` (stack `16`) and `P` (stack `17`). -/
def rcv_st (R Q C A K B X P : Str) : ℕ → Str := fun j =>
  if j = 16 then X else if j = 17 then P else bpv_st R Q C A K B j

/-- The frame of the extra stacks. -/
def rcv_F : ℕ → Bool := fun j => decide (16 ≤ j)

def rcv_ρ (X P : Str) : ℕ → Str := fun j => if j = 16 then X else if j = 17 then P else []

theorem rcv_mix (R Q C A K B X P : Str) :
    kv_mix rcv_F (bpv_st R Q C A K B) (rcv_ρ X P) = rcv_st R Q C A K B X P := by
  funext j; simp only [kv_mix, rcv_F, rcv_ρ, rcv_st, bpv_st, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem rcv_lift {c : Cmd} (hc : kv_av rcv_F c = true) {R Q C A K B R' Q' C' A' K' B' : Str}
    {T : ℕ} (X P : Str) (h : ExecLe c (bpv_st R Q C A K B) (.norm (bpv_st R' Q' C' A' K' B')) T) :
    ExecLe c (rcv_st R Q C A K B X P) (.norm (rcv_st R' Q' C' A' K' B' X P)) T := by
  have := kv_mix_le (rcv_ρ X P) h hc
  simpa only [kv_rmap, rcv_mix] using this

local macro "rcv_stx" : tactic =>
  `(tactic| (funext j; simp only [rcv_st, bpv_st, update_apply]; split_ifs <;> simp_all))

section St
variable {R Q C A K B X P : Str}
theorem rcv_u0 (R' : Str) : update (rcv_st R Q C A K B X P) 0 R' = rcv_st R' Q C A K B X P := by
  rcv_stx
theorem rcv_u10 (K' : Str) : update (rcv_st R Q C A K B X P) 10 K' = rcv_st R Q C A K' B X P := by
  rcv_stx
theorem rcv_u16 (X' : Str) : update (rcv_st R Q C A K B X P) 16 X' = rcv_st R Q C A K B X' P := by
  rcv_stx
end St

theorem rcv_av_a : kv_av rcv_F tpuv_aL = true := by decide
theorem rcv_av_cp : kv_av rcv_F bpv_cpL = true := by decide
theorem rcv_av_fin : kv_av rcv_F bpv_fin = true := by decide

/-! ## A pass -/

def rcv_iB : Cmd := bpv_peek (.pop 0 bpv_cpL bpv_cpL (.seq tpuv_aL (.push 16 true)))

def rcv_iL : Cmd := .loop rcv_iB

theorem rcv_ex_iL {C K P : Str} (N : ℕ) : ∀ (rows : List (List SatSym)) (R : Str) (a x : ℕ)
    (B : Str), (∀ r ∈ rows, sep ∉ r) → (rows.map List.length).sum + rows.length ≤ N →
    ExecLe rcv_iL (rcv_st R (enc rows) C (tpuv_u a) K B (tpuv_u x) P)
      (.norm (rcv_st (bpv_rest rows R) [] C (tpuv_u (tpuv_s rows R + a)) K
        ((enc (bpv_U rows R)).reverse ++ B) (tpuv_u (rcv_c rows R + x)) P)) (bpv_Ti N rows)
  | [], R, a, x, B, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [bpv_rest, tpuv_s, rcv_c, bpv_U, enc]) (by simp [bpv_Ti])
  | r :: rows, R, a, x, B, hrows, hN => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hN
    obtain ⟨x', Q', hQ⟩ := kv_enc_ne r rows
    have hT : bpv_Ti N (r :: rows) = (16 * N + 30) + bpv_Ti N rows := by
      simp [bpv_Ti]; ring
    rw [hT]
    rw [enc_cons] at hQ ⊢
    rcases R with _ | ⟨_ | _, R'⟩
    · have ih := rcv_ex_iL (C := C) (K := K) (P := P) N rows [] a x
        ((r.flatMap ic ++ [false, false]).reverse ++ B) hrs (by omega)
      have hb := ExecLe.pop_nil (k := 0) (cn := bpv_cpL) (cf := bpv_cpL)
        (ct := .seq tpuv_aL (.push 16 true)) rfl
        (rcv_lift rcv_av_cp (tpuv_u x) P
          (bpv_ex_cp (R := []) (C := C) (K := K) (enc rows) r (tpuv_u a) B hr))
      refine (ExecLe.loop_norm (bpv_ex_peek hQ hb) ih).cast ?_ (by omega)
      simp [bpv_rest, tpuv_s, rcv_c, bpv_U, enc_cons]
    · have ih := rcv_ex_iL (C := C) (K := K) (P := P) N rows R' a x
        ((r.flatMap ic ++ [false, false]).reverse ++ B) hrs (by omega)
      have hb := ExecLe.pop_cons (k := 0) (cn := bpv_cpL) (cf := bpv_cpL)
        (ct := .seq tpuv_aL (.push 16 true)) (b := false) (s := R')
        (σ := rcv_st (false :: R') (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a) K B
          (tpuv_u x) P)
        rfl (by
          rw [rcv_u0]
          exact rcv_lift rcv_av_cp (tpuv_u x) P (bpv_ex_cp (enc rows) r (tpuv_u a) B hr))
      refine (ExecLe.loop_norm (bpv_ex_peek hQ hb) ih).cast ?_ (by omega)
      simp [bpv_rest, tpuv_s, rcv_c, bpv_U, enc_cons]
    · have ih := rcv_ex_iL (C := C) (K := K) (P := P) N rows R' (r.length + a) (x + 1) B hrs
        (by omega)
      have hA := rcv_lift rcv_av_a (tpuv_u x) P (tpuv_ex_a (R := R') (C := C) (K := K)
        (enc rows) r (tpuv_u a) B hr)
      have hPu : ExecLe (.push 16 true) (rcv_st R' (enc rows) C (tpuv_u r.length ++ tpuv_u a) K B
          (tpuv_u x) P)
          (.norm (rcv_st R' (enc rows) C (tpuv_u r.length ++ tpuv_u a) K B (tpuv_u (x + 1)) P))
          1 := by
        refine (ExecLe.push 16 true _).cast ?_ le_rfl
        rw [rcv_u16]
        congr 2
      have hb := ExecLe.pop_cons (k := 0) (cn := bpv_cpL) (cf := bpv_cpL)
        (ct := .seq tpuv_aL (.push 16 true)) (b := true) (s := R')
        (σ := rcv_st (true :: R') (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a) K B
          (tpuv_u x) P)
        rfl (by rw [rcv_u0, if_pos rfl]; exact hA.seq_norm hPu)
      rw [tpuv_u_add] at hb
      refine (ExecLe.loop_norm (bpv_ex_peek hQ hb) ih).cast ?_ (by omega)
      · simp only [bpv_rest, tpuv_s, rcv_c, bpv_U, List.headD_cons, if_true, List.tail_cons]
        try (congr 3 <;> omega)

/-! ## The end of a pass -/

def rcv_fin : Cmd := .seq (copyVia 17 13 15) (.seq (.push 14 true) (.seq (kv_cmpLoop 16 13 14)
  (.pop 14 (.halt false) (.halt false) bpv_fin)))

theorem rcv_ex_fin (R C A K B X P : Str) :
    ExecLe rcv_fin (rcv_st R [] C A K B X P)
      (if kv_leF true X P then
        (if kv_leF true A C then .norm (rcv_st R B.reverse C [] K [] [] P) else .halt false)
        else .halt false)
      (5 * P.length + 5 * (X.length + P.length) + 10 +
        (5 * C.length + 5 * (A.length + C.length) + 2 * B.length + 14)) := by
  set σ0 := rcv_st R [] C A K B X P
  set σ1 := update σ0 13 (σ0 17 ++ σ0 13)
  set σ2 := update σ1 14 (true :: σ1 14)
  have e1 := ExecLe.of (exec_copyVia (a := 17) (b := 13) (t := 15) (by decide) (by decide)
    (by decide) σ0 rfl)
  have hp := ExecLe.push 14 true σ1
  have e2 := jsv_ex_cmp (a := 16) (b := 13) (f := 14) (by decide) (by decide) (by decide) X P true
    σ2 (by simp [σ2, σ1, σ0, rcv_st]) (by simp [σ2, σ1, σ0, rcv_st, bpv_st])
    (by simp [σ2, σ1, σ0, rcv_st, bpv_st, CookLevin.fl])
  set σ3 := update (update (update σ2 16 []) 13 []) 14 (CookLevin.fl (kv_leF true X P))
  have e4 : (σ0 17).length = P.length := by simp [σ0, rcv_st]
  have e3 : update σ3 14 [] = rcv_st R [] C A K B [] P := by
    funext j
    rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
      simp [σ3, σ2, σ1, σ0, rcv_st, bpv_st]
  have hF := kv_mix_le (rcv_ρ [] P) (bpv_ex_fin R C A K B) rcv_av_fin
  refine (e1.seq_norm (hp.seq_norm (e2.seq_norm
    (T₂ := 5 * C.length + 5 * (A.length + C.length) + 2 * B.length + 14 + 1) ?_))).cast rfl
    (by rw [e4]; omega)
  cases hr : kv_leF true X P
  · exact (ExecLe.pop_nil (by simp [σ3, hr, CookLevin.fl]) (ExecLe.halt false _)).cast (by simp)
      (by omega)
  · refine ExecLe.pop_cons (b := true) (s := []) (by simp [σ3, hr, CookLevin.fl]) ?_
    rw [e3, ← rcv_mix]
    simp only [if_true]
    cases hr2 : kv_leF true A C
    · simp only [hr2, Bool.false_eq_true, if_false, kv_rmap] at hF ⊢
      exact hF
    · simp only [hr2, if_true, kv_rmap, rcv_mix] at hF ⊢
      exact hF

/-! ## The main loop -/

def rcv_pass : Cmd := .seq rcv_iL rcv_fin

def rcv_oB : Cmd :=
  .pop 10 (.pop 3 (.halt true) (.halt false) (.halt false)) rcv_pass rcv_pass

def rcv_oL : Cmd := .loop rcv_oB

/-- Cost of the main loop. -/
def rcv_To (N k : ℕ) : ℕ := (k + 1) * ((N + 1) * (16 * N + 30) + 60 * N + 60)

theorem rcv_ex_oL {p c : ℕ} (N : ℕ) (hp : p ≤ N) (hc : c ≤ N) : ∀ (k : ℕ)
    (rows : List (List SatSym)) (R : Str), (∀ r ∈ rows, sep ∉ r) →
    (rows.map List.length).sum + rows.length ≤ N →
    ExecLe rcv_oL (rcv_st R (enc rows) (tpuv_u c) [] (List.replicate k true) [] [] (tpuv_u p))
      (.halt (rcv_go p c k rows R)) (rcv_To N k)
  | 0, rows, R, _, _ => by
    have h : ExecLe (Cmd.pop 3 (.halt true) (.halt false) (.halt false))
        (rcv_st R (enc rows) (tpuv_u c) [] (List.replicate 0 true) [] [] (tpuv_u p))
        (.halt (rcv_go p c 0 rows R)) 2 := by
      rcases rows with _ | ⟨r, rows⟩
      · exact (ExecLe.pop_nil rfl (ExecLe.halt true _)).cast (by simp [rcv_go]) (by omega)
      · obtain ⟨x, Q', hQ⟩ := kv_enc_ne r rows
        refine (ExecLe.pop_cons (r := .halt false) (T := 1) (b := x) (s := Q') hQ ?_).cast
          (by simp [rcv_go]) (by omega)
        cases x <;> exact ExecLe.halt false _
    exact (ExecLe.loop_halt (ExecLe.pop_nil rfl h)).cast rfl (by unfold rcv_To; nlinarith)
  | k + 1, rows, R, hrows, hN => by
    have hT : rcv_To N (k + 1) = ((N + 1) * (16 * N + 30) + 60 * N + 60) + rcv_To N k := by
      simp [rcv_To]; ring
    rw [hT]
    have hA := tpuv_s_le rows R
    have hC := rcv_c_le rows R
    have hU := bpv_U_size rows R
    have hTi : bpv_Ti N rows ≤ (N + 1) * (16 * N + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    have hI := rcv_ex_iL (C := tpuv_u c) (K := List.replicate k true) (P := tpuv_u p) N rows R
      0 0 [] hrows (by omega)
    have hF := rcv_ex_fin (bpv_rest rows R) (tpuv_u c) (tpuv_u (tpuv_s rows R + 0))
      (List.replicate k true) ((enc (bpv_U rows R)).reverse ++ [])
      (tpuv_u (rcv_c rows R + 0)) (tpuv_u p)
    rw [tpuv_le_u, tpuv_le_u] at hF
    have hEU := bpv_enc_length (bpv_U rows R)
    have hP : ExecLe rcv_oB
        (rcv_st R (enc rows) (tpuv_u c) [] (List.replicate (k + 1) true) [] [] (tpuv_u p))
        (if decide (rcv_c rows R + 0 ≤ p) then
          (if decide (tpuv_s rows R + 0 ≤ c) then
            .norm (rcv_st (bpv_rest rows R) (enc (bpv_U rows R)) (tpuv_u c) []
              (List.replicate k true) [] [] (tpuv_u p))
          else .halt false) else .halt false)
        ((N + 1) * (16 * N + 30) + 60 * N + 60) := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate k true) rfl ?_
      rw [rcv_u10]
      refine ((hI.seq_norm hF).cast (by simp) ?_)
      simp only [List.append_nil, List.length_reverse, tpuv_u_length] at *
      omega
    cases hr : decide (rcv_c rows R + 0 ≤ p)
    · rw [hr] at hP
      exact (ExecLe.loop_halt hP).cast (by simp_all [rcv_go]) (by omega)
    · cases hr2 : decide (tpuv_s rows R + 0 ≤ c)
      · rw [hr, hr2] at hP
        exact (ExecLe.loop_halt hP).cast (by simp_all [rcv_go]) (by omega)
      · rw [hr, hr2] at hP
        have ih := rcv_ex_oL N hp hc k (bpv_U rows R) (bpv_rest rows R)
          (bpv_U_sep rows R hrows) (by omega)
        exact (ExecLe.loop_norm hP ih).cast (by simp_all [rcv_go]) le_rfl

/-! ## The whole verifier -/

def rcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq m2v_kr0 (.seq tpuv_c0 (.seq (move 4 18) (.seq tpuv_c0
    (.seq (move 4 17) (.seq (move 18 4) (.seq (move 2 3) rcv_oL))))))))

/-- Time bound of the verifier. -/
def rcv_Tver (n : ℕ) : ℕ := 60 * n + 80 + rcv_To n n

theorem rcv_exec_ver (z : Str) :
    ExecLe rcv_ver (init [z]).stk (.halt (rcv_vres (dec z).1 (dec z).2)) (rcv_Tver z.length) := by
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
  have hTo : rcv_To z.length 0 ≤ rcv_To z.length z.length :=
    Nat.mul_le_mul_right _ (by omega)
  unfold rcv_vres rcv_ver
  rcases hcw : (clauses w).reverse with _ | ⟨Dv, rr⟩
  · have h2 : σ₂ 2 = [] := by
      simp only [σ₂, update_self, trunc]
      rw [List.reverse_eq_nil_iff.1 hcw]; rfl
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.pop_nil h2 (ExecLe.halt false _)))).cast rfl ?_
    unfold rcv_Tver; omega
  · have hcl : clauses w = rr.reverse ++ [Dv] := by
      rw [← List.reverse_reverse (clauses w), hcw]; simp
    set u := rr.reverse.flatMap (· ++ [sep])
    have htr : trunc w = u ++ (Dv ++ [sep]) := by simp [trunc, hcl, u]
    have hsep : sep ∉ Dv := sep_not_mem_clauses w Dv (by simp [hcl])
    have hu : u = [] ∨ ∃ u', u = u' ++ [sep] := by
      rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
      · left; simp only [u, h]; rfl
      · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u, h]; simp⟩
    have h2 : σ₂ 2 = false :: false :: (rc Dv.reverse ++ (u.flatMap ic).reverse) := by
      simp only [σ₂, update_self, htr, rc_eq]
      simp [List.flatMap_append, ic]
    set σ' := update σ₂ 2 (rc Dv.reverse ++ (u.flatMap ic).reverse)
    have hK := m2v_ex_krL u hu Dv.reverse σ' 0 (by simpa using hsep) (by simp [σ'])
      (by simp [σ', σ₂, σ₁, he 10 (by decide)])
    have hK0 : ExecLe m2v_kr0 σ₂ (.norm (update (update σ' 2 ((u.flatMap ic).reverse)) 10
        (List.replicate (Dv.reverse.length + 0) true))) (4 * Dv.reverse.length + 6 + 1 + 1) :=
      ExecLe.pop_cons (b := false) h2 (ExecLe.pop_cons (b := false)
        (s := rc Dv.reverse ++ (u.flatMap ic).reverse) (by simp)
        (by simpa [σ', update_idem] using hK))
    set σ₃ := update (update σ' 2 ((u.flatMap ic).reverse)) 10
        (List.replicate (Dv.reverse.length + 0) true)
    have hul : u.length + Dv.length + 1 = (trunc w).length := by simp [htr]; omega
    rcases rr with _ | ⟨Bv, rr⟩
    · have h32 : σ₃ 2 = [] := by simp [σ₃, u]
      refine (hpre _ _ _ (hK0.seq_norm (ExecLe.seq_halt (ExecLe.pop_nil h32
        (ExecLe.halt false _))))).cast rfl ?_
      simp only [List.length_reverse] at *
      unfold rcv_Tver; omega
    · set u2 := rr.reverse.flatMap (· ++ [sep])
      have hu' : u = u2 ++ (Bv ++ [sep]) := by simp [u, u2]
      have hsepB : sep ∉ Bv := sep_not_mem_clauses w Bv (by simp [hcl])
      have hu2 : u2 = [] ∨ ∃ u', u2 = u' ++ [sep] := by
        rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
        · left; simp only [u2, h]; rfl
        · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u2, h]; simp⟩
      have h32 : σ₃ 2 = false :: false :: (rc Bv.reverse ++ (u2.flatMap ic).reverse) := by
        simp only [σ₃, update_self, update_of_ne (show (2 : ℕ) ≠ 10 by decide), hu', rc_eq]
        simp [List.flatMap_append, ic]
      set σ₄ := update σ₃ 2 (rc Bv.reverse ++ (u2.flatMap ic).reverse)
      have hC := tpuv_ex_cL u2 hu2 Bv.reverse σ₄ [] (by simpa using hsepB) (by simp [σ₄])
        (by simp [σ₄, σ₃, σ', σ₂, σ₁, he 4 (by decide)])
      have hC0 : ExecLe tpuv_c0 σ₃ (.norm (update (update σ₄ 2 ((u2.flatMap ic).reverse)) 4
          (tpuv_u Bv.reverse.length ++ []))) (4 * Bv.reverse.length + 6 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h32 (ExecLe.pop_cons (b := false)
          (s := rc Bv.reverse ++ (u2.flatMap ic).reverse) (by simp)
          (by simpa [σ₄, update_idem] using hC))
      set σ₅ := update (update σ₄ 2 ((u2.flatMap ic).reverse)) 4
          (tpuv_u Bv.reverse.length ++ [])
      have hM1 := exec_move (a := 4) (b := 18) (by decide) _ σ₅ rfl
      set σ₆ := update (update σ₅ 4 []) 18 ((σ₅ 4).reverse ++ σ₅ 18)
      have hu'l : u.length = u2.length + Bv.length + 1 := by simp [hu']; omega
      have h54 : (σ₅ 4).length = Bv.length := by simp [σ₅, tpuv_u_length]
      have h62e : σ₆ 2 = (u2.flatMap ic).reverse := by simp [σ₆, σ₅]
      rcases rr with _ | ⟨Pv, rr⟩
      · have h62 : σ₆ 2 = [] := by rw [h62e]; simp [u2]
        refine (hpre _ _ _ (hK0.seq_norm (hC0.seq_norm ((ExecLe.of hM1).seq_norm
          (ExecLe.seq_halt (ExecLe.pop_nil h62 (ExecLe.halt false _))))))).cast rfl ?_
        simp only [List.length_reverse, h54] at *
        unfold rcv_Tver; omega
      · set u3 := rr.reverse.flatMap (· ++ [sep])
        have hu2' : u2 = u3 ++ (Pv ++ [sep]) := by simp [u2, u3]
        have hsepP : sep ∉ Pv := sep_not_mem_clauses w Pv (by simp [hcl])
        have hu3 : u3 = [] ∨ ∃ u', u3 = u' ++ [sep] := by
          rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
          · left; simp only [u3, h]; rfl
          · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u3, h]; simp⟩
        have h62 : σ₆ 2 = false :: false :: (rc Pv.reverse ++ (u3.flatMap ic).reverse) := by
          rw [h62e, hu2', rc_eq]
          simp [List.flatMap_append, ic]
        set σ₇ := update σ₆ 2 (rc Pv.reverse ++ (u3.flatMap ic).reverse)
        have hP := tpuv_ex_cL u3 hu3 Pv.reverse σ₇ [] (by simpa using hsepP) (by simp [σ₇])
          (by simp [σ₇, σ₆])
        have hP0 : ExecLe tpuv_c0 σ₆ (.norm (update (update σ₇ 2 ((u3.flatMap ic).reverse)) 4
            (tpuv_u Pv.reverse.length ++ []))) (4 * Pv.reverse.length + 6 + 1 + 1) :=
          ExecLe.pop_cons (b := false) h62 (ExecLe.pop_cons (b := false)
            (s := rc Pv.reverse ++ (u3.flatMap ic).reverse) (by simp)
            (by simpa [σ₇, update_idem] using hP))
        set σ₈ := update (update σ₇ 2 ((u3.flatMap ic).reverse)) 4
            (tpuv_u Pv.reverse.length ++ [])
        have hM2 := exec_move (a := 4) (b := 17) (by decide) _ σ₈ rfl
        set σ₉ := update (update σ₈ 4 []) 17 ((σ₈ 4).reverse ++ σ₈ 17)
        have hM3 := exec_move (a := 18) (b := 4) (by decide) _ σ₉ rfl
        set σ₁₀ := update (update σ₉ 18 []) 4 ((σ₉ 18).reverse ++ σ₉ 4)
        have hM4 := exec_move (a := 2) (b := 3) (by decide) _ σ₁₀ rfl
        have hσ : update (update σ₁₀ 2 []) 3 ((σ₁₀ 2).reverse ++ σ₁₀ 3) =
            rcv_st y (enc rr.reverse) (tpuv_u Bv.length) [] (List.replicate Dv.length true) []
              [] (tpuv_u Pv.length) := by
          funext j
          rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
            simp [σ₁₀, σ₉, σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ', σ₂, σ₁, rcv_st, bpv_st, he, u3, enc,
              tpuv_u_rev]
        rw [hσ] at hM4
        have hsum := sum_length_le rr.reverse
        have hu3l : u3.length = (rr.reverse.map List.length).sum + rr.reverse.length := by
          rw [hsum]
        have hu2l : u2.length = u3.length + Pv.length + 1 := by simp [hu2']; omega
        have hR := rcv_ex_oL (p := Pv.length) (c := Bv.length) z.length (by omega) (by omega)
          Dv.length rr.reverse y (fun r hr => sep_not_mem_clauses w r (by
            rw [hcl]; exact List.mem_append_left _ (by simp [hr]))) (by omega)
        refine (hpre _ _ _ (hK0.seq_norm (hC0.seq_norm ((ExecLe.of hM1).seq_norm
          (hP0.seq_norm ((ExecLe.of hM2).seq_norm ((ExecLe.of hM3).seq_norm
            ((ExecLe.of hM4).seq_norm hR)))))))).cast (by simp) ?_
        have hc : (u3.flatMap ic).length = 2 * u3.length := length_flatMap_ic u3
        have h84 : (σ₈ 4).length = Pv.length := by simp [σ₈, tpuv_u_length]
        have h918 : (σ₉ 18).length = Bv.length := by
          simp [σ₉, σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ', σ₂, σ₁, he 18 (by decide), tpuv_u_length]
        have h102 : σ₁₀ 2 = (u3.flatMap ic).reverse := by simp [σ₁₀, σ₉, σ₈]
        have hk : rcv_To z.length Dv.length ≤ rcv_To z.length z.length :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [h102, List.length_reverse, hc, h54, h84, h918, rcv_Tver]
        omega

theorem rcv_Tver_le (n : ℕ) : rcv_Tver n ≤ tb 8 n := by
  unfold rcv_Tver rcv_To tb
  have h4 : 2 ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e : (n + 2) ^ 8 = (n + 2) ^ 4 * (n + 2) ^ 4 := by ring
  have e4 : (n + 2) ^ 4 = (n + 2) * (n + 2) * (n + 2) * (n + 2) := by ring
  have h1 : 60 * n + 80 + (n + 1) * ((n + 1) * (16 * n + 30) + 60 * n + 60) ≤
      (n + 2) ^ 4 * 16 := by
    rw [e4]; nlinarith [Nat.zero_le (n * n * n * n), Nat.zero_le (n * n * n), Nat.zero_le (n * n)]
  rw [e]
  exact h1.trans (Nat.mul_le_mul_left _ (by simpa using h4))

end Pnp.Karp.RCS
