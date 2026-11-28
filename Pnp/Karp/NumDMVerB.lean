import Pnp.Karp.NumDMVerA

/-!
# Unary NUMERICAL 3DM ∈ NP: the verifier program, part B

A counting sub-pass (`ndv_iL`), the counter check (`ndv_ck`), the rotation of the three item
lists (`ndv_rot`), a pass (`ndv_pass`), the main loop (`ndv_oL`) and the whole verifier
(`ndv_ver`, `ndv_exec_ver`).

During the main loop the three lists are kept as: stack `3` the code of the current list,
stack `7` the reversed code of the next one, stack `9` the code of the last one.
-/

namespace Pnp.Karp.NumDM

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-! ## A counting sub-pass -/

def ndv_iB : Cmd := bpv_peek (.pop 0 bpv_cpL bpv_cpL (.seq tpuv_aL (.push 6 true)))

def ndv_iL : Cmd := .loop ndv_iB

theorem ndv_ex_iL {C K S7 S9 : Str} (N : ℕ) : ∀ (rows : List (List SatSym)) (R : Str)
    (a : ℕ) (B : Str) (n : ℕ), (∀ r ∈ rows, sep ∉ r) → ndv_sz rows ≤ N →
    ExecLe ndv_iL (ndv_st R (enc rows) C (tpuv_u a) K B (tpuv_u n) S7 [] S9 [])
      (.norm (ndv_st (bpv_rest rows R) [] C (tpuv_u (tpuv_s rows R + a)) K
        ((enc (bpv_U rows R)).reverse ++ B) (tpuv_u (ndv_cnt rows R + n)) S7 [] S9 []))
      (bpv_Ti N rows)
  | [], R, a, B, n, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [bpv_rest, tpuv_s, bpv_U, enc, ndv_cnt]) (by simp [bpv_Ti])
  | r :: rows, R, a, B, n, hrows, hN => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [ndv_sz, List.map_cons, List.sum_cons, List.length_cons] at hN
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne r rows
    have hT : bpv_Ti N (r :: rows) = (16 * N + 30) + bpv_Ti N rows := by
      simp [bpv_Ti]; ring
    rw [hT]
    rw [enc_cons] at hQ ⊢
    have hcp : ∀ R' : Str, ExecLe bpv_cpL
        (ndv_st R' (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a) K B (tpuv_u n) S7 []
          S9 [])
        (.norm (ndv_st R' (enc rows) C (tpuv_u a) K ((r.flatMap ic ++ [false, false]).reverse ++ B)
          (tpuv_u n) S7 [] S9 [])) (4 * r.length + 6) := by
      intro R'
      have h := bpv_ex_cpG r (ndv_st R' (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a)
        K B (tpuv_u n) S7 [] S9 []) (enc rows) B hr rfl rfl
      rwa [ndv_u3, ndv_u12] at h
    have hih : ∀ R' : Str, ndv_sz rows ≤ N := fun _ => by simp only [ndv_sz]; omega
    rcases R with _ | ⟨_ | _, R'⟩
    · have ih := ndv_ex_iL (C := C) (K := K) (S7 := S7) (S9 := S9) N rows [] a
        ((r.flatMap ic ++ [false, false]).reverse ++ B) n hrs (hih [])
      have hb := ExecLe.pop_nil (k := 0) (cn := bpv_cpL) (cf := bpv_cpL)
        (ct := .seq tpuv_aL (.push 6 true)) rfl (hcp [])
      refine (ExecLe.loop_norm (bpv_ex_peek hQ hb) ih).cast ?_ (by omega)
      simp [bpv_rest, tpuv_s, bpv_U, enc_cons, ndv_cnt]
    · have ih := ndv_ex_iL (C := C) (K := K) (S7 := S7) (S9 := S9) N rows R' a
        ((r.flatMap ic ++ [false, false]).reverse ++ B) n hrs (hih [])
      have hb := ExecLe.pop_cons (k := 0) (cn := bpv_cpL) (cf := bpv_cpL)
        (ct := .seq tpuv_aL (.push 6 true)) (b := false) (s := R')
        (σ := ndv_st (false :: R') (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a) K B
          (tpuv_u n) S7 [] S9 [])
        rfl (by rw [ndv_u0]; exact hcp R')
      refine (ExecLe.loop_norm (bpv_ex_peek hQ hb) ih).cast ?_ (by omega)
      simp [bpv_rest, tpuv_s, bpv_U, enc_cons, ndv_cnt]
    · have ih := ndv_ex_iL (C := C) (K := K) (S7 := S7) (S9 := S9) N rows R' (r.length + a) B
        (n + 1) hrs (hih [])
      have ha := tpuv_ex_aG r (ndv_st R' (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a)
        K B (tpuv_u n) S7 [] S9 []) (enc rows) (tpuv_u a) hr rfl rfl
      rw [ndv_u3, ndv_u5, tpuv_u_add] at ha
      have hp : ExecLe (.push 6 true) (ndv_st R' (enc rows) C (tpuv_u (r.length + a)) K B
          (tpuv_u n) S7 [] S9 [])
          (.norm (ndv_st R' (enc rows) C (tpuv_u (r.length + a)) K B (tpuv_u (n + 1)) S7 [] S9 []))
          1 :=
        (ExecLe.push 6 true _).cast (by
          rw [ndv_u6]; congr 2) le_rfl
      have hb := ExecLe.pop_cons (k := 0) (cn := bpv_cpL) (cf := bpv_cpL)
        (ct := .seq tpuv_aL (.push 6 true)) (b := true) (s := R')
        (σ := ndv_st (true :: R') (r.flatMap ic ++ false :: false :: enc rows) C (tpuv_u a) K B
          (tpuv_u n) S7 [] S9 [])
        rfl (by rw [ndv_u0, if_pos rfl]; exact ha.seq_norm hp)
      refine (ExecLe.loop_norm (bpv_ex_peek hQ hb) ih).cast ?_ (by omega)
      · simp only [bpv_rest, tpuv_s, bpv_U, ndv_cnt, List.headD_cons, if_true, List.tail_cons]
        congr 3 <;> omega


/-! ## The counter check, the rotation, the final sum check -/

def ndv_ck : Cmd := .pop 6 .skip (.halt false) (.pop 6 .skip (.halt false) (.halt false))

theorem ndv_ex_ck (R Q C A K B S7 S8 S9 S11 : Str) (n : ℕ) :
    ExecLe ndv_ck (ndv_st R Q C A K B (tpuv_u n) S7 S8 S9 S11)
      (if decide (n ≤ 1) then .norm (ndv_st R Q C A K B [] S7 S8 S9 S11) else .halt false) 3 := by
  rcases n with _ | _ | n
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [tpuv_u]) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := []) rfl ?_
    rw [ndv_u6, if_pos rfl]
    exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := tpuv_u (n + 1)) (by simp [ndv_st, tpuv_u,
      List.replicate_succ]) ?_
    rw [ndv_u6, if_pos rfl]
    refine (ExecLe.pop_cons (b := true) (s := tpuv_u n) (by simp [ndv_st, tpuv_u,
      List.replicate_succ]) (ExecLe.halt false _)).cast (by simp) (by omega)

def ndv_rot : Cmd := .seq (move 7 3) (.seq (move 9 7) (move 12 9))

theorem ndv_ex_rot (R C A K B N S7 S9 : Str) :
    ExecLe ndv_rot (ndv_st R [] C A K B N S7 [] S9 [])
      (.norm (ndv_st R S7.reverse C A K [] N S9.reverse [] B.reverse []))
      (2 * (S7.length + S9.length + B.length) + 6) := by
  have h1 := exec_move (a := 7) (b := 3) (by decide) S7 (ndv_st R [] C A K B N S7 [] S9 []) rfl
  rw [ndv_u7, ndv_u3] at h1
  have h2 := exec_move (a := 9) (b := 7) (by decide) S9
    (ndv_st R (S7.reverse ++ []) C A K B N [] [] S9 []) rfl
  rw [ndv_u9, ndv_u7] at h2
  have h3 := exec_move (a := 12) (b := 9) (by decide) B
    (ndv_st R (S7.reverse ++ []) C A K B N (S9.reverse ++ []) [] [] []) rfl
  rw [ndv_u12, ndv_u9] at h3
  refine ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm (ExecLe.of h3))).cast ?_ (by omega)
  simp [ndv_st]

theorem ndv_av_fin : kv_av ndv_F tpv_fin = true := by decide

theorem ndv_ex_fin (R C A K B N S7 S8 S9 S11 : Str) :
    ExecLe tpv_fin (ndv_st R [] C A K B N S7 S8 S9 S11)
      (if kv_leF true A C && kv_leF true C A then
        .norm (ndv_st R B.reverse C [] K [] N S7 S8 S9 S11) else .halt false)
      (20 * (A.length + C.length) + 2 * B.length + 30) := by
  have h := kv_mix_le (ndv_st R [] C A K B N S7 S8 S9 S11) (tpv_ex_fin R C A K B) ndv_av_fin
  rw [ndv_mix] at h
  refine h.cast ?_ le_rfl
  split_ifs
  · simp only [kv_rmap]; rw [ndv_mix]
  · rfl

/-- Sequencing after a step that either continues or halts with `false`. -/
theorem ndv_seqIf {c d : Cmd} {σ σ' : ℕ → Str} {b : Bool} {r : Res} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (if b then .norm σ' else .halt false) T₁) (h2 : ExecLe d σ' r T₂) :
    ExecLe (.seq c d) σ (if b then r else .halt false) (T₁ + T₂) := by
  cases b
  · exact (ExecLe.seq_halt h1).cast rfl (by omega)
  · exact h1.seq_norm h2

/-! ## A pass -/

def ndv_pass : Cmd :=
  .seq ndv_iL (.seq ndv_ck (.seq ndv_rot (.seq ndv_iL (.seq ndv_ck (.seq ndv_rot
    (.seq ndv_iL (.seq ndv_ck (.seq tpv_fin (.seq (move 3 12) ndv_rot)))))))))

/-- Time bound of a pass. -/
def ndv_Tp (N : ℕ) : ℕ := 3 * ((N + 1) * (16 * N + 30)) + 64 * N + 64

theorem ndv_ex_pass {K : Str} {c : ℕ} (N : ℕ) (hc : c ≤ N) (W X Y : List (List SatSym))
    (R : Str) (hW : ∀ r ∈ W, sep ∉ r) (hX : ∀ r ∈ X, sep ∉ r) (hY : ∀ r ∈ Y, sep ∉ r)
    (hN : ndv_sz W + ndv_sz X + ndv_sz Y ≤ N) :
    ExecLe ndv_pass (ndv_st R (enc W) (tpuv_u c) [] K [] [] (enc X).reverse [] (enc Y) [])
      (if decide (ndv_cnt W R ≤ 1) && (decide (ndv_cnt X (bpv_rest W R) ≤ 1) &&
        (decide (ndv_cnt Y (bpv_rest X (bpv_rest W R)) ≤ 1) &&
        decide (tpuv_s Y (bpv_rest X (bpv_rest W R)) + (tpuv_s X (bpv_rest W R) + tpuv_s W R)
          = c))) then
        .norm (ndv_st (bpv_rest Y (bpv_rest X (bpv_rest W R))) (enc (bpv_U W R)) (tpuv_u c) [] K
          [] [] (enc (bpv_U X (bpv_rest W R))).reverse []
          (enc (bpv_U Y (bpv_rest X (bpv_rest W R)))) [])
        else .halt false) (ndv_Tp N) := by
  set R1 := bpv_rest W R
  set R2 := bpv_rest X R1
  set R3 := bpv_rest Y R2
  set W' := bpv_U W R
  set X' := bpv_U X R1
  set Y' := bpv_U Y R2
  have iW := ndv_ex_iL (C := tpuv_u c) (K := K) (S7 := (enc X).reverse) (S9 := enc Y) N W R 0 []
    0 hW (by omega)
  have cW := ndv_ex_ck R1 [] (tpuv_u c) (tpuv_u (tpuv_s W R + 0)) K ((enc W').reverse ++ [])
    (enc X).reverse [] (enc Y) [] (ndv_cnt W R + 0)
  have rW := ndv_ex_rot R1 (tpuv_u c) (tpuv_u (tpuv_s W R + 0)) K ((enc W').reverse ++ []) []
    (enc X).reverse (enc Y)
  simp only [List.reverse_reverse, List.append_nil, Nat.add_zero] at iW cW rW
  have iX := ndv_ex_iL (C := tpuv_u c) (K := K) (S7 := (enc Y).reverse) (S9 := enc W') N X R1
    (tpuv_s W R) [] 0 hX (by omega)
  have cX := ndv_ex_ck R2 [] (tpuv_u c) (tpuv_u (tpuv_s X R1 + tpuv_s W R)) K
    ((enc X').reverse ++ []) (enc Y).reverse [] (enc W') [] (ndv_cnt X R1 + 0)
  have rX := ndv_ex_rot R2 (tpuv_u c) (tpuv_u (tpuv_s X R1 + tpuv_s W R)) K
    ((enc X').reverse ++ []) [] (enc Y).reverse (enc W')
  simp only [List.reverse_reverse, List.append_nil, Nat.add_zero] at iX cX rX
  have iY := ndv_ex_iL (C := tpuv_u c) (K := K) (S7 := (enc W').reverse) (S9 := enc X') N Y R2
    (tpuv_s X R1 + tpuv_s W R) [] 0 hY (by omega)
  have cY := ndv_ex_ck R3 [] (tpuv_u c) (tpuv_u (tpuv_s Y R2 + (tpuv_s X R1 + tpuv_s W R))) K
    ((enc Y').reverse ++ []) (enc W').reverse [] (enc X') [] (ndv_cnt Y R2 + 0)
  have fY := ndv_ex_fin R3 (tpuv_u c) (tpuv_u (tpuv_s Y R2 + (tpuv_s X R1 + tpuv_s W R))) K
    ((enc Y').reverse ++ []) [] (enc W').reverse [] (enc X') []
  rw [tpuv_eq_u] at fY
  simp only [List.reverse_reverse, List.append_nil, Nat.add_zero] at iY cY fY
  have mY : ExecLe (move 3 12)
      (ndv_st R3 (enc Y') (tpuv_u c) [] K [] [] (enc W').reverse [] (enc X') [])
      (.norm (ndv_st R3 [] (tpuv_u c) [] K ((enc Y').reverse ++ []) [] (enc W').reverse []
        (enc X') [])) (2 * (enc Y').length + 2) :=
    (ExecLe.of (exec_move (a := 3) (b := 12) (by decide) (enc Y')
      (ndv_st R3 (enc Y') (tpuv_u c) [] K [] [] (enc W').reverse [] (enc X') []) rfl)).cast
      (by rw [ndv_u3, ndv_u12]; rfl) le_rfl
  have rY := ndv_ex_rot R3 (tpuv_u c) [] K ((enc Y').reverse ++ []) [] (enc W').reverse (enc X')
  simp only [List.reverse_reverse, List.append_nil] at mY rY
  have h := iW.seq_norm (ndv_seqIf cW (rW.seq_norm (iX.seq_norm (ndv_seqIf cX (rX.seq_norm
    (iY.seq_norm (ndv_seqIf cY (ndv_seqIf fY (mY.seq_norm rY)))))))))
  refine h.cast ?_ ?_
  · cases decide (ndv_cnt W R ≤ 1) <;> cases decide (ndv_cnt X R1 ≤ 1) <;>
      cases decide (ndv_cnt Y R2 ≤ 1) <;>
      cases decide (tpuv_s Y R2 + (tpuv_s X R1 + tpuv_s W R) = c) <;> rfl
  · have hsW := tpuv_s_le W R
    have hsX := tpuv_s_le X R1
    have hsY := tpuv_s_le Y R2
    have uW : ndv_sz W' ≤ ndv_sz W := bpv_U_size W R
    have uX : ndv_sz X' ≤ ndv_sz X := bpv_U_size X R1
    have uY : ndv_sz Y' ≤ ndv_sz Y := bpv_U_size Y R2
    have eW := bpv_enc_length W
    have eX := bpv_enc_length X
    have eY := bpv_enc_length Y
    have eW' := bpv_enc_length W'
    have eX' := bpv_enc_length X'
    have eY' := bpv_enc_length Y'
    have tW : bpv_Ti N W ≤ (N + 1) * (16 * N + 30) :=
      Nat.mul_le_mul_right _ (by simp only [ndv_sz] at hN; omega)
    have tX : bpv_Ti N X ≤ (N + 1) * (16 * N + 30) :=
      Nat.mul_le_mul_right _ (by simp only [ndv_sz] at hN; omega)
    have tY : bpv_Ti N Y ≤ (N + 1) * (16 * N + 30) :=
      Nat.mul_le_mul_right _ (by simp only [ndv_sz] at hN; omega)
    simp only [ndv_sz, List.length_reverse, tpuv_u_length, ndv_Tp] at *
    omega

/-! ## The main loop -/

def ndv_oB : Cmd :=
  .pop 10 (.pop 3 (.pop 7 (.pop 9 (.halt true) (.halt false) (.halt false)) (.halt false)
    (.halt false)) (.halt false) (.halt false)) (.halt false) ndv_pass

def ndv_oL : Cmd := .loop ndv_oB

/-- Time bound of the main loop. -/
def ndv_To (N k : ℕ) : ℕ := (k + 1) * (ndv_Tp N + 2)

theorem ndv_enc_nil_iff (L : List (List SatSym)) : enc L = [] ↔ L = [] := by
  rcases L with _ | ⟨r, L⟩
  · simp [enc]
  · obtain ⟨x, Q', h⟩ := kv_enc_ne r L
    simp [h]

theorem ndv_and4 (a b c d e : Bool) :
    (a && (b && (c && (d && e)))) = ((a && (b && (c && d))) && e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem ndv_ex_oL {c : ℕ} (N : ℕ) (hc : c ≤ N) : ∀ (k : ℕ) (W X Y : List (List SatSym))
    (R : Str), (∀ r ∈ W, sep ∉ r) → (∀ r ∈ X, sep ∉ r) → (∀ r ∈ Y, sep ∉ r) →
    ndv_sz W + ndv_sz X + ndv_sz Y ≤ N →
    ExecLe ndv_oL (ndv_st R (enc W) (tpuv_u c) [] (List.replicate k true) [] []
      (enc X).reverse [] (enc Y) [])
      (.halt (ndv_go c k W X Y R)) (ndv_To N k)
  | 0, W, X, Y, R, _, _, _, _ => by
    have h : ExecLe (Cmd.pop 3 (.pop 7 (.pop 9 (.halt true) (.halt false) (.halt false))
        (.halt false) (.halt false)) (.halt false) (.halt false))
        (ndv_st R (enc W) (tpuv_u c) [] (List.replicate 0 true) [] [] (enc X).reverse []
          (enc Y) []) (.halt (ndv_go c 0 W X Y R)) 4 := by
      rcases W with _ | ⟨r, W⟩
      · rcases X with _ | ⟨r, X⟩
        · rcases Y with _ | ⟨r, Y⟩
          · exact (ExecLe.pop_nil rfl (ExecLe.pop_nil rfl (ExecLe.pop_nil rfl
              (ExecLe.halt true _)))).cast (by simp [ndv_go]) (by omega)
          · obtain ⟨x, Q', hQ⟩ := kv_enc_ne r Y
            refine (ExecLe.pop_nil rfl (ExecLe.pop_nil rfl (ExecLe.pop_cons (r := .halt false)
              (T := 1) (b := x) (s := Q') (by simpa [ndv_st] using hQ) ?_))).cast
              (by simp [ndv_go]) (by omega)
            cases x <;> exact ExecLe.halt false _
        · have hne : (enc (r :: X)).reverse ≠ [] := by
            rw [Ne, List.reverse_eq_nil_iff, ndv_enc_nil_iff]; simp
          obtain ⟨x, Q', hQ⟩ := List.exists_cons_of_ne_nil hne
          refine (ExecLe.pop_nil rfl (ExecLe.pop_cons (r := .halt false)
            (T := 1) (b := x) (s := Q') (by simpa [ndv_st] using hQ) ?_)).cast
            (by simp [ndv_go]) (by omega)
          cases x <;> exact ExecLe.halt false _
      · obtain ⟨x, Q', hQ⟩ := kv_enc_ne r W
        refine (ExecLe.pop_cons (r := .halt false) (T := 1) (b := x) (s := Q')
          (by simpa [ndv_st] using hQ) ?_).cast (by simp [ndv_go]) (by omega)
        cases x <;> exact ExecLe.halt false _
    exact (ExecLe.loop_halt (ExecLe.pop_nil rfl h)).cast rfl
      (by unfold ndv_To ndv_Tp; nlinarith)
  | k + 1, W, X, Y, R, hW, hX, hY, hN => by
    have hP := ndv_ex_pass (K := List.replicate k true) N hc W X Y R hW hX hY hN
    have hT : ndv_To N (k + 1) = (ndv_Tp N + 2) + ndv_To N k := by
      simp [ndv_To]; ring
    rw [hT]
    have hB : ExecLe ndv_oB (ndv_st R (enc W) (tpuv_u c) [] (List.replicate (k + 1) true) [] []
        (enc X).reverse [] (enc Y) [])
        (if decide (ndv_cnt W R ≤ 1) && (decide (ndv_cnt X (bpv_rest W R) ≤ 1) &&
          (decide (ndv_cnt Y (bpv_rest X (bpv_rest W R)) ≤ 1) &&
          decide (tpuv_s Y (bpv_rest X (bpv_rest W R)) + (tpuv_s X (bpv_rest W R) + tpuv_s W R)
            = c))) then
          .norm (ndv_st (bpv_rest Y (bpv_rest X (bpv_rest W R))) (enc (bpv_U W R)) (tpuv_u c) []
            (List.replicate k true) [] [] (enc (bpv_U X (bpv_rest W R))).reverse []
            (enc (bpv_U Y (bpv_rest X (bpv_rest W R)))) [])
          else .halt false) (ndv_Tp N + 1) := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate k true) rfl ?_
      rw [ndv_u10, if_pos rfl]
      exact hP
    cases hb : (decide (ndv_cnt W R ≤ 1) && (decide (ndv_cnt X (bpv_rest W R) ≤ 1) &&
        (decide (ndv_cnt Y (bpv_rest X (bpv_rest W R)) ≤ 1) &&
        decide (tpuv_s Y (bpv_rest X (bpv_rest W R)) + (tpuv_s X (bpv_rest W R) + tpuv_s W R)
          = c))))
    · rw [hb] at hB
      refine (ExecLe.loop_halt hB).cast ?_ (by omega)
      simp only [ndv_go]
      rw [ndv_and4, hb]; rfl
    · rw [hb] at hB
      have uW := bpv_U_size W R
      have uX := bpv_U_size X (bpv_rest W R)
      have uY := bpv_U_size Y (bpv_rest X (bpv_rest W R))
      have ih := ndv_ex_oL N hc k (bpv_U W R) (bpv_U X (bpv_rest W R))
        (bpv_U Y (bpv_rest X (bpv_rest W R))) (bpv_rest Y (bpv_rest X (bpv_rest W R)))
        (bpv_U_sep W R hW) (bpv_U_sep X _ hX) (bpv_U_sep Y _ hY)
        (by simp only [ndv_sz] at *; omega)
      refine (ExecLe.loop_norm hB ih).cast ?_ (by omega)
      simp only [ndv_go]
      rw [ndv_and4, hb]; rfl

end Pnp.Karp.NumDM
