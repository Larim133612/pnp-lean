import Pnp.Karp.MTspVerA

/-!
# TRAVELING SALESMAN with the triangle inequality ∈ NP: the whole verifier

The verifier of TRAVELING SALESMAN (`Pnp/Karp/TspVer.lean`, same certificate: `n` blocks of
`n` bits) with unary distances: instead of adding the binary value of each extracted chunk,
the loop body moves the codes of the chunk (two bits per symbol) onto the accumulator `P`
(`move 12 2`), and the final comparison `mtv_fc` checks `|P| ≤ 2 |H|` (`H` the budget row).
Before the main loop (right after the check `n ≥ 3`) the triangle check `mtv_tri`
(`Pnp/Karp/MTspVerA.lean`) runs.

* `mtv_ex_body`, `mtv_ex_mainL`: the main loop computes `mtv_mainF`;
* `mtv_exec_ver`: the program halts with `mtv_vres (dec z).1 (dec z).2` within `mtv_Tver |z|`.
-/

namespace Pnp.Karp.MTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Tsp

/-! ## The final comparison -/

def mtv_fcD : Cmd := .pop 2 (.halt true) (.pop 2 (.halt true) .skip .skip)
  (.pop 2 (.halt true) .skip .skip)

def mtv_fc : Cmd := .loop (.pop 14 (.pop 2 (.halt true) (.halt false) (.halt false)) mtv_fcD mtv_fcD)

theorem mtv_ex_fc : ∀ (H A : Str) (s : hv_HS), s.H = H → s.P = A →
    ExecLe mtv_fc s.st (.halt (decide (A.length ≤ 2 * H.length))) (4 * H.length + 4)
  | [], [], s, hH, hA => (ExecLe.loop_halt (ExecLe.pop_nil (k := 14) (by simpa using hH)
      (ExecLe.pop_nil (k := 2) (by simpa using hA) (ExecLe.halt true _)))).cast (by simp)
      (by simp)
  | [], a :: A, s, hH, hA => (ExecLe.loop_halt (ExecLe.pop_nil (k := 14) (by simpa using hH)
      (ExecLe.pop_same (k := 2) (b := a) (s := A) (by simpa using hA)
        (ExecLe.halt false _)))).cast (by simp) (by simp)
  | h :: H, [], s, hH, hA => (ExecLe.loop_halt (ExecLe.pop_same (k := 14) (b := h) (s := H)
      (by simpa using hH) (ExecLe.pop_nil (k := 2) (by simpa using hA)
        (ExecLe.halt true _)))).cast (by simp) (by simp)
  | h :: H, [a], s, hH, hA => (ExecLe.loop_halt (ExecLe.pop_same (k := 14) (b := h) (s := H)
      (by simpa using hH) (ExecLe.pop_same (k := 2) (b := a) (s := []) (by simpa using hA)
        (ExecLe.pop_nil (k := 2) (by simp) (ExecLe.halt true _))))).cast (by simp; omega)
      (by simp)
  | h :: H, a :: a' :: A, s, hH, hA => by
    have ih := mtv_ex_fc H A {s with H := H, P := A} rfl rfl
    have hb : ExecLe (.pop 14 (.pop 2 (.halt true) (.halt false) (.halt false)) mtv_fcD mtv_fcD)
        s.st (.norm {s with H := H, P := A}.st) 4 := by
      refine ExecLe.pop_same (k := 14) (b := h) (s := H) (by simpa using hH) ?_
      rw [hv_u14]
      refine ExecLe.pop_same (k := 2) (b := a) (s := a' :: A) (by simpa using hA) ?_
      rw [hv_u2]
      refine (ExecLe.pop_same (k := 2) (b := a') (s := A) (by simp) ?_).cast rfl le_rfl
      rw [hv_u2]
      exact (ExecLe.skip _).cast (by congr 1) (by omega)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [List.length_cons, Res.halt.injEq, decide_eq_decide]
    omega

/-! ## One step of the main loop -/

def mtv_body : Cmd :=
  .seq hv_takeN (.seq hv_permC (.seq tv_scan (.seq (move 12 2) (.seq (drain 6) (hv_mvo 7 6)))))

theorem mtv_ex_body (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : tv_Inv rows n s) :
    ExecLe mtv_body s.st
      (if hv_permOk s.X s.S then
        .norm {s with R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S, P := (tv_goE (hv_tk n s.R) rows s.X).flatMap ic ++ s.P}.st
      else .halt false) (tv_Tb n s.M.length (hv_Tsc n rows) 0) := by
  have h1 := hv_ex_takeN n s hi.hN hi.hK hi.hT hi.hY
  have h2 := hv_ex_permC {s with R := s.R.drop n, Y := hv_tk n s.R} hi.hXC hi.hF hi.hT
    (by simp [hi.hX, hi.hS])
  simp only at h2
  have h3 := tv_ex_scan rows n
    {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S} hsep hi.hM hi.hQ hi.hCC
    hi.hG hi.hT hi.hRF hi.hCT (by simp [hi.hX]) (by simp [hv_length_tk])
  simp only at h3
  set e := tv_goE (hv_tk n s.R) rows s.X
  have hel : e.length ≤ s.M.length := by rw [hi.hM]; exact tv_length_goE_enc _ _ _
  have hXC := hi.hXC
  have h4 : ExecLe (move 12 2)
      {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := (e.flatMap ic).reverse ++ s.XC}.st
      (.norm {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := [], P := e.flatMap ic ++ s.P}.st) (4 * s.M.length + 2) := by
    refine (ExecLe.of (exec_move (a := 12) (b := 2) (by decide) _ _ rfl)).cast ?_ ?_
    · simp only [hv_u12, hv_u2, hv_st12, hv_st2]
      congr 1; cases s; simp_all
    · simp only [hv_st12, hXC, List.append_nil, List.length_reverse, length_flatMap_ic]; omega
  have h5 := hv_ex_drain 6 {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := [], P := e.flatMap ic ++ s.P}.st
  simp only [hv_u6, hv_st6] at h5
  have h6 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := [], P := e.flatMap ic ++ s.P, X := []}.st (by simpa using hi.hT)
  simp only [hv_u6, hv_st6, hv_u7, hv_st7, List.append_nil] at h6
  have hTb : 10 * n + 8 + (12 * s.X.length + 10 + (5 * s.M.length + 26 * n + hv_Tsc n rows + 24 +
      (4 * s.M.length + 2 + (2 * s.X.length + 2 + (4 * (hv_tk n s.R).length + 4))))) ≤
      tv_Tb n s.M.length (hv_Tsc n rows) 0 := by
    simp only [tv_Tb, hv_length_tk, hi.hX]; omega
  by_cases hp : hv_permOk s.X s.S = true
  · rw [if_pos hp] at h2
    rw [if_pos hp]
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ hTb
    have hY := hi.hY
    congr 1; cases s; simp_all
  · rw [if_neg hp] at h2
    rw [if_neg hp]
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-! ## The main loop -/

def mtv_finB : Cmd := .seq (drain 0) (.seq (hv_mvo 8 0) (.seq mtv_body mtv_fc))

def mtv_mainL : Cmd := .loop (.pop 5 mtv_finB mtv_body mtv_body)

/-- What the main loop computes (`B`: the budget, `A`: the length of the accumulator). -/
def mtv_mainF (rows : List (List SatSym)) (n : ℕ) (Z : Str) (B : ℕ) :
    ℕ → Str → Str → Str → ℕ → Bool
  | 0, _, X, S, A => hv_permOk X S && decide (A + 2 * (tv_goE (hv_tk n Z) rows X).length ≤ 2 * B)
  | k + 1, R, X, S, A => hv_permOk X S &&
      mtv_mainF rows n Z B k (R.drop n) (hv_tk n R) (hv_orV X S)
        (A + 2 * (tv_goE (hv_tk n R) rows X).length)

theorem mtv_ex_mainL (rows : List (List SatSym)) (n Lr : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), tv_Inv rows n s → s.I = List.replicate k true → s.R.length ≤ Lr →
    s.Z.length = n →
    ExecLe mtv_mainL s.st (.halt (mtv_mainF rows n s.Z s.H.length k s.R s.X s.S s.P.length))
      ((k + 1) * (tv_Tb n s.M.length (hv_Tsc n rows) 0 + 1) + 2 * Lr + 4 * n +
        4 * s.H.length + 20)
  | 0, s, hi, hI, hR, hZ => by
    have h1 := hv_ex_drain 0 s.st
    simp only [hv_u0, hv_st0] at h1
    have h2 := hv_ex_mvo (a := 8) (b := 0) (by decide) (by decide) (by decide)
      {s with R := []}.st (by simpa using hi.hT)
    simp only [hv_u0, hv_st0, hv_u8, hv_st8, List.append_nil] at h2
    have hi' : tv_Inv rows n {s with R := s.Z, Z := []} := by
      obtain ⟨⟩ := hi; constructor <;> assumption
    have h3 := mtv_ex_body rows n hsep _ hi'
    simp only at h3
    set e := tv_goE (hv_tk n s.Z) rows s.X
    have h4 := mtv_ex_fc s.H (e.flatMap ic ++ s.P) {s with R := (s.Z).drop n, Z := [], X := hv_tk n s.Z, S := hv_orV s.X s.S, P := e.flatMap ic ++ s.P} rfl rfl
    have hfin : ExecLe mtv_finB s.st (.halt (mtv_mainF rows n s.Z s.H.length 0 s.R s.X s.S s.P.length))
        (2 * s.R.length + 2 + (4 * s.Z.length + 4 + (tv_Tb n s.M.length (hv_Tsc n rows) 0 +
          (4 * s.H.length + 4)))) := by
      simp only [mtv_mainF, mtv_finB]
      by_cases hc : hv_permOk s.X s.S = true
      · rw [if_pos hc] at h3
        refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ le_rfl
        simp only [hc, Bool.true_and, List.length_append, length_flatMap_ic, e, Res.halt.injEq,
          decide_eq_decide]
        omega
      · rw [if_neg hc] at h3
        exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast
          (by simp only [Bool.not_eq_true] at hc; rw [hc]; rfl) (by omega)
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) hfin)).cast rfl ?_
    simp only [hZ, Nat.zero_add, Nat.one_mul]; omega
  | k + 1, s, hi, hI, hR, hZ => by
    have hb := mtv_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [mtv_mainF]
    set e := tv_goE (hv_tk n s.R) rows s.X
    by_cases hc : hv_permOk s.X s.S = true
    · rw [if_pos hc] at hb
      have hi' : tv_Inv rows n
          {s with I := List.replicate k true, R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S, P := e.flatMap ic ++ s.P} := by
        obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := mtv_ex_mainL rows n Lr hsep k _ hi' rfl (by simp; omega) hZ
      simp only [List.length_append, length_flatMap_ic] at ih
      rw [hc, Bool.true_and]
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast
        (by rw [Nat.add_comm (2 * _)]) ?_
      simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      rw [Bool.eq_false_iff.mpr hc, Bool.false_and]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

end Pnp.Karp.MTsp
