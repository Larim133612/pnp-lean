import Pnp.Karp.BTsp
import Pnp.Karp.TspVer

/-!
# BOTTLENECK TRAVELING SALESMAN ∈ NP: the verifier program

The verifier of TRAVELING SALESMAN (`Pnp/Karp/TspVer.lean`, same certificate: `n` blocks of
`n` bits) with the accumulated sum replaced by a per-step check.  The accumulator `P` stays
empty between steps: each step adds the value of the extracted chunk to the empty `P`
(`tv_add`), then `btv_chk` copies the budget `H` to `Q` (stack `3`), compares `P ≤ Q` with
`kv_cmpLoop 2 3 13` (which empties `P` and `Q`) and halts `false` if the comparison fails.
The last step (back to `B_0`) halts `true` after its check.
-/

namespace Pnp.Karp.BTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp

/-! ## The comparison, with the emptied operands -/

section Cmp
variable {a b f : ℕ} (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f)
include hab haf hbf

theorem btv_ex_cmp : ∀ (A B : Str) (g : Bool) (σ : ℕ → Str), σ a = A → σ b = B →
    σ f = CookLevin.fl g →
    ∃ σ', ExecLe (kv_cmpLoop a b f) σ (.norm σ') (5 * (A.length + B.length) + 3) ∧
      σ' f = CookLevin.fl (kv_leF g A B) ∧ σ' a = [] ∧ σ' b = [] ∧
      ∀ j, j ≠ a → j ≠ b → j ≠ f → σ' j = σ j
  | [], [], g, σ, ha, hb, hf =>
    ⟨σ, (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.pop_nil hb (ExecLe.brk _)))).cast rfl
      (by simp), by simp [kv_leF, hf], ha, hb, fun _ _ _ _ => rfl⟩
  | [], y :: B, g, σ, ha, hb, hf => by
    obtain ⟨σ₁, h1, h1a, h1b, h1f, h1j⟩ := kv_ex_cmpB hab haf hbf [] (y :: B) g σ ha hb hf
      (by simp)
    obtain ⟨σ', h2, h2f, h2a, h2b, h2j⟩ := btv_ex_cmp [] B _ σ₁ h1a h1b h1f
    refine ⟨σ', (ExecLe.loop_norm h1 h2).cast rfl (by simp; omega), by simpa [kv_leF] using h2f,
      h2a, h2b, fun j j1 j2 j3 => by rw [h2j j j1 j2 j3, h1j j j1 j2 j3]⟩
  | x :: A, [], g, σ, ha, hb, hf => by
    obtain ⟨σ₁, h1, h1a, h1b, h1f, h1j⟩ := kv_ex_cmpB hab haf hbf (x :: A) [] g σ ha hb hf
      (by simp)
    obtain ⟨σ', h2, h2f, h2a, h2b, h2j⟩ := btv_ex_cmp A [] _ σ₁ h1a h1b h1f
    refine ⟨σ', (ExecLe.loop_norm h1 h2).cast rfl (by simp; omega), by simpa [kv_leF] using h2f,
      h2a, h2b, fun j j1 j2 j3 => by rw [h2j j j1 j2 j3, h1j j j1 j2 j3]⟩
  | x :: A, y :: B, g, σ, ha, hb, hf => by
    obtain ⟨σ₁, h1, h1a, h1b, h1f, h1j⟩ := kv_ex_cmpB hab haf hbf (x :: A) (y :: B) g σ ha hb
      hf (by simp)
    obtain ⟨σ', h2, h2f, h2a, h2b, h2j⟩ := btv_ex_cmp A B _ σ₁ h1a h1b h1f
    refine ⟨σ', (ExecLe.loop_norm h1 h2).cast rfl (by simp; omega), by simpa [kv_leF] using h2f,
      h2a, h2b, fun j j1 j2 j3 => by rw [h2j j j1 j2 j3, h1j j j1 j2 j3]⟩

end Cmp

/-! ## The per-step check -/

/-- Copy the budget to `Q`, compare `P ≤ Q` (flag on `13`), halt `false` if not. -/
def btv_chk : Cmd :=
  .seq (copyVia 14 3 10) (.seq (.push 13 true) (.seq (kv_cmpLoop 2 3 13)
    (.pop 13 (.halt false) (.halt false) .skip)))

theorem btv_ex_chk (s : hv_HS) (hQ : s.Q = []) (hT : s.T = []) (hF : s.F = []) :
    ExecLe btv_chk s.st
      (if kv_leF true s.P s.H then .norm {s with P := []}.st else .halt false)
      (5 * (s.P.length + s.H.length) + 5 * s.H.length + 12) := by
  have h1 := hv_ex_copy (a := 14) (b := 3) (by decide) (by decide) (by decide) s.st
    (by simpa using hT)
  simp only [hv_st14, hv_st3, hv_u3, hQ, List.append_nil] at h1
  have h2 := ExecLe.push 13 true {s with Q := s.H}.st
  simp only [hv_st13, hv_u13] at h2
  set σ2 := {s with Q := s.H, F := true :: s.F}.st
  obtain ⟨σ', h3, h3f, h3a, h3b, h3j⟩ := btv_ex_cmp (a := 2) (b := 3) (f := 13) (by decide)
    (by decide) (by decide) s.P s.H true σ2 (by simp [σ2]) (by simp [σ2])
    (by simp [σ2, hF, CookLevin.fl])
  have eσ : σ' = update (update (update σ2 2 []) 3 []) 13 (CookLevin.fl (kv_leF true s.P s.H)) := by
    funext j
    by_cases j2 : j = 2
    · subst j2; simp [h3a]
    by_cases j3 : j = 3
    · subst j3; simp [h3b]
    by_cases j13 : j = 13
    · subst j13; simp [h3f]
    simp [update_of_ne j2, update_of_ne j3, update_of_ne j13, h3j j j2 j3 j13]
  have hpop : ExecLe (.pop 13 (.halt false) (.halt false) .skip) σ'
      (if kv_leF true s.P s.H then .norm {s with P := []}.st else .halt false) 2 := by
    cases hr : kv_leF true s.P s.H
    · rw [hr] at h3f
      exact (ExecLe.pop_nil h3f (ExecLe.halt false _)).cast (by simp) (by omega)
    · rw [hr] at h3f
      refine (ExecLe.pop_cons (b := true) (s := []) h3f (ExecLe.skip _)).cast ?_ (by omega)
      rw [if_pos rfl, eσ, hr]
      simp only [σ2, hv_u2, hv_u3, hv_u13, CookLevin.fl]
      congr 1; cases s; simp_all
  have h := h1.seq_norm (h2.seq_norm (h3.seq_norm hpop))
  refine h.cast rfl ?_
  omega

/-! ## One step of the main loop -/

/-- Read the next block, check the current block, check the weight of the step, shift. -/
def btv_body : Cmd :=
  .seq hv_takeN (.seq hv_permC (.seq tv_scan (.seq tv_add (.seq btv_chk
    (.seq (drain 6) (hv_mvo 7 6))))))

/-- Cost of the loop body. -/
def btv_Tb (n Lm Ts Hl : ℕ) : ℕ := 60 * n + 40 * Lm + Ts + 10 * Hl + 120

theorem btv_ex_body (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : tv_Inv rows n s) (hP : s.P = []) :
    ExecLe btv_body s.st
      (if hv_permOk s.X s.S then
        (if kv_leF true (tv_acc [] (tv_goE (hv_tk n s.R) rows s.X)) s.H then
          .norm {s with R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S}.st
        else .halt false)
      else .halt false) (btv_Tb n s.M.length (hv_Tsc n rows) s.H.length) := by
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
  have h4 := tv_ex_add {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := (e.flatMap ic).reverse ++ s.XC} s.M.length e (tv_goE_sep _ rows _ hsep) (by simp [hi.hXC]) hi.hK hi.hF hi.hT
    (by simp [hP]; omega)
  rw [show tv_acc [] e = tv_acc s.P e by rw [hP]]
  have hal : (tv_acc s.P e).length ≤ e.length + 1 := by
    rw [hP]; simpa using tv_length_acc [] e
  have h45 := btv_ex_chk {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := [], P := tv_acc s.P e} hi.hQ hi.hT hi.hF
  simp only at h45
  have h5 := hv_ex_drain 6 {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := [], P := []}.st
  simp only [hv_u6, hv_st6] at h5
  have h6 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, XC := [], P := [], X := []}.st (by simpa using hi.hT)
  simp only [hv_u6, hv_st6, hv_u7, hv_st7, List.append_nil] at h6
  have hTb : 10 * n + 8 + (12 * s.X.length + 10 + (5 * s.M.length + 26 * n + hv_Tsc n rows + 24 +
      (11 * e.length + 8 * s.M.length + 26 + (5 * ((tv_acc s.P e).length + s.H.length) +
        5 * s.H.length + 12 + (2 * s.X.length + 2 + (4 * (hv_tk n s.R).length + 4)))))) ≤
      btv_Tb n s.M.length (hv_Tsc n rows) s.H.length := by
    simp only [btv_Tb, hv_length_tk, hi.hX]; omega
  by_cases hp : hv_permOk s.X s.S = true
  · rw [if_pos hp] at h2
    rw [if_pos hp]
    by_cases hc : kv_leF true (tv_acc s.P e) s.H = true
    · rw [if_pos hc] at h45
      rw [if_pos hc]
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h45.seq_norm
        (h5.seq_norm h6)))))).cast ?_ hTb
      have hY := hi.hY
      have hXC := hi.hXC
      congr 1; cases s; simp_all
    · rw [if_neg hc] at h45
      rw [if_neg hc]
      exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (ExecLe.seq_halt h45))))).cast
        rfl (by omega)
  · rw [if_neg hp] at h2
    rw [if_neg hp]
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-! ## The main loop -/

/-- The last iteration: the step back to `B_0` (the copy `Z`), then accept. -/
def btv_finB : Cmd := .seq (drain 0) (.seq (hv_mvo 8 0) (.seq btv_body (.halt true)))

def btv_mainL : Cmd := .loop (.pop 5 btv_finB btv_body btv_body)

/-- What the main loop computes (`k`: the remaining ordinary iterations, `B`: the budget). -/
def btv_mainF (rows : List (List SatSym)) (n : ℕ) (Z B : Str) : ℕ → Str → Str → Str → Bool
  | 0, _, X, S => hv_permOk X S && kv_leF true (tv_acc [] (tv_goE (hv_tk n Z) rows X)) B
  | k + 1, R, X, S => hv_permOk X S && kv_leF true (tv_acc [] (tv_goE (hv_tk n R) rows X)) B &&
      btv_mainF rows n Z B k (R.drop n) (hv_tk n R) (hv_orV X S)

theorem btv_ex_mainL (rows : List (List SatSym)) (n Lr : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), tv_Inv rows n s → s.P = [] → s.I = List.replicate k true →
    s.R.length ≤ Lr → s.Z.length = n →
    ExecLe btv_mainL s.st (.halt (btv_mainF rows n s.Z s.H k s.R s.X s.S))
      ((k + 1) * (btv_Tb n s.M.length (hv_Tsc n rows) s.H.length + 1) + 2 * Lr + 4 * n + 10)
  | 0, s, hi, hP, hI, hR, hZ => by
    have h1 := hv_ex_drain 0 s.st
    simp only [hv_u0, hv_st0] at h1
    have h2 := hv_ex_mvo (a := 8) (b := 0) (by decide) (by decide) (by decide)
      {s with R := []}.st (by simpa using hi.hT)
    simp only [hv_u0, hv_st0, hv_u8, hv_st8, List.append_nil] at h2
    have hi' : tv_Inv rows n {s with R := s.Z, Z := []} := by
      obtain ⟨⟩ := hi; constructor <;> assumption
    have h3 := btv_ex_body rows n hsep _ hi' hP
    simp only at h3
    have hfin : ExecLe btv_finB s.st (.halt (btv_mainF rows n s.Z s.H 0 s.R s.X s.S))
        (2 * s.R.length + 2 + (4 * s.Z.length + 4 +
          (btv_Tb n s.M.length (hv_Tsc n rows) s.H.length + 1))) := by
      simp only [btv_mainF, btv_finB]
      by_cases hc : hv_permOk s.X s.S = true
      · rw [if_pos hc] at h3
        by_cases hd : kv_leF true (tv_acc [] (tv_goE (hv_tk n s.Z) rows s.X)) s.H = true
        · rw [if_pos hd] at h3
          exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.halt true _)))).cast
            (by simp [hc, hd]) le_rfl
        · rw [if_neg hd] at h3
          exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast
            (by simp only [Bool.not_eq_true] at hd; rw [hd, Bool.and_false]) (by omega)
      · rw [if_neg hc] at h3
        exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast
          (by simp only [Bool.not_eq_true] at hc; rw [hc]; rfl) (by omega)
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) hfin)).cast rfl ?_
    simp only [hZ]; omega
  | k + 1, s, hi, hP, hI, hR, hZ => by
    have hb := btv_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption) hP
    simp only at hb
    simp only [btv_mainF]
    by_cases hc : hv_permOk s.X s.S = true
    · rw [if_pos hc] at hb
      by_cases hd : kv_leF true (tv_acc [] (tv_goE (hv_tk n s.R) rows s.X)) s.H = true
      · rw [if_pos hd] at hb
        have hi' : tv_Inv rows n
            {s with I := List.replicate k true, R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S} := by
          obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk, hv_length_orV]
        have ih := btv_ex_mainL rows n Lr hsep k _ hi' hP rfl (by simp; omega) hZ
        simp only at ih
        rw [hc, hd, Bool.true_and, Bool.true_and]
        refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
          (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast rfl ?_
        simp only [Nat.succ_mul]; omega
      · rw [if_neg hd] at hb
        rw [Bool.eq_false_iff.mpr hd, Bool.and_false, Bool.false_and]
        refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
          (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
        simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      rw [Bool.eq_false_iff.mpr hc, Bool.false_and, Bool.false_and]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

end Pnp.Karp.BTsp
