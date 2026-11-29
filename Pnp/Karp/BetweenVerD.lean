import Pnp.Karp.BetweenVerC

/-!
# BETWEENNESS ∈ NP: the verifier on the input code

* `btv_ex_run`: after parsing, `btv_pre` (header row into the unary `n`) and the main loop
  halt with `btv_resR rows y`;
* `btv_exec_ver`: the whole program `btv_ver` halts with `btv_res (dec z).1 (dec z).2` within
  `btv_Tver |z| ≤ tb 11 |z|` steps.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Read the header row into the unary `n` (stack `4`). -/
def btv_pre : Cmd := .seq (btv_rd false) (move 6 4)

/-- The BETWEENNESS verifier program. -/
def btv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq btv_pre btv_main)))

theorem btv_ex_run (rows : List (List SatSym)) (y : Str) (L : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (hy : y.length ≤ L) (hl : ∀ r ∈ rows, r.length ≤ L) (hlen : rows.length ≤ L) :
    ExecLe (.seq btv_pre btv_main) (hv_s0 y (enc rows)).st (.halt (btv_resR rows y))
      (5 * L + 5 + (L + 1) * btv_Tbd L) := by
  rcases rows with _ | ⟨hr, T⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (btv_ex_rd_nil false _ rfl))).mono (by omega)
  have hhr := hl hr (by simp)
  have h1 := btv_ex_rd false (enc T) hr (hv_s0 y (enc (hr :: T))) (hsep hr (by simp))
    (enc_cons _ _)
  have h2 : ExecLe (move 6 4) {hv_s0 y (enc (hr :: T)) with M := enc T, X := List.replicate hr.length true ++ []}.st (.norm (btv_st y (enc T) hr.length).st) (2 * L + 2) :=
    (btv_ex_mv (a := 6) (b := 4) (by decide) _).cast (by simp) (by simp; omega)
  have h3 := btv_ex_main y hr.length L hy hhr T (fun r h => hsep r (by simp [h]))
    (fun r h => hl r (by simp [h]))
  refine ((h1.seq_norm h2).seq_norm h3).cast rfl ?_
  simp only [List.length_cons] at hlen
  have := Nat.mul_le_mul_right (btv_Tbd L) (show T.length + 1 ≤ L + 1 by omega)
  omega

/-- Time bound of the verifier. -/
def btv_Tver (L : ℕ) : ℕ := 200 * (L + 2) ^ 3

theorem btv_bound (L : ℕ) : 20 * L + 20 + (L + 1) * btv_Tbd L ≤ btv_Tver L := by
  unfold btv_Tver btv_Tbd btv_Tlk
  have e : (L + 2) ^ 3 = (L + 2) * (L + 2) * (L + 2) := by ring
  rw [e]
  nlinarith [Nat.zero_le L, Nat.mul_le_mul (Nat.zero_le L) (Nat.zero_le L)]

theorem btv_length_mem_clauses (w : List SatSym) (r : List SatSym) (h : r ∈ clauses w) :
    r.length ≤ w.length := by
  have h1 : (r ++ [sep]).length ≤ (trunc w).length := by
    unfold trunc
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem h)
  have := length_trunc_le w
  simp at h1; omega

theorem btv_exec_ver (z : Str) :
    ExecLe btv_ver (init [z]).stk (.halt (btv_res (dec z).1 (dec z).2)) (btv_Tver z.length) := by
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
  have hM := exec_move (a := 2) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 1 ((σ₂ 2).reverse ++ σ₂ 1) =
      (hv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hR := btv_ex_run (clauses w) y z.length (sep_not_mem_clauses w) (by omega)
    (fun r h => (btv_length_mem_clauses w r h).trans (by omega))
    ((length_clauses_le w).trans (by omega))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hb := btv_bound z.length
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  omega

theorem btv_Tver_le (n : ℕ) : btv_Tver n ≤ tb 11 n := by
  unfold btv_Tver tb
  have h8 : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 11 = (n + 2) ^ 8 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 200 ≤ (n + 2) ^ 8 := le_trans (by norm_num) h8
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.Between
