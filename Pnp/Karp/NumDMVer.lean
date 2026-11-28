import Pnp.Karp.NumDMVerB

/-!
# Unary NUMERICAL 3DM ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items ++ [Bv]`, values are row lengths, `Pnp/Karp/NumDM.lean`) and a certificate
`y : List Bool`; it halts with `ndv_vres w y` (`Pnp/Karp/NumDMVerA.lean`).

## Program (`ndv_ver`)

1. `phaseA`, `trimC 2`, `tpuv_c0`: read the last row `Bv` as `tpuv_u |Bv|` onto stack `4`;
   `move 2 3`: the code of the items is on stack `3`;
2. `ndv_sL`: split the items into the classes `W`, `X`, `Y` (reversed codes on stacks `8`,
   `7`, `11`), one mark per triple on stack `10`; halt `false` at an incomplete triple;
   `move 8 3`, `move 11 9`;
3. `ndv_oL`: per mark a pass `ndv_pass`: three counting sub-passes `ndv_iL` (over `W`, `X`, `Y`,
   each checked to select at most one item, `ndv_ck`), then the check `A = B` (`tpv_fin`);
   at the end all three lists must be empty.
-/

namespace Pnp.Karp.NumDM

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

def ndv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq tpuv_c0 (.seq (move 2 3) (.seq ndv_sL (.seq (move 8 3)
    (.seq (move 11 9) ndv_oL))))))

/-- Time bound of the verifier. -/
def ndv_Tver (n : ℕ) : ℕ := 40 * n + 40 + ndv_To n n

theorem ndv_spl_sz : ∀ rows : List (List SatSym),
    ndv_sz (ndv_spl rows).1 + ndv_sz (ndv_spl rows).2.1 + ndv_sz (ndv_spl rows).2.2 =
      ndv_sz rows
  | [] => by simp [ndv_spl, ndv_sz]
  | [a] => by simp [ndv_spl, ndv_sz]
  | [a, b] => by simp [ndv_spl, ndv_sz]; omega
  | a :: b :: c :: rs => by
    have := ndv_spl_sz rs
    simp only [ndv_spl, ndv_sz, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem ndv_spl_mem : ∀ (rows : List (List SatSym)) (r : List SatSym),
    (r ∈ (ndv_spl rows).1 ∨ r ∈ (ndv_spl rows).2.1 ∨ r ∈ (ndv_spl rows).2.2) → r ∈ rows
  | [], r, h => by simp [ndv_spl] at h
  | [a], r, h => by simp [ndv_spl] at h; simp [h]
  | [a, b], r, h => by simp [ndv_spl] at h; rcases h with h | h <;> simp [h]
  | a :: b :: c :: rs, r, h => by
    simp only [ndv_spl, List.mem_cons] at h
    have := ndv_spl_mem rs r
    simp only [List.mem_cons]
    tauto

theorem ndv_exec_ver (z : Str) :
    ExecLe ndv_ver (init [z]).stk (.halt (ndv_vres (dec z).1 (dec z).2))
      (ndv_Tver z.length) := by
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
  have hTo : ndv_To z.length 0 ≤ ndv_To z.length z.length :=
    Nat.mul_le_mul_right _ (by omega)
  unfold ndv_vres ndv_ver
  rcases hcw : (clauses w).reverse with _ | ⟨Bv, rr⟩
  · have h2 : σ₂ 2 = [] := by
      simp only [σ₂, update_self, trunc]
      rw [List.reverse_eq_nil_iff.1 hcw]; rfl
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.pop_nil h2 (ExecLe.halt false _)))).cast rfl ?_
    unfold ndv_Tver; omega
  · have hcl : clauses w = rr.reverse ++ [Bv] := by
      rw [← List.reverse_reverse (clauses w), hcw]; simp
    set u := rr.reverse.flatMap (· ++ [sep])
    have htr : trunc w = u ++ (Bv ++ [sep]) := by simp [trunc, hcl, u]
    have hsepC : sep ∉ Bv := sep_not_mem_clauses w Bv (by simp [hcl])
    have hu : u = [] ∨ ∃ u', u = u' ++ [sep] := by
      rcases rr.reverse.eq_nil_or_concat with h | ⟨L, c, h⟩
      · left; simp only [u, h]; rfl
      · right; exact ⟨L.flatMap (· ++ [sep]) ++ c, by simp only [u, h]; simp⟩
    have h2 : σ₂ 2 = false :: false :: (rc Bv.reverse ++ (u.flatMap ic).reverse) := by
      simp only [σ₂, update_self, htr, rc_eq]
      simp [List.flatMap_append, ic]
    set σ₄ := update σ₂ 2 (rc Bv.reverse ++ (u.flatMap ic).reverse)
    have hC := tpuv_ex_cL u hu Bv.reverse σ₄ [] (by simpa using hsepC) (by simp [σ₄])
      (by simp [σ₄, σ₂, σ₁, he 4 (by decide)])
    have hC0 : ExecLe tpuv_c0 σ₂ (.norm (update (update σ₄ 2 ((u.flatMap ic).reverse)) 4
        (tpuv_u Bv.reverse.length ++ []))) (4 * Bv.reverse.length + 6 + 1 + 1) :=
      ExecLe.pop_cons (b := false) h2 (ExecLe.pop_cons (b := false)
        (s := rc Bv.reverse ++ (u.flatMap ic).reverse) (by simp)
        (by simpa [σ₄, update_idem] using hC))
    set σ₅ := update (update σ₄ 2 ((u.flatMap ic).reverse)) 4
        (tpuv_u Bv.reverse.length ++ [])
    have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₅ rfl
    set items := rr.reverse
    set C := tpuv_u Bv.length
    have hσ : update (update σ₅ 2 []) 3 ((σ₅ 2).reverse ++ σ₅ 3) =
        ndv_st y (enc items) C [] [] [] [] [] [] [] [] := by
      funext j
      rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
        simp [σ₅, σ₄, σ₂, σ₁, ndv_st, he, u, enc, items, C]
    rw [hσ] at hM
    have hsum := sum_length_le items
    have hug : (items.flatMap (· ++ [sep])).length = u.length := rfl
    have hul : u.length + Bv.length + 1 = (trunc w).length := by simp [htr]; omega
    have hCl : Bv.length ≤ z.length := by omega
    have hsep : ∀ r ∈ items, sep ∉ r := fun r hr =>
      sep_not_mem_clauses w r (by rw [hcl]; exact List.mem_append_left _ hr)
    have hS := ndv_ex_sL (R := y) (C := C) items [] [] [] [] hsep
    have hc : (u.flatMap ic).length = 2 * u.length := length_flatMap_ic u
    have h52 : σ₅ 2 = (u.flatMap ic).reverse := by simp [σ₅]
    have hsz : ndv_sz items = u.length := by simp only [ndv_sz]; omega
    by_cases hm : items.length % 3 = 0
    all_goals have hm' : rr.length % 3 = 0 ↔ items.length % 3 = 0 := by simp [items]
    · rw [if_pos hm] at hS
      set W := (ndv_spl items).1
      set X := (ndv_spl items).2.1
      set Y := (ndv_spl items).2.2
      have hM1 : ExecLe (move 8 3) (ndv_st y [] C [] (List.replicate (items.length / 3) true ++ [])
          [] [] ((enc X).reverse ++ []) ((enc W).reverse ++ []) [] ((enc Y).reverse ++ []))
          (.norm (ndv_st y (enc W) C [] (List.replicate (items.length / 3) true) [] []
            (enc X).reverse [] [] (enc Y).reverse)) (2 * (enc W).length + 2) :=
        (ExecLe.of (exec_move (a := 8) (b := 3) (by decide) ((enc W).reverse ++ []) _ rfl)).cast
          (by rw [ndv_u8, ndv_u3]; simp [ndv_st]) (by simp)
      have hM2 : ExecLe (move 11 9) (ndv_st y (enc W) C [] (List.replicate (items.length / 3) true)
          [] [] (enc X).reverse [] [] (enc Y).reverse)
          (.norm (ndv_st y (enc W) C [] (List.replicate (items.length / 3) true) [] []
            (enc X).reverse [] (enc Y) [])) (2 * (enc Y).length + 2) :=
        (ExecLe.of (exec_move (a := 11) (b := 9) (by decide) (enc Y).reverse _ rfl)).cast
          (by rw [ndv_u11, ndv_u9]; simp [ndv_st]) (by simp)
      have hssz := ndv_spl_sz items
      have hR := ndv_ex_oL (c := Bv.length) z.length hCl (items.length / 3) W X Y y
        (fun r h => hsep r (ndv_spl_mem items r (Or.inl h)))
        (fun r h => hsep r (ndv_spl_mem items r (Or.inr (Or.inl h))))
        (fun r h => hsep r (ndv_spl_mem items r (Or.inr (Or.inr h))))
        (by simp only [W, X, Y] at *; omega)
      refine (hpre _ _ _ (hC0.seq_norm ((ExecLe.of hM).seq_norm (hS.seq_norm (hM1.seq_norm
        (hM2.seq_norm hR)))))).cast (by simp [hm'.2 hm, items, W, X, Y]) ?_
      have hk : ndv_To z.length (items.length / 3) ≤ ndv_To z.length z.length :=
        Nat.mul_le_mul_right _ (by omega)
      have eW : (enc W).length = 2 * (((ndv_spl items).1.map List.length).sum +
          (ndv_spl items).1.length) := bpv_enc_length _
      have eY : (enc Y).length = 2 * (((ndv_spl items).2.2.map List.length).sum +
          (ndv_spl items).2.2.length) := bpv_enc_length _
      simp only [ndv_sz] at hssz hsz
      simp only [h52, List.length_reverse, hc, ndv_Tver, List.length_reverse, ndv_sz] at *
      omega
    · rw [if_neg hm] at hS
      refine (hpre _ _ _ (hC0.seq_norm ((ExecLe.of hM).seq_norm (ExecLe.seq_halt hS)))).cast
        (by have := fun h => hm (hm'.1 h); simp [items] at this ⊢; simp [this]) ?_
      simp only [h52, List.length_reverse, hc, ndv_Tver, List.length_reverse, ndv_sz] at *
      omega

theorem ndv_Tver_le (n : ℕ) : ndv_Tver n ≤ tb 8 n := by
  unfold ndv_Tver ndv_To ndv_Tp tb
  have h4 : 2 ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e : (n + 2) ^ 8 = (n + 2) ^ 4 * (n + 2) ^ 4 := by ring
  have e4 : (n + 2) ^ 4 = (n + 2) * (n + 2) * (n + 2) * (n + 2) := by ring
  have h1 : 40 * n + 40 + (n + 1) * (3 * ((n + 1) * (16 * n + 30)) + 64 * n + 64 + 2) ≤
      (n + 2) ^ 4 * 16 := by
    rw [e4]; nlinarith [Nat.zero_le (n * n * n * n), Nat.zero_le (n * n * n), Nat.zero_le (n * n)]
  rw [e]
  exact h1.trans (Nat.mul_le_mul_left _ (by simpa using h4))

end Pnp.Karp.NumDM
