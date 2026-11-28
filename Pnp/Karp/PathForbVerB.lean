import Pnp.Karp.PathForbVerA

/-!
# PATH WITH FORBIDDEN PAIRS ∈ NP: the whole verifier and its running time

`pfv_exec_ver`: the program `pfv_ver` halts with `pfv_vres (dec z).1 (dec z).2` within
`pfv_Tver |z|` steps.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-- Count the rows, check that there are at least three, strip `hr` into `N`. -/
def pfv_pre1 : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq hv_chk3 (.seq (drain 4) (.seq lpv_strip
    (hv_mvo 2 4)))))

/-- Read `a` and `B_0`, strip `sr` (check the bit `|sr|` of `B_0`) and `tr`. -/
def pfv_pre2 : Cmd :=
  .seq lpv_pfL (.seq hv_initS (.seq hv_takeN (.seq (hv_mvo 7 6) (.seq lpv_strip
    (.seq lpv_cb lpv_strip)))))

def pfv_run : Cmd := .seq pfv_pre1 (.seq pfv_pre2 pfv_mainL)

def pfv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) pfv_run))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def pfv_vresR : List (List SatSym) → Str → Bool
  | hr :: sr :: tr :: rest, y =>
      (hv_tk hr.length (lpv_rest y)).getD sr.length false &&
        pfv_mainF rest hr.length tr.length (lpv_lead y) ((lpv_rest y).drop hr.length)
          (hv_tk hr.length (lpv_rest y)) (List.replicate hr.length false)
  | _, _ => false

/-- The answer of the verifier on `(w, y)`. -/
def pfv_vres (w : List SatSym) (y : Str) : Bool := pfv_vresR (clauses w) y

/-- The running time of `pfv_run`. -/
def pfv_Trun (rows : List (List SatSym)) (y : Str) : ℕ :=
  16 * (enc rows).length + 2 * y.length + 60 * (rows.headD []).length +
    6 * ((rows.tail.headD []).length + (rows.tail.tail.headD []).length) + 100 +
    (lpv_lead y + 1) * (2 * hv_Tb (rows.headD []).length (enc rows.tail.tail.tail).length
      (hv_Tsc (rows.headD []).length rows.tail.tail.tail) + 1)

theorem pfv_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe pfv_run (hv_s0 y (enc rows)).st (.halt (pfv_vresR rows y)) (pfv_Trun rows y) := by
  have hE : (enc rows).length = 2 * (rows.flatMap (· ++ [sep])).length := by
    simp only [enc, length_flatMap_ic]
  have hsl := sum_length_le rows
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 y (enc rows)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 y (enc rows) with Q := enc rows}
    (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  have h3 := hv_ex_chk3 rows.length
    {hv_s0 y (enc rows) with Q := [], N := List.replicate rows.length true} rfl rfl rfl
  by_cases hn3 : 3 ≤ rows.length
  swap
  · rw [if_neg hn3] at h3
    have hv : pfv_vresR rows y = false := by
      rcases rows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all [pfv_vresR]
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3)))).cast
      (by rw [hv]) ?_
    unfold pfv_Trun
    omega
  rw [if_pos hn3] at h3
  obtain ⟨hr, sr, tr, rest, rfl⟩ : ∃ hr sr tr rest, rows = hr :: sr :: tr :: rest := by
    rcases rows with _ | ⟨hr, _ | ⟨sr, _ | ⟨tr, rest⟩⟩⟩ <;> simp at hn3
    exact ⟨hr, sr, tr, rest, rfl⟩
  set n := hr.length with hn
  set a := lpv_lead y with ha
  set R0 := lpv_rest y with hR0
  have hsep1 : ∀ r ∈ (sr :: tr :: rest), sep ∉ r := fun r hr => hsep r (List.mem_of_mem_tail hr)
  have hsep2 : ∀ r ∈ (tr :: rest), sep ∉ r := fun r hr => hsep1 r (List.mem_of_mem_tail hr)
  have hsep3 : ∀ r ∈ rest, sep ∉ r := fun r hr => hsep2 r (List.mem_of_mem_tail hr)
  have h4 := hv_ex_drain 4
    {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], N := List.replicate (hr :: sr :: tr :: rest).length true}.st
  simp only [hv_u4, hv_st4] at h4
  have h5 := lpv_ex_strip (hr :: sr :: tr :: rest) hsep {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], N := []} rfl
  simp only [List.headD_cons, List.tail_cons, List.append_nil] at h5
  have h6 := hv_ex_mvo (a := 2) (b := 4) (by decide) (by decide) (by decide)
    {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], N := [], M := enc (sr :: tr :: rest), P := List.replicate n true}.st rfl
  simp only [hv_st2, hv_st4, hv_u2, hv_u4, List.append_nil] at h6
  have h7 := lpv_ex_pfL y {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (sr :: tr :: rest), P := [], N := List.replicate n true} rfl
  simp only [List.append_nil] at h7
  have h8 := hv_ex_initS n {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (sr :: tr :: rest), P := [], N := List.replicate n true, R := R0, I := List.replicate a true} rfl rfl rfl
  simp only [List.append_nil] at h8
  have h9 := hv_ex_takeN n {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (sr :: tr :: rest), P := [], N := List.replicate n true, R := R0, I := List.replicate a true, S := List.replicate n false} rfl rfl rfl rfl
  simp only at h9
  have h10 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (sr :: tr :: rest), P := [], N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := hv_tk n R0}.st rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil] at h10
  have h11 := lpv_ex_strip (sr :: tr :: rest) hsep1
    {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (sr :: tr :: rest), P := [], N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := [], X := hv_tk n R0} rfl
  simp only [List.headD_cons, List.tail_cons, List.append_nil] at h11
  have h12 := lpv_ex_cb sr.length
    {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (tr :: rest), P := List.replicate sr.length true, N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := [], X := hv_tk n R0}
    rfl rfl rfl
  simp only at h12
  have hpre1 := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))
  simp only [pfv_vresR]
  rw [← hn, ← ha, ← hR0]
  by_cases c1 : (hv_tk n R0).getD sr.length false = true
  swap
  · rw [if_neg c1] at h12
    refine (ExecLe.seq_norm hpre1 (ExecLe.seq_halt (h7.seq_norm (h8.seq_norm (h9.seq_norm
      (h10.seq_norm (h11.seq_norm (ExecLe.seq_halt h12)))))))).cast
      (by rw [Bool.eq_false_iff.mpr c1]; simp) ?_
    unfold pfv_Trun
    simp only [hv_length_tk, List.headD_cons, List.tail_cons, List.length_cons,
      List.length_replicate, ← hn, ← ha] at hsl ⊢
    have := lpv_lead_le y
    omega
  rw [if_pos c1] at h12
  have h13 := lpv_ex_strip (tr :: rest) hsep2
    {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc (tr :: rest), P := [], N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := [], X := hv_tk n R0} rfl
  simp only [List.headD_cons, List.tail_cons, List.append_nil] at h13
  set s13 : hv_HS := {hv_s0 y (enc (hr :: sr :: tr :: rest)) with Q := [], M := enc rest, P := List.replicate tr.length true, N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := [], X := hv_tk n R0}
    with hs13
  have hi : hv_Inv rest n s13 := by
    constructor <;> simp [s13, hv_length_tk]
  have h14 := pfv_ex_mainL rest n tr.length hsep3 a s13 hi rfl rfl
  simp only [s13] at h14
  refine (ExecLe.seq_norm hpre1 (ExecLe.seq_norm (h7.seq_norm (h8.seq_norm (h9.seq_norm
    (h10.seq_norm (h11.seq_norm (h12.seq_norm h13)))))) h14)).cast (by rw [c1]; simp) ?_
  unfold pfv_Trun
  simp only [hv_length_tk, List.headD_cons, List.tail_cons, List.length_cons] at hsl ⊢
  have := lpv_lead_le y
  have hR0l := lpv_rest_le y
  simp only [List.length_replicate, ← hn, ← ha] at *
  omega

/-- Time bound of the verifier. -/
def pfv_Tver (L : ℕ) : ℕ := 400 * (L + 2) ^ 3

theorem pfv_exec_ver (z : Str) :
    ExecLe pfv_ver (init [z]).stk (.halt (pfv_vres (dec z).1 (dec z).2)) (pfv_Tver z.length) := by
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
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hR := pfv_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  set L := z.length with hL
  have hTW : (trunc w).length ≤ L := by omega
  have hyL : y.length ≤ L := by omega
  have hlead : lpv_lead y ≤ L := le_trans (lpv_lead_le y) hyL
  -- the sizes of the parts
  set rows := clauses w with hrows
  set n := (rows.headD []).length
  set G := rows.tail.tail.tail with hG
  have hk := lpv_k_le rows
  rw [← hG] at hk
  have hGsum : (G.map List.length).sum + G.length = (G.flatMap (· ++ [sep])).length :=
    sum_length_le _
  have henG : (enc G).length = 2 * (G.flatMap (· ++ [sep])).length := by
    simp only [enc, length_flatMap_ic]
  have hGl : G.length ≤ rows.length := by simp [hG]; omega
  have hnL : n ≤ L := by omega
  have hEG : (enc G).length ≤ 2 * L := by omega
  have hS : (G.map List.length).sum ≤ L := by omega
  have hGL : G.length ≤ L := by omega
  have hTsc : hv_Tsc n G ≤ 10 * L + L * (7 * L + 20) + 2 * L + 8 := by
    rw [hv_Tsc_eq]
    have := Nat.mul_le_mul hGL (show 7 * n + 20 ≤ 7 * L + 20 by omega)
    omega
  have hTb : 2 * hv_Tb n (enc G).length (hv_Tsc n G) + 1 ≤ 28 * (L * L) + 328 * L + 193 := by
    unfold hv_Tb; nlinarith
  have hmul := Nat.mul_le_mul (show lpv_lead y + 1 ≤ L + 1 by omega) hTb
  unfold pfv_Trun
  rw [htl, hen]
  unfold pfv_Tver
  have hk2 : ((rows.tail.headD []).length + (rows.tail.tail.headD []).length) ≤ L := by omega
  nlinarith

theorem pfv_Tver_le (n : ℕ) : pfv_Tver n ≤ tb 12 n := by
  unfold pfv_Tver tb
  have h8 : 2 ^ 9 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have e : (n + 2) ^ 12 = (n + 2) ^ 9 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 400 ≤ (n + 2) ^ 9 := le_trans (by norm_num) h8
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.PathForb
