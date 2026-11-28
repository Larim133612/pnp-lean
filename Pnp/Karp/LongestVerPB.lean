import Pnp.Karp.LongestVerPA

/-!
# LONGEST PATH ∈ NP: the whole verifier and its running time

`lpv_exec_ver`: the program `lpv_ver` halts with `lpv_vres (dec z).1 (dec z).2` within
`lpv_Tver |z|` steps.
-/

namespace Pnp.Karp.Longest

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

def lpv_pre1 : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq lpv_m3 (.seq lpv_pfL (.seq hv_initS
    (.seq hv_takeN (.seq (hv_mvo 7 6) lpv_strip))))))

def lpv_run : Cmd :=
  .seq lpv_pre1 (.seq lpv_cmp (.seq lpv_strip (.seq lpv_cb (.seq lpv_strip lpv_mainL))))

def lpv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) lpv_run))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def lpv_vresR (rows : List (List SatSym)) (y : Str) : Bool :=
  decide ((rows.headD []).length ≤ lpv_lead y) &&
    (hv_tk rows.tail.tail.tail.length (lpv_rest y)).getD (rows.tail.headD []).length false &&
    lpv_mainF rows.tail.tail.tail rows.tail.tail.tail.length (rows.tail.tail.headD []).length
      (lpv_lead y) ((lpv_rest y).drop rows.tail.tail.tail.length)
      (hv_tk rows.tail.tail.tail.length (lpv_rest y))
      (List.replicate rows.tail.tail.tail.length false)

/-- The answer of the verifier on `(w, y)`. -/
def lpv_vres (w : List SatSym) (y : Str) : Bool := lpv_vresR (clauses w) y

theorem lpv_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe lpv_run (hv_s0 y (enc rows)).st (.halt (lpv_vresR rows y))
      (7 * (enc rows).length + 2 * y.length + 50 * rows.tail.tail.tail.length +
        8 * lpv_lead y + 6 * ((rows.headD []).length + (rows.tail.headD []).length +
          (rows.tail.tail.headD []).length) + 100 +
        (lpv_lead y + 1) * (hv_Tb rows.tail.tail.tail.length (enc rows.tail.tail.tail).length
          (hv_Tsc rows.tail.tail.tail.length rows.tail.tail.tail) + 1)) := by
  set G := rows.tail.tail.tail with hG
  set n := G.length with hn
  set a := lpv_lead y with ha
  set R0 := lpv_rest y with hR0
  set k1 := (rows.headD []).length with hk1
  set k2 := (rows.tail.headD []).length with hk2
  set k3 := (rows.tail.tail.headD []).length with hk3
  have hsep1 : ∀ r ∈ rows.tail, sep ∉ r := fun r hr => hsep r (List.mem_of_mem_tail hr)
  have hsep2 : ∀ r ∈ rows.tail.tail, sep ∉ r := fun r hr => hsep1 r (List.mem_of_mem_tail hr)
  have hsep3 : ∀ r ∈ G, sep ∉ r := fun r hr => hsep2 r (List.mem_of_mem_tail hr)
  have hnr : rows.length - 3 = n := by simp [hn, hG]; omega
  -- the unconditional part
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 y (enc rows)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 y (enc rows) with Q := enc rows}
    (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  have h3 := lpv_ex_m3 rows.length
    {hv_s0 y (enc rows) with Q := [], N := List.replicate rows.length true} rfl
  simp only [hnr] at h3
  have h4 := lpv_ex_pfL y
    {hv_s0 y (enc rows) with Q := [], N := List.replicate n true} rfl
  simp only [List.append_nil] at h4
  have h5 := hv_ex_initS n {hv_s0 y (enc rows) with Q := [], N := List.replicate n true, R := R0, I := List.replicate a true} rfl rfl rfl
  simp only [List.append_nil] at h5
  have h6 := hv_ex_takeN n {hv_s0 y (enc rows) with Q := [], N := List.replicate n true, R := R0, I := List.replicate a true, S := List.replicate n false} rfl rfl rfl rfl
  simp only at h6
  have h7 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {hv_s0 y (enc rows) with Q := [], N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := hv_tk n R0}.st rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil] at h7
  have h8 := lpv_ex_strip rows hsep {hv_s0 y (enc rows) with Q := [], N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := [], X := hv_tk n R0} rfl
  simp only [List.append_nil] at h8
  set s8 : hv_HS := {hv_s0 y (enc rows) with Q := [], N := List.replicate n true, R := R0.drop n, I := List.replicate a true, S := List.replicate n false, Y := [], X := hv_tk n R0, M := enc rows.tail, P := List.replicate k1 true} with hs8
  have hpre : ExecLe lpv_pre1 (hv_s0 y (enc rows)).st (.norm s8.st)
      (5 * (enc rows).length + 4 + (3 * (rows.flatMap (· ++ [sep])).length + 2 + (6 +
        (2 * y.length + 2 + (7 * n + 6 + (10 * n + 8 + (4 * (hv_tk n R0).length + 4 +
          (3 * k1 + 3)))))))) :=
    h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
      (h7.seq_norm h8))))))
  have hE : (enc rows).length = 2 * (rows.flatMap (· ++ [sep])).length := by
    simp only [enc, length_flatMap_ic]
  rw [hv_length_tk] at hpre
  -- the checks
  have h9 := lpv_ex_cmp k1 a s8 rfl rfl rfl rfl
  unfold lpv_vresR
  rw [← hG, ← hn, ← ha, ← hR0, ← hk1, ← hk2, ← hk3]
  by_cases c1 : k1 ≤ a
  swap
  · rw [if_neg c1] at h9
    refine (hpre.seq_norm (ExecLe.seq_halt h9)).cast (by simp [c1]) ?_
    omega
  rw [if_pos c1] at h9
  have h10 := lpv_ex_strip rows.tail hsep1 {s8 with P := []} rfl
  simp only [List.append_nil] at h10
  have h11 := lpv_ex_cb k2 {s8 with M := enc rows.tail.tail, P := List.replicate k2 true} rfl rfl rfl
  simp only [hs8] at h11
  by_cases c2 : (hv_tk n R0).getD k2 false = true
  swap
  · rw [if_neg c2] at h11
    refine (hpre.seq_norm (h9.seq_norm (h10.seq_norm (ExecLe.seq_halt h11)))).cast
      (by rw [Bool.eq_false_iff.mpr c2]; simp) ?_
    simp only [hv_length_tk]; omega
  rw [if_pos c2] at h11
  have h12 := lpv_ex_strip rows.tail.tail hsep2 {s8 with P := [], M := enc rows.tail.tail}
    rfl
  simp only [List.append_nil] at h12
  set s12 : hv_HS := {s8 with P := List.replicate k3 true, M := enc G} with hs12
  have hi : hv_Inv G n s12 := by
    constructor <;> simp [s12, s8, hv_length_tk]
  have h13 := lpv_ex_mainL G n k3 hsep3 a s12 hi rfl rfl
  simp only [s12, s8] at h12 h13
  simp only [hs8] at h10 h12
  refine (hpre.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm (h12.seq_norm
    h13))))).cast (by rw [c2]; simp [c1]) ?_
  simp only [hv_length_tk]; omega

/-- Time bound of the verifier. -/
def lpv_Tver (L : ℕ) : ℕ := 300 * (L + 2) ^ 3

theorem lpv_k_le (rows : List (List SatSym)) :
    (rows.headD []).length + (rows.tail.headD []).length + (rows.tail.tail.headD []).length +
      (rows.tail.tail.tail.map List.length).sum ≤ (rows.map List.length).sum := by
  rcases rows with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, G⟩⟩⟩ <;> simp; omega

theorem lpv_bound (L n a E1 E2 Y S k T W : ℕ) (hn : n ≤ L) (ha : a ≤ L) (hE1 : E1 ≤ 2 * L)
    (hE2 : E2 ≤ 2 * L) (hY : Y ≤ L) (hS : S ≤ L) (hk : k ≤ L) (hT : T ≤ L) (hW : W ≤ L) :
    (3 * L + 4) + (4 * W + 6) + (2 * (2 * T) + 2) + (7 * E1 + 2 * Y + 50 * n + 8 * a + 6 * k +
      100 + (a + 1) * (80 * n + 10 * E2 + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80 + 1))
    ≤ lpv_Tver L := by
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hX : 80 * n + 10 * E2 + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80 + 1 ≤
      14 * (L * L) + 164 * L + 97 := by nlinarith
  have hY' := Nat.mul_le_mul (show a + 1 ≤ L + 1 by omega) hX
  unfold lpv_Tver
  nlinarith

theorem lpv_exec_ver (z : Str) :
    ExecLe lpv_ver (init [z]).stk (.halt (lpv_vres (dec z).1 (dec z).2)) (lpv_Tver z.length) := by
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
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hR := lpv_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  set G := (clauses w).tail.tail.tail with hG
  have hGsum : (G.map List.length).sum + G.length = (G.flatMap (· ++ [sep])).length :=
    sum_length_le _
  have henG : (enc G).length = 2 * (G.flatMap (· ++ [sep])).length := by
    simp only [enc, length_flatMap_ic]
  have hkl := lpv_k_le (clauses w)
  rw [← hG] at hkl
  have hGl : G.length ≤ (clauses w).length := by simp [hG]; omega
  have hlead := lpv_lead_le y
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [hv_Tsc_eq]
  simp only [hv_Tb, htl, hen]
  have hb := lpv_bound z.length G.length (lpv_lead y) (enc (clauses w)).length (enc G).length
    y.length (G.map List.length).sum (((clauses w).headD []).length +
      ((clauses w).tail.headD []).length + ((clauses w).tail.tail.headD []).length)
    (trunc w).length w.length
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [hen] at hb
  linarith

theorem lpv_Tver_le (n : ℕ) : lpv_Tver n ≤ tb 12 n := by
  unfold lpv_Tver tb
  have h8 : 2 ^ 9 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have e : (n + 2) ^ 12 = (n + 2) ^ 9 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 300 ≤ (n + 2) ^ 9 := le_trans (by norm_num) h8
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.Longest
