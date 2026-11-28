import Pnp.Karp.DisjPathsVerB

/-!
# DISJOINT CONNECTING PATHS ∈ NP: the whole verifier program

For the rows `hr :: rest` of the instance (`n = |hr|`) the verifier `dpv_ver`

1. parses (`phaseA`, `trimC 2`, `move 2 1`), strips `hr` into the unary `n` (`siv_hdL`; no row:
   reject), puts the code of the pair rows `rest.drop n` on stack `23` (`siv_skM` on a copy),
   keeps the code of `rest` as the matrix, sets `N := 1^n`, `S := 0^n`;
2. runs the outer loop `dpv_outL` over the pair rows (`Pnp/Karp/DisjPathsVerB.lean`).

`dpv_exec_ver`: the program halts with `dpv_res (dec z).1 (dec z).2` within `dpv_Tver |z|`
steps.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

def dpv_pre : Cmd :=
  .seq siv_hdL (.seq (copyVia 1 2 10) (.seq (copyVia 19 22 10) (.seq siv_skM (.seq (hv_mvo 1 23)
    (.seq (hv_mvo 2 1) (.seq (copyVia 19 4 10) hv_initS))))))

def dpv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq dpv_pre dpv_outL)))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def dpv_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | hr :: rest => dpv_outF rest hr.length (rest.drop hr.length) y (List.replicate hr.length false)

/-- The answer of the verifier on `(w, y)`. -/
def dpv_res (w : List SatSym) (y : Str) : Bool := dpv_resR (clauses w) y

theorem dpv_row_le (L : List (List SatSym)) (r : List SatSym) (h : r ∈ L) :
    r.length ≤ (enc L).length := by
  rw [siv_length_enc]
  have : r.length ≤ (L.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  omega

/-- Cost of the run on `hr :: rest`. -/
def dpv_Trun (Lm Ly n g Ts : ℕ) : ℕ :=
  40 * Lm + 30 * n + 40 + (n + 1) * (3 * Lm + 5) +
    (g + 1) * (2 * Ly + 2 * (hv_Tb n Lm Ts + 2) + 60 * n + 30 * Lm + 80) +
    Ly * (hv_Tb n Lm Ts + 2)

theorem dpv_ex_run (hr : List SatSym) (rest : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ hr :: rest, sep ∉ r) :
    ExecLe (.seq dpv_pre dpv_outL) (siv_s0 y (enc (hr :: rest))).st
      (.halt (dpv_resR (hr :: rest) y))
      (dpv_Trun (enc rest).length y.length hr.length (rest.drop hr.length).length
        (hv_Tsc hr.length rest)) := by
  have hhr : sep ∉ hr := hsep hr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  set n := hr.length
  set G := rest.drop n
  have hG : ∀ r ∈ G, sep ∉ r := siv_enc_sep rest hrest n
  have e0 := enc_cons hr rest
  have h1 := siv_ex_hdL (enc rest) hr (siv_s0 y (enc (hr :: rest))) hhr e0
  simp only at h1
  set s1 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate n true, [], [], [], []⟩
  have h1' : ExecLe siv_hdL (siv_s0 y (enc (hr :: rest))).st (.norm s1.st) (3 * n + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  have h2 : ExecLe (copyVia 1 2 10) s1.st (.norm {s1 with b := {s1.b with P := enc rest}}.st)
      (5 * (enc rest).length + 4) :=
    (hv_ex_copy (a := 1) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have h3 : ExecLe (copyVia 19 22 10) {s1 with b := {s1.b with P := enc rest}}.st
      (.norm {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate n true}.st) (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have h4 := siv_ex_skM (enc rest).length n rest
    {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate n true} hrest le_rfl rfl rfl
  simp only at h4
  set s4 : siv_S := ⟨⟨y, enc G, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate n true, [], [], [], []⟩
  have h4' : ExecLe siv_skM {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate n true}.st
      (.norm s4.st) ((n + 1) * (3 * (enc rest).length + 5)) := h4.cast (by simp [s4, G]) le_rfl
  set s5 : siv_S := ⟨⟨y, [], enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate n true, [], [], [], enc G⟩
  have h5 : ExecLe (hv_mvo 1 23) s4.st (.norm s5.st) (4 * (enc G).length + 4) :=
    (hv_ex_mvo (a := 1) (b := 23) (by decide) (by decide) (by decide) s4.st rfl).cast
      (by simp [s4, s5]) (by simp [s4])
  set s6 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate n true, [], [], [], enc G⟩
  have h6 : ExecLe (hv_mvo 2 1) s5.st (.norm s6.st) (4 * (enc rest).length + 4) :=
    (hv_ex_mvo (a := 2) (b := 1) (by decide) (by decide) (by decide) s5.st rfl).cast
      (by simp [s5, s6]) (by simp [s5])
  set s7 : siv_S := ⟨⟨y, enc rest, [], [], List.replicate n true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, List.replicate n true, [], [], [], enc G⟩
  have h7 : ExecLe (copyVia 19 4 10) s6.st (.norm s7.st) (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 4) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s6]; rw [siv_u_lo _ _ (by decide), hv_u4]; rfl) (by simp [s6])
  have h8 := siv_lift (c := hv_initS) (by decide) (s := s7) (hv_ex_initS n s7.b rfl rfl rfl)
  simp only [siv_glR_norm] at h8
  set s8 : siv_S := ⟨⟨y, enc rest, [], [], List.replicate n true, [], [], [], [],
    List.replicate n false, [], [], [], [], [], [], [], [], []⟩, List.replicate n true, [], [], [],
    enc G⟩
  have h8' : ExecLe hv_initS s7.st (.norm s8.st) (7 * n + 6) := h8.cast (by simp [s7, s8]) le_rfl
  have hi : dpv_PI rest n s8.b := by constructor <;> simp [s8]
  have h9 := dpv_ex_outL rest n hrest (hv_Tb n (enc rest).length (hv_Tsc n rest) + 2)
    (2 * y.length + 2 * (hv_Tb n (enc rest).length (hv_Tsc n rest) + 2) + 60 * n +
      30 * (enc rest).length + 80) y.length (enc rest).length rfl le_rfl G s8 hi rfl rfl
    rfl hG (fun r h => dpv_row_le rest r (List.mem_of_mem_drop h)) le_rfl
  simp only [s8] at h9
  refine (ExecLe.seq_norm (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
    (h6.seq_norm (h7.seq_norm h8'))))))) h9).cast (by simp [dpv_resR, n, G]) ?_
  have hGr : (enc G).length ≤ (enc rest).length := siv_length_enc_drop rest n
  have hn : 2 * n ≤ (enc (hr :: rest)).length := by rw [siv_length_enc_cons]; omega
  unfold dpv_Trun
  nlinarith

theorem dpv_ex_run_nil (y : Str) :
    ExecLe (.seq dpv_pre dpv_outL) (siv_s0 y (enc [])).st (.halt (dpv_resR [] y)) 2 :=
  (ExecLe.seq_halt (ExecLe.seq_halt (siv_ex_hdL_nil _ rfl))).cast rfl le_rfl

/-- Time bound of the verifier. -/
def dpv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 4

theorem dpv_bound (L Lm Ly n g Ts : ℕ) (hm : Lm ≤ 2 * L) (hy : Ly ≤ L) (hn : n ≤ L) (hg : g ≤ L)
    (hT : Ts ≤ 7 * (L * L) + 32 * L + 8) : dpv_Trun Lm Ly n g Ts + 20 * L + 20 ≤ dpv_Tver L := by
  have hW : hv_Tb n Lm Ts + 2 ≤ 14 * (L * L) + 164 * L + 98 := by unfold hv_Tb; omega
  have hC : 2 * Ly + 2 * (hv_Tb n Lm Ts + 2) + 60 * n + 30 * Lm + 80 ≤
      28 * (L * L) + 450 * L + 280 := by omega
  have h1 := Nat.mul_le_mul (show g + 1 ≤ L + 1 by omega) hC
  have h2 := Nat.mul_le_mul hy hW
  have h3 := Nat.mul_le_mul (show n + 1 ≤ L + 1 by omega) (show 3 * Lm + 5 ≤ 6 * L + 5 by omega)
  unfold dpv_Trun dpv_Tver
  have e : (L + 2) ^ 4 = (L + 2) * (L + 2) * ((L + 2) * (L + 2)) := by ring
  rw [e]
  nlinarith [Nat.zero_le L, Nat.mul_le_mul (Nat.zero_le L) (Nat.zero_le L)]

theorem dpv_exec_ver (z : Str) :
    ExecLe dpv_ver (init [z]).stk (.halt (dpv_res (dec z).1 (dec z).2)) (dpv_Tver z.length) := by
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
      (siv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 24
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, siv_S.st, siv_gl, siv_S.ex, hv_HS.st]
    · rw [siv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hcl := length_clauses_le w
  unfold dpv_res
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · rw [hc] at hM
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (dpv_ex_run_nil y)))).cast rfl ?_
    rw [htl]
    unfold dpv_Tver
    have : z.length + 2 ≤ (z.length + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  rw [hc] at hM hen hcl
  have hsep := sep_not_mem_clauses w
  rw [hc] at hsep
  have hR := dpv_ex_run hr rest y hsep
  have hLm : (enc rest).length ≤ 2 * z.length := by
    have := siv_length_enc_cons hr rest; omega
  have hn : 2 * hr.length ≤ (enc (hr :: rest)).length := by
    rw [siv_length_enc_cons]; omega
  have hg : (rest.drop hr.length).length ≤ z.length := by
    simp only [List.length_cons] at hcl; simp; omega
  have hsum := siv_length_enc rest
  have hTs : hv_Tsc hr.length rest ≤ 7 * (z.length * z.length) + 32 * z.length + 8 := by
    rw [hv_Tsc_eq]
    have := Nat.mul_le_mul (show rest.length ≤ z.length by simp at hcl; omega)
      (show 7 * hr.length + 20 ≤ 7 * z.length + 20 by omega)
    nlinarith
  have hb := dpv_bound z.length (enc rest).length y.length hr.length (rest.drop hr.length).length
    (hv_Tsc hr.length rest) hLm (by omega) (by omega) hg hTs
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  omega

theorem dpv_Tver_le (n : ℕ) : dpv_Tver n ≤ tb 14 n := by
  unfold dpv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 14 = (n + 2) ^ 10 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.DisjPaths
