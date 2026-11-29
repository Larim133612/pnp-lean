import Pnp.Karp.QAPVerA

/-!
# QUADRATIC ASSIGNMENT ∈ NP: the whole verifier

`qv_ver`: parse (`phaseA`, `trimC 2`, `move 2 1`), count the budget row into `H`
(`siv_hdL`, `hv_mvo 19 14`), then the SUBGRAPH ISOMORPHISM preparation `siv_pre` on the remaining
rows `nr :: rest` and the outer loop `qv_outL`.

`qv_exec_ver`: the program halts with `qv_res (dec z).1 (dec z).2` within
`qv_Tver |z| = 1000 (|z| + 2)^5 ≤ tb 15 |z|` steps.
-/

namespace Pnp.Karp.QAP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso Pnp.Karp.Tsp

def qv_pre0 : Cmd := .seq siv_hdL (hv_mvo 19 14)

def qv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq qv_pre0 (.seq siv_pre qv_outL))))

/-- The answer of the verifier on the rows after the budget row (budget `B`). -/
def qv_resR1 (rows : List (List SatSym)) (y : Str) (B : ℕ) : Bool :=
  match rows with
  | [] => false
  | hr :: rest => qv_outF (rest.drop hr.length) (rest.drop hr.length).length hr.length y
      hr.length y (List.replicate (rest.drop hr.length).length false) [true] rest B

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def qv_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | br :: rows => qv_resR1 rows y br.length

/-- The answer of the verifier on `(w, y)`. -/
def qv_res (w : List SatSym) (y : Str) : Bool := qv_resR (clauses w) y

/-- The state after reading the budget. -/
abbrev qv_s0 (y M : Str) (B : ℕ) : siv_S :=
  ⟨⟨y, M, [], [], [], [], [], [], [], [], [], [], [], [], List.replicate B true, [], [], [], []⟩,
    [], [], [], [], []⟩

/-- Time bound of the verifier. -/
def qv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 5

theorem qv_Tver_big (L : ℕ) : 40 * L + 40 ≤ qv_Tver L := by
  unfold qv_Tver
  have : L + 2 ≤ (L + 2) ^ 5 := Nat.le_self_pow (by omega) _
  omega

theorem qv_bound (L Lm Ly h n : ℕ) (D : List (List SatSym)) (hm : Lm ≤ 2 * L) (hy : Ly ≤ L)
    (hh : h ≤ L) (hn : n ≤ L) (hD : (enc D).length ≤ 2 * L)
    (hT : hv_Tsc n D ≤ 7 * (L * L) + 32 * L + 8) :
    30 * Lm + 10 * Ly + 20 * h + 20 * n + 60 + (h + 1) * (3 * Lm + 5) +
      (h + 1) * (siv_Tob n h Ly Lm (qv_Tib n D Lm) + 2) + 30 * L + 30 ≤ qv_Tver L := by
  set P := L + 2 with hP
  have hP2 : 2 ≤ P := by omega
  have hP2' : P ^ 2 = L * L + 4 * L + 4 := by rw [hP]; ring
  have hPP : 4 ≤ P ^ 2 := by nlinarith
  have hP3 : 4 * P ≤ P ^ 3 := by
    have : P ^ 3 = P ^ 2 * P := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hPP
  have hP4 : 8 * P ≤ P ^ 4 := by
    have : P ^ 4 = P ^ 3 * P := by ring
    rw [this]; nlinarith
  have hTu : qv_Tu n D + 4 ≤ 21 * P ^ 2 := by unfold qv_Tu; nlinarith
  have hTib : qv_Tib n D Lm + 1 ≤ 51 * P ^ 3 := by
    unfold qv_Tib
    have := Nat.mul_le_mul (show Lm + 1 ≤ 2 * P by omega) hTu
    have e : 2 * P * (21 * P ^ 2) = 42 * P ^ 3 := by ring
    omega
  have hTob : siv_Tob n h Ly Lm (qv_Tib n D Lm) + 2 ≤ 70 * P ^ 4 := by
    unfold siv_Tob
    have := Nat.mul_le_mul (show h + 1 ≤ P by omega) hTib
    have e : P * (51 * P ^ 3) = 51 * P ^ 4 := by ring
    omega
  have h1 := Nat.mul_le_mul (show h + 1 ≤ P by omega) hTob
  have e1 : P * (70 * P ^ 4) = 70 * P ^ 5 := by ring
  have h2 := Nat.mul_le_mul (show h + 1 ≤ P by omega) (show 3 * Lm + 5 ≤ 6 * P by omega)
  have h5 : 8 * P ≤ P ^ 5 := by
    have : P ^ 5 = P ^ 4 * P := by ring
    rw [this]; nlinarith
  have hPsq : P * (6 * P) = 6 * P ^ 2 := by ring
  have h52 : P ^ 2 ≤ P ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold qv_Tver
  rw [← hP]
  omega

theorem qv_ex_run1 (rows : List (List SatSym)) (y : Str) (B L : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (hL : (enc rows).length ≤ 2 * L) (hy : y.length ≤ L) :
    ExecLe (.seq siv_pre qv_outL) (qv_s0 y (enc rows) B).st (.halt (qv_resR1 rows y B))
      (qv_Tver L - 30 * L - 30) := by
  rcases rows with _ | ⟨hr, rest⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (siv_ex_hdL_nil _ rfl))).cast rfl
      (by have := qv_Tver_big L; omega)
  have hhr : sep ∉ hr := hsep hr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  set Hb := List.replicate B true
  have hG : ∀ r ∈ G, sep ∉ r := siv_enc_sep rest hrest h
  have e0 := enc_cons hr rest
  have h1 := siv_ex_hdL (enc rest) hr (qv_s0 y (enc (hr :: rest)) B) hhr e0
  simp only at h1
  set s1 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], Hb, [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h1' : ExecLe siv_hdL (qv_s0 y (enc (hr :: rest)) B).st (.norm s1.st) (3 * h + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  have h2 : ExecLe (copyVia 1 2 10) s1.st (.norm {s1 with b := {s1.b with P := enc rest}}.st)
      (5 * (enc rest).length + 4) :=
    (hv_ex_copy (a := 1) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have h3 : ExecLe (copyVia 19 22 10) {s1 with b := {s1.b with P := enc rest}}.st
      (.norm {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st)
      (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have hLr : (enc rest).length ≤ (enc (hr :: rest)).length := by
    rw [siv_length_enc_cons]; omega
  have h4 := siv_ex_skM (enc rest).length h rest
    {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true} hrest le_rfl rfl rfl
  simp only at h4
  set s4 : siv_S := ⟨⟨y, enc G, enc rest, [], [], [], [], [], [], [], [], [], [], [], Hb, [], [],
    [], []⟩, List.replicate h true, [], [], [], []⟩
  have h4' : ExecLe siv_skM
      {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st
      (.norm s4.st) ((h + 1) * (3 * (enc rest).length + 5)) := h4.cast (by simp [s1, s4, G]) le_rfl
  have h5 : ExecLe (copyVia 1 3 10) s4.st (.norm {s4 with b := {s4.b with Q := enc G}}.st)
      (5 * (enc G).length + 4) :=
    (hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s4]) (by simp [s4])
  have h6 := siv_lift (c := hv_cntL) (by decide) (s := {s4 with b := {s4.b with Q := enc G}})
    (hv_ex_cntL (G.flatMap (· ++ [sep])) {s4.b with Q := enc G} (by simp [enc]))
  rw [hv_count_sep G hG] at h6
  simp only [siv_glR_norm, List.append_nil] at h6
  set s6 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [], [], [], [], [],
    [], Hb, [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
  have h6' : ExecLe hv_cntL {s4 with b := {s4.b with Q := enc G}}.st (.norm s6.st)
      (3 * (G.flatMap (· ++ [sep])).length + 2) :=
    h6.cast (by simp only [s4, List.append_nil]; rfl) le_rfl
  have h7 := siv_lift (c := hv_initS) (by decide) (s := s6) (hv_ex_initS n s6.b rfl rfl rfl)
  simp only [siv_glR_norm, List.append_nil] at h7
  set s7 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [],
    List.replicate n false, [], [], [], [], Hb, [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
  have h7' : ExecLe hv_initS s6.st (.norm s7.st) (7 * n + 6) := h7.cast (by simp [s6, s7]) le_rfl
  have h8 : ExecLe (copyVia 19 5 10) s7.st
      (.norm {s7 with b := {s7.b with I := List.replicate h true}}.st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 5) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s7]) (by simp [s7])
  have h9 := ExecLe.push 8 true {s7 with b := {s7.b with I := List.replicate h true}}.st
  have h10 := hv_ex_copy (a := 0) (b := 20) (by decide) (by decide) (by decide)
    (update {s7 with b := {s7.b with I := List.replicate h true}}.st 8
      (true :: {s7 with b := {s7.b with I := List.replicate h true}}.st 8)) (by simp [s7])
  set s10 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, List.replicate h true, [], [],
    [true], List.replicate n false, [], [], [], [], Hb, [], [], [], []⟩, List.replicate h true, y,
    [], [], []⟩
  have h10' : ExecLe (copyVia 0 20 10)
      (update {s7 with b := {s7.b with I := List.replicate h true}}.st 8
        (true :: {s7 with b := {s7.b with I := List.replicate h true}}.st 8)) (.norm s10.st)
      (5 * y.length + 4) := h10.cast (by simp [s7, s10]) (by simp [s7])
  have hi : qv_OI G n h y s10 := by constructor <;> (try constructor) <;> simp [s10]
  set Lm := (enc (hr :: rest)).length
  have h11 := qv_ex_outL G n h y hG y.length Lm le_rfl h rest B s10 hrest hi rfl rfl rfl
    (by simp [s10]; omega) le_rfl hLr
  simp only [s10] at h11
  refine (ExecLe.seq_norm (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
    (h6'.seq_norm (h7'.seq_norm (h8.seq_norm (h9.seq_norm h10'))))))))) h11).cast
    (by simp [qv_resR1, h, G, n]) ?_
  simp [s1, s4, s6, s7, s10]
  have hGr : (enc G).length ≤ (enc rest).length := siv_length_enc_drop rest h
  have hsum : (G.map List.length).sum + G.length ≤ (enc G).length := by
    simp only [enc, length_flatMap_ic]; rw [← sum_length_le]; omega
  have hhL : 2 * h ≤ Lm := by simp only [Lm]; rw [siv_length_enc_cons]; omega
  have hnL : n ≤ L := by
    have := siv_length_enc G; omega
  have hTs : hv_Tsc n G ≤ 7 * (L * L) + 32 * L + 8 := by
    rw [hv_Tsc_eq]
    have hs := siv_length_enc G
    have := Nat.mul_le_mul (show G.length ≤ L by omega)
      (show 7 * n + 20 ≤ 7 * L + 20 by omega)
    nlinarith
  have hb := qv_bound L Lm y.length h n G hL hy (by omega) hnL (by omega) hTs
  have hm3 := Nat.mul_le_mul_left (h + 1) (show 3 * (enc rest).length + 5 ≤ 3 * Lm + 5 by omega)
  generalize (h + 1) * (siv_Tob n h y.length Lm (qv_Tib n G Lm) + 2) = A at *
  generalize (h + 1) * (3 * (enc rest).length + 5) = C1 at *
  generalize (h + 1) * (3 * Lm + 5) = C2 at *
  omega

theorem qv_ex_run (rows : List (List SatSym)) (y : Str) (L : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (hL : (enc rows).length ≤ 2 * L) (hy : y.length ≤ L) :
    ExecLe (.seq qv_pre0 (.seq siv_pre qv_outL)) (siv_s0 y (enc rows)).st
      (.halt (qv_resR rows y)) (qv_Tver L - 20 * L - 20) := by
  rcases rows with _ | ⟨br, rest⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (siv_ex_hdL_nil _ rfl))).cast rfl
      (by have := qv_Tver_big L; omega)
  have hbr : sep ∉ br := hsep br (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  have h1 := siv_ex_hdL (enc rest) br (siv_s0 y (enc (br :: rest))) hbr (enc_cons br rest)
  simp only at h1
  set s0 := siv_s0 y (enc (br :: rest))
  have h2 := hv_ex_mvo (a := 19) (b := 14) (by decide) (by decide) (by decide)
    {s0 with b := {s0.b with M := enc rest}, NH := List.replicate br.length true ++ s0.NH}.st rfl
  have hLr : (enc rest).length + 2 * br.length + 2 ≤ 2 * L := by
    rw [siv_length_enc_cons] at hL; omega
  have h3 := qv_ex_run1 rest y br.length L hrest (by omega) hy
  have h2' : ExecLe (hv_mvo 19 14)
      {s0 with b := {s0.b with M := enc rest}, NH := List.replicate br.length true ++ s0.NH}.st
      (.norm (qv_s0 y (enc rest) br.length).st) (4 * br.length + 4) :=
    h2.cast (by simp [s0]) (by simp [s0])
  refine ((h1.seq_norm h2').seq_norm h3).cast (by simp [qv_resR]) ?_
  have := qv_Tver_big L
  omega

theorem qv_exec_ver (z : Str) :
    ExecLe qv_ver (init [z]).stk (.halt (qv_res (dec z).1 (dec z).2)) (qv_Tver z.length) := by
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
  have hR := qv_ex_run (clauses w) y z.length (sep_not_mem_clauses w) (by omega) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  have := length_clauses_le w
  have := qv_Tver_big z.length
  omega

theorem qv_Tver_le (n : ℕ) : qv_Tver n ≤ tb 15 n := by
  unfold qv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 15 = (n + 2) ^ 10 * (n + 2) ^ 5 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.QAP
