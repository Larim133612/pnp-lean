import Pnp.Karp.GraphHomVerB

/-!
# GRAPH HOMOMORPHISM ∈ NP: the whole verifier and its running time

`ghx_preC` (after parsing, the rows' code on stack `1`, the certificate on stack `0`):
count the header row `hr` (`siv_hdL`, `m = |hr|` marks on `19`), put `L = |enc rest|` marks on
`4`, move the first `m` rows (the rows of `H`) to stack `2` (`ghx_tkM`), rearrange so that stack
`1` holds the code of `H` and stack `2` the code of `G`, copy the marks to `19` and `5` and the
certificate to `20`.  Then the outer loop `ghx_outL` runs `L` times.
-/

namespace Pnp.Karp.GraphHom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

def ghx_preC : Cmd :=
  .seq siv_hdL (.seq (marks 1 4 10) (.seq (hv_mvo 19 22) (.seq ghx_tkM (.seq (hv_mvo 1 3)
    (.seq (move 2 1) (.seq (hv_mvo 3 2) (.seq (copyVia 4 19 10) (.seq (copyVia 4 5 10)
      (copyVia 0 20 10)))))))))

def ghx_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq ghx_preC ghx_outL)))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def ghx_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | hr :: rest => ghx_outF (rest.take hr.length) (enc rest).length y (enc rest).length y
      (rest.drop hr.length)

/-- The answer of the verifier on `(w, y)`. -/
def ghx_res (w : List SatSym) (y : Str) : Bool := ghx_resR (clauses w) y

/-- Cost of the run (main part). -/
def ghx_Trun (Lm Ly : ℕ) : ℕ :=
  50 * Lm + 5 * Ly + 60 + (Lm + 1) * (5 * Lm + 7) +
    (Lm + 1) * (ghx_Tob Lm Ly Lm (ghx_Tib Lm Lm (7 * (Lm * Lm) + 32 * Lm + 8)) + 2)

theorem ghx_length_enc_take (rs : List (List SatSym)) (m : ℕ) :
    (enc (rs.take m)).length ≤ (enc rs).length := by
  have : enc rs = enc (rs.take m) ++ enc (rs.drop m) := by
    simp only [enc]
    rw [← List.flatMap_append, ← List.flatMap_append, List.take_append_drop]
  rw [this, List.length_append]; omega

theorem ghx_Tsc_le (Hs : List (List SatSym)) (L Lm : ℕ) (hL : L ≤ Lm) (hH : (enc Hs).length ≤ Lm) :
    hv_Tsc L Hs ≤ 7 * (Lm * Lm) + 32 * Lm + 8 := by
  rw [hv_Tsc_eq]
  have := siv_length_enc Hs
  have h1 : Hs.length ≤ Lm := by omega
  have h2 := Nat.mul_le_mul h1 (show 7 * L + 20 ≤ 7 * Lm + 20 by omega)
  nlinarith

theorem ghx_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq ghx_preC ghx_outL) (siv_s0 y (enc rows)).st (.halt (ghx_resR rows y))
      (ghx_Trun (enc rows).length y.length) := by
  rcases rows with _ | ⟨hr, rest⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (siv_ex_hdL_nil _ rfl))).cast rfl
      (by unfold ghx_Trun; omega)
  have hhr : sep ∉ hr := hsep hr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  set m := hr.length
  set Hs := rest.take m
  set Gs := rest.drop m
  set L := (enc rest).length
  have hGs : ∀ r ∈ Gs, sep ∉ r := siv_enc_sep rest hrest m
  have hHs : ∀ r ∈ Hs, sep ∉ r := fun r h => hrest r (List.mem_of_mem_take h)
  have e0 := enc_cons hr rest
  have h1 := siv_ex_hdL (enc rest) hr (siv_s0 y (enc (hr :: rest))) hhr e0
  simp only at h1
  set s1 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate m true, [], [], [], []⟩
  have h1' : ExecLe siv_hdL (siv_s0 y (enc (hr :: rest))).st (.norm s1.st) (3 * m + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  set s2 : siv_S := ⟨⟨y, enc rest, [], [], List.replicate L true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, List.replicate m true, [], [], [], []⟩
  have h2 : ExecLe (marks 1 4 10) s1.st (.norm s2.st) (5 * L + 4) :=
    (ExecLe.of (exec_marks (a := 1) (d := 4) (t := 10) (by decide) (by decide) (by decide)
      s1.st rfl)).cast (by simp [s1, s2, ghx_u4, L]) (by simp [s1, L])
  set s3 : siv_S := ⟨⟨y, enc rest, [], [], List.replicate L true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, [], [], [], List.replicate m true, []⟩
  have h3 : ExecLe (hv_mvo 19 22) s2.st (.norm s3.st) (4 * m + 4) :=
    (hv_ex_mvo (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s2, s3]) (by simp [s2])
  set s4 : siv_S := ⟨⟨y, enc Gs, (enc Hs).reverse, [], List.replicate L true, [], [], [], [], [],
    [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h4 : ExecLe ghx_tkM s3.st (.norm s4.st) ((m + 1) * (5 * L + 7)) :=
    (ghx_ex_tkM L m rest s3.st hrest le_rfl (by simp [s3]) (by simp [s3])).cast
      (by simp [s3, s4, Hs, Gs]) le_rfl
  set s5 : siv_S := ⟨⟨y, [], (enc Hs).reverse, enc Gs, List.replicate L true, [], [], [], [], [],
    [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h5 : ExecLe (hv_mvo 1 3) s4.st (.norm s5.st) (4 * (enc Gs).length + 4) :=
    (hv_ex_mvo (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s4, s5]) (by simp [s4])
  set s6 : siv_S := ⟨⟨y, enc Hs, [], enc Gs, List.replicate L true, [], [], [], [], [],
    [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h6 : ExecLe (move 2 1) s5.st (.norm s6.st) (2 * (enc Hs).length + 2) :=
    (ExecLe.of (exec_move (a := 2) (b := 1) (by decide) _ s5.st rfl)).cast
      (by simp [s5, s6]) (by simp [s5])
  set s7 : siv_S := ⟨⟨y, enc Hs, enc Gs, [], List.replicate L true, [], [], [], [], [],
    [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h7 : ExecLe (hv_mvo 3 2) s6.st (.norm s7.st) (4 * (enc Gs).length + 4) :=
    (hv_ex_mvo (a := 3) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s6, s7]) (by simp [s6])
  set s8 : siv_S := ⟨⟨y, enc Hs, enc Gs, [], List.replicate L true, [], [], [], [], [],
    [], [], [], [], [], [], [], [], []⟩, List.replicate L true, [], [], [], []⟩
  have h8 : ExecLe (copyVia 4 19 10) s7.st (.norm s8.st) (5 * L + 4) :=
    (hv_ex_copy (a := 4) (b := 19) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s7, s8]) (by simp [s7])
  set s9 : siv_S := ⟨⟨y, enc Hs, enc Gs, [], List.replicate L true, List.replicate L true, [], [],
    [], [], [], [], [], [], [], [], [], [], []⟩, List.replicate L true, [], [], [], []⟩
  have h9 : ExecLe (copyVia 4 5 10) s8.st (.norm s9.st) (5 * L + 4) :=
    (hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s8, s9]) (by simp [s8])
  set s10 : siv_S := ⟨⟨y, enc Hs, enc Gs, [], List.replicate L true, List.replicate L true, [], [],
    [], [], [], [], [], [], [], [], [], [], []⟩, List.replicate L true, y, [], [], []⟩
  have h10 : ExecLe (copyVia 0 20 10) s9.st (.norm s10.st) (5 * y.length + 4) :=
    (hv_ex_copy (a := 0) (b := 20) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s9, s10]) (by simp [s9])
  have hi : ghx_OI Hs L y s10 := by constructor <;> (try constructor) <;> simp [s10]
  have hGL : (enc Gs).length ≤ L := siv_length_enc_drop rest m
  have hHL : (enc Hs).length ≤ L := ghx_length_enc_take rest m
  have h11 := ghx_ex_outL Hs L y hHs y.length L le_rfl L Gs s10 hGs hi rfl rfl le_rfl hGL
  simp only [s10] at h11
  refine (ExecLe.seq_norm (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm (h7.seq_norm (h8.seq_norm (h9.seq_norm h10))))))))) h11).cast
    (by simp [ghx_resR, m, Hs, Gs, L]) ?_
  set Lm := (enc (hr :: rest)).length
  have hLm : 2 * m + 2 + L = Lm := by simp only [Lm, L, m]; rw [siv_length_enc_cons]
  have hTs := ghx_Tsc_le Hs L Lm (by omega) (by omega)
  have hmono : ghx_Tob L y.length L (ghx_Tib L (enc Hs).length (hv_Tsc L Hs)) ≤
      ghx_Tob Lm y.length Lm (ghx_Tib Lm Lm (7 * (Lm * Lm) + 32 * Lm + 8)) := by
    unfold ghx_Tob ghx_Tib ghx_Tc; gcongr <;> omega
  have hm2 := Nat.mul_le_mul (show L + 1 ≤ Lm + 1 by omega) (Nat.add_le_add_right hmono 2)
  have hm3 := Nat.mul_le_mul (show m + 1 ≤ Lm + 1 by omega)
    (show 5 * L + 7 ≤ 5 * Lm + 7 by omega)
  unfold ghx_Trun
  generalize (L + 1) * (ghx_Tob L y.length L (ghx_Tib L (enc Hs).length (hv_Tsc L Hs)) + 2)
    = A at *
  generalize (Lm + 1) * (ghx_Tob Lm y.length Lm (ghx_Tib Lm Lm (7 * (Lm * Lm) + 32 * Lm + 8))
    + 2) = B at *
  generalize (m + 1) * (5 * L + 7) = C1 at *
  generalize (Lm + 1) * (5 * Lm + 7) = C2 at *
  omega

/-- Time bound of the verifier. -/
def ghx_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 4

theorem ghx_bound (Z Lm Ly : ℕ) (hm : Lm ≤ Z) (hy : Ly ≤ Z) :
    ghx_Trun Lm Ly + 20 * Z + 20 ≤ ghx_Tver Z := by
  have h1 : ghx_Trun Lm Ly ≤ ghx_Trun Z Z := by
    unfold ghx_Trun ghx_Tob ghx_Tib ghx_Tc; gcongr
  have h2 : ghx_Trun Z Z + 20 * Z + 20 ≤ ghx_Tver Z := by
    unfold ghx_Trun ghx_Tob ghx_Tib ghx_Tc ghx_Tver
    ring_nf
    nlinarith [Nat.zero_le Z, Nat.zero_le (Z ^ 2), Nat.zero_le (Z ^ 3), Nat.zero_le (Z ^ 4)]
  omega

theorem ghx_exec_ver (z : Str) :
    ExecLe ghx_ver (init [z]).stk (.halt (ghx_res (dec z).1 (dec z).2)) (ghx_Tver z.length) := by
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
  have hR := ghx_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hb := ghx_bound z.length (enc (clauses w)).length y.length (by omega) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  omega

theorem ghx_Tver_le (n : ℕ) : ghx_Tver n ≤ tb 14 n := by
  unfold ghx_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 14 = (n + 2) ^ 10 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.GraphHom
