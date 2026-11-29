import Pnp.Karp.IndSubIsoVer

/-!
# INDUCED SUBGRAPH ISOMORPHISM ∈ NP: the whole verifier

As `Pnp/Karp/SubIsoVer.lean` (`siv_ver`), with the outer loop `isv_outL`
(`Pnp/Karp/IndSubIsoVer.lean`).
-/

namespace Pnp.Karp.IndSubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

/-- The verifier. -/
def isv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq siv_pre isv_outL)))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def isv_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | hr :: rest => isv_outF (rest.drop hr.length) (rest.drop hr.length).length hr.length y
      hr.length y (List.replicate (rest.drop hr.length).length false) [true] rest

/-- The answer of the verifier on `(w, y)`. -/
def isv_res (w : List SatSym) (y : Str) : Bool := isv_resR (clauses w) y

theorem isv_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq siv_pre isv_outL) (siv_s0 y (enc rows)).st (.halt (isv_resR rows y))
      (siv_Trun (enc rows).length y.length (rows.headD []).length
        ((rows.drop 1).drop (rows.headD []).length).length
        (hv_Tsc ((rows.drop 1).drop (rows.headD []).length).length
          ((rows.drop 1).drop (rows.headD []).length))) := by
  rcases rows with _ | ⟨hr, rest⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (siv_ex_hdL_nil _ rfl))).cast rfl
      (by unfold siv_Trun; omega)
  have hhr : sep ∉ hr := hsep hr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  simp only [List.headD_cons, List.drop_one, List.tail_cons]
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have hG : ∀ r ∈ G, sep ∉ r := siv_enc_sep rest hrest h
  have e0 := enc_cons hr rest
  have h1 := siv_ex_hdL (enc rest) hr (siv_s0 y (enc (hr :: rest))) hhr e0
  simp only at h1
  set s1 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h1' : ExecLe siv_hdL (siv_s0 y (enc (hr :: rest))).st (.norm s1.st) (3 * h + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  have h2 : ExecLe (copyVia 1 2 10) s1.st (.norm {s1 with b := {s1.b with P := enc rest}}.st)
      (5 * (enc rest).length + 4) :=
    (hv_ex_copy (a := 1) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have h3 : ExecLe (copyVia 19 22 10) {s1 with b := {s1.b with P := enc rest}}.st
      (.norm {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have hLr : (enc rest).length ≤ (enc (hr :: rest)).length := by
    rw [siv_length_enc_cons]; omega
  have h4 := siv_ex_skM (enc rest).length h rest
    {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true} hrest le_rfl rfl rfl
  simp only at h4
  set s4 : siv_S := ⟨⟨y, enc G, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h4' : ExecLe siv_skM {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st
      (.norm s4.st) ((h + 1) * (3 * (enc rest).length + 5)) := h4.cast (by simp [s1, s4, G]) le_rfl
  have h5 : ExecLe (copyVia 1 3 10) s4.st (.norm {s4 with b := {s4.b with Q := enc G}}.st)
      (5 * (enc G).length + 4) :=
    (hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s4]) (by simp [s4])
  have h6 := siv_lift (c := hv_cntL) (by decide) (s := {s4 with b := {s4.b with Q := enc G}})
    (hv_ex_cntL (G.flatMap (· ++ [sep])) {s4.b with Q := enc G} (by simp [enc]))
  rw [hv_count_sep G hG] at h6
  simp only [siv_glR_norm, List.append_nil] at h6
  set s6 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
  have h6' : ExecLe hv_cntL {s4 with b := {s4.b with Q := enc G}}.st (.norm s6.st)
      (3 * (G.flatMap (· ++ [sep])).length + 2) := h6.cast (by simp only [s4, List.append_nil]; rfl) le_rfl
  have h7 := siv_lift (c := hv_initS) (by decide) (s := s6) (hv_ex_initS n s6.b rfl rfl rfl)
  simp only [siv_glR_norm, List.append_nil] at h7
  set s7 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [],
    List.replicate n false, [], [], [], [], [], [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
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
    [true], List.replicate n false, [], [], [], [], [], [], [], [], []⟩, List.replicate h true, y,
    [], [], []⟩
  have h10' : ExecLe (copyVia 0 20 10)
      (update {s7 with b := {s7.b with I := List.replicate h true}}.st 8
        (true :: {s7 with b := {s7.b with I := List.replicate h true}}.st 8)) (.norm s10.st)
      (5 * y.length + 4) := h10.cast (by simp [s7, s10]) (by simp [s7])
  have hi : siv_OI G n h y s10 := by constructor <;> (try constructor) <;> simp [s10]
  have h11 := isv_ex_outL G n h y hG y.length (enc rest).length le_rfl h rest s10 hrest hi rfl rfl
    (by simp [s10]; omega) le_rfl le_rfl
  simp only [s10] at h11
  refine (ExecLe.seq_norm (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
    (h6'.seq_norm (h7'.seq_norm (h8.seq_norm (h9.seq_norm h10'))))))))) h11).cast
    (by simp [isv_resR, h, G, n]) ?_
  simp [s1, s4, s6, s7, s10]
  have hGr : (enc G).length ≤ (enc rest).length := siv_length_enc_drop rest h
  have hsum : (G.map List.length).sum + G.length ≤ (enc G).length := by
    simp only [enc, length_flatMap_ic]; rw [← sum_length_le]; omega
  set Lm := (enc (hr :: rest)).length
  have hmono : siv_Tob n h y.length (enc rest).length (siv_Tib n (enc G).length (hv_Tsc n G)) ≤
      siv_Tob n h y.length Lm (siv_Tib n Lm (hv_Tsc n G)) := by
    unfold siv_Tob siv_Tib siv_Tc; gcongr; all_goals omega
  have hm2 := Nat.mul_le_mul_left (h + 1) (Nat.add_le_add_right hmono 2)
  have hm3 := Nat.mul_le_mul_left (h + 1) (show 3 * (enc rest).length + 5 ≤ 3 * Lm + 5 by omega)
  unfold siv_Trun
  generalize (h + 1) * (siv_Tob n h y.length (enc rest).length
    (siv_Tib n (enc G).length (hv_Tsc n G)) + 2) = A at *
  generalize (h + 1) * (siv_Tob n h y.length Lm (siv_Tib n Lm (hv_Tsc n G)) + 2) = B at *
  generalize (h + 1) * (3 * (enc rest).length + 5) = C1 at *
  generalize (h + 1) * (3 * Lm + 5) = C2 at *
  omega

theorem isv_exec_ver (z : Str) :
    ExecLe isv_ver (init [z]).stk (.halt (isv_res (dec z).1 (dec z).2)) (siv_Tver z.length) := by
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
  have hR := isv_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hb := siv_run_bound (clauses w) z.length y.length (by omega) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  have := length_clauses_le w
  omega

end Pnp.Karp.IndSubIso
