import Pnp.Karp.UFVSProgD

/-!
# The UNDIRECTED FEEDBACK VERTEX SET reduction program: VERTEX COVER ≤ₚ UFVS

`ufp_redCmd`, on the bit string `x` on stack `0`, prints `ufp_T w` (`w = dec2 x`,
`Pnp/Karp/UFVSProgA.lean`) on stack `0`, in the layout `hv_HS` of the HAMILTONIAN CYCLE verifier:

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`, `clauses w = kr :: rows`;
2. `ufp_hdL` prints `zero ^ |kr| sep`, `hv_cntL` counts the remaining rows (`N`, `n` in unary);
3. `ufp_outL` prints the `n` original rows (`Pnp/Karp/UFVSProgB.lean`);
4. `ufp_toutL` prints the `n²` triangle rows (`Pnp/Karp/UFVSProgC.lean`, `UFVSProgD.lean`).

`ufp_lang`: `UFLang (ufp_T x) ↔ UFLang (UFI x)`, so `vc_le_uf_of` follows from
`FunBridge.computable_of_cmd_code` (time bound `tb 17`).
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.VertexCover

/-- Everything after parsing. -/
def ufp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq ufp_hdL (.seq hv_cntL (.seq (copyVia 4 5 10) (.seq (.push 6 true)
    (.seq (.push 6 false) (.seq ufp_outL (.seq (drain 6) (.seq (copyVia 4 5 10)
    (.seq (.push 6 true) (.seq (.push 6 false) ufp_toutL))))))))))

/-- The printed word of the rows. -/
def ufp_out : List (List SatSym) → List SatSym
  | [] => []
  | kr :: rows => (List.replicate kr.length zero ++ [sep]) ++
      (ufp_oRows rows 0 rows.length ++ ufp_tRows rows 0 rows.length)

theorem ufp_out_eq (w : List SatSym) : ufp_out (clauses w) = ufp_T w := by
  unfold ufp_T
  rcases clauses w with _ | ⟨kr, rows⟩
  · rfl
  · simp only [ufp_out, ufp_M_eq]

theorem ufp_ex_I0 (c : Cmd) (s : hv_HS) (hI : s.I = []) :
    ExecLe (.loop (.pop 5 .brk c c)) s.st (.norm s.st) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast rfl le_rfl

/-- The bound of the main phase. -/
def ufp_B (A : ℕ) : ℕ := 400 * A ^ 4

theorem ufp_Pt_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    ufp_Pt L (n + 1) ≤ 100 * (((enc L).length + 2) * ((enc L).length + 2)) := by
  have hS : (L.map List.length).sum ≤ (enc L).length := by
    have := sum_length_le L
    simp only [enc, length_flatMap_ic]; omega
  simp only [ufp_Pt, ufp_P, hv_Tsc_eq, hl]
  generalize (enc L).length = E at hS hn ⊢
  generalize (L.map List.length).sum = S at hS ⊢
  have := Nat.mul_le_mul hn hn
  nlinarith

theorem ufp_A3 (A : ℕ) (hA : 2 ≤ A) : A * (100 * (A * A) + 1) + 7 * A + 21 ≤ 130 * (A * (A * A)) := by
  nlinarith [Nat.mul_le_mul hA hA, Nat.mul_le_mul (Nat.mul_le_mul hA hA) hA]

theorem ufp_Pr_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    ufp_Pr L n (n + 1) + 1 ≤ 130 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := ufp_Pt_bd L n hl hn
  have h0 : ufp_P L (n + 1) ≤ ufp_Pt L (n + 1) := by simp only [ufp_Pt]; omega
  have h3 := ufp_A3 ((enc L).length + 2) (by omega)
  have := Nat.mul_le_mul (show n ≤ (enc L).length + 2 by omega)
    (show ufp_P L (n + 1) + 1 ≤ 100 * (((enc L).length + 2) * ((enc L).length + 2)) + 1 by omega)
  simp only [ufp_Pr]; omega

theorem ufp_Ptr_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    ufp_Ptr L n (n + 1) + 1 ≤ 130 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := ufp_Pt_bd L n hl hn
  have h3 := ufp_A3 ((enc L).length + 2) (by omega)
  have := Nat.mul_le_mul (show n ≤ (enc L).length + 2 by omega)
    (show ufp_Pt L (n + 1) + 1 ≤ 100 * (((enc L).length + 2) * ((enc L).length + 2)) + 1 by omega)
  simp only [ufp_Ptr]; omega

theorem ufp_bd (E k r n Pr Ptr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPr : Pr + 1 ≤ 130 * ((E + 2) * ((E + 2) * (E + 2))))
    (hPtr : Ptr + 1 ≤ 130 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (5 * k + 6 + (3 * r + 2 + (5 * n + 4 + (1 + (1 + (n * (Pr + 1) + 2 +
      (2 * (n + 2) + 2 + (5 * n + 4 + (1 + (1 + (n * (Ptr + 1) + 2))))))))))) ≤
    ufp_B (E + 2) := by
  unfold ufp_B
  generalize hA : E + 2 = A at hPr hPtr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPr
  have m2 := Nat.mul_le_mul (show n ≤ A by omega) hPtr
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (130 * (A * (A * A))) = 130 * (A * (A * (A * A))) := by ring
  have h4 : 8 * A ≤ A * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  rw [e4]
  omega

theorem ufp_ex_main_nil :
    ∃ s : hv_HS, ExecLe ufp_main (hv_s0 [] (enc [])).st (.norm s.st) (ufp_B 2) ∧
      s.R = rv (ufp_out []) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc [])).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := ufp_ex_hdL_nil {hv_s0 [] (enc []) with Q := enc []} rfl
  have h3 := hv_ex_cntL [] {hv_s0 [] (enc []) with Q := enc []} rfl
  simp only [List.count_nil, List.replicate_zero, List.nil_append] at h3
  set s3 : hv_HS := {hv_s0 [] (enc []) with Q := [], N := []}
  have h4 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s3.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h4
  have h5 := ExecLe.push 6 true {s3 with I := s3.N ++ s3.I}.st
  rw [hv_u6] at h5
  have h6 := ExecLe.push 6 false {s3 with I := s3.N ++ s3.I, X := true :: s3.X}.st
  rw [hv_u6] at h6
  set s6 : hv_HS := {s3 with I := s3.N ++ s3.I, X := false :: true :: s3.X}
  have h7 := ufp_ex_I0 ufp_row s6 rfl
  have h8 := hv_ex_drain 6 s6.st
  rw [hv_u6] at h8
  have h9 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s6 with X := []}.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h9
  have h10 := ExecLe.push 6 true {s6 with X := [], I := s6.N ++ s6.I}.st
  rw [hv_u6] at h10
  have h11 := ExecLe.push 6 false {s6 with X := true :: [], I := s6.N ++ s6.I}.st
  rw [hv_u6] at h11
  have h12 := ufp_ex_I0 ufp_trow {s6 with X := false :: true :: [], I := s6.N ++ s6.I} rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))
  refine ⟨_, hall.cast rfl ?_, rfl⟩
  simp [ufp_B, s6, s3, enc]

theorem ufp_ex_main (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe ufp_main (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (ufp_B ((enc (kr :: rows)).length + 2)) ∧ s.R = rv (ufp_out (kr :: rows)) := by
  set rest := rows.flatMap (· ++ [sep])
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc (kr :: rows))).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := ufp_ex_hdL kr rest {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} [] hkr hencL rfl
  set H := List.replicate kr.length zero ++ [sep]
  have h3 := hv_ex_cntL rest {hv_s0 [] (enc (kr :: rows)) with Q := rest.flatMap ic, R := rv ([] ++ H)} rfl
  rw [hv_count_sep rows hrs] at h3
  simp only [List.append_nil] at h3
  set s3 : hv_HS :=
    {hv_s0 [] (enc (kr :: rows)) with Q := [], R := rv ([] ++ H), N := List.replicate rows.length true}
  have h4 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s3.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h4
  have h5 := ExecLe.push 6 true {s3 with I := s3.N ++ s3.I}.st
  rw [hv_u6] at h5
  have h6 := ExecLe.push 6 false {s3 with I := s3.N ++ s3.I, X := true :: s3.X}.st
  rw [hv_u6] at h6
  set s6 : hv_HS := {s3 with I := s3.N ++ s3.I, X := false :: true :: s3.X}
  have h7 := ufp_ex_outL kr rows hsep rows.length 0 s6 ([] ++ H) (by omega) (by simp [s6, s3]) rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  set s7 : hv_HS :=
    {s6 with R := rv ([] ++ H ++ ufp_oRows rows 0 rows.length), X := dp_oh (0 + rows.length + 1), I := []}
  have h8 := hv_ex_drain 6 s7.st
  rw [hv_u6] at h8
  have h9 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s7 with X := []}.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h9
  have h10 := ExecLe.push 6 true {s7 with X := [], I := s7.N ++ s7.I}.st
  rw [hv_u6] at h10
  have h11 := ExecLe.push 6 false {s7 with X := true :: [], I := s7.N ++ s7.I}.st
  rw [hv_u6] at h11
  have h12 := ufp_ex_toutL kr rows hsep rows.length 0 {s7 with X := false :: true :: [], I := s7.N ++ s7.I}
    ([] ++ H ++ ufp_oRows rows 0 rows.length) (by omega) (by simp [s7, s6, s3]) rfl rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · have hsl := sum_length_le rows
    have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
      rw [hencL, length_flatMap_ic]; simp; omega
    have hrl : rest.length = (rows.map List.length).sum + rows.length := by simp only [rest]; omega
    have hN3 : s3.N.length = rows.length := by simp [s3]
    have hN7 : s7.N.length = rows.length := by simp [s7, s6, s3]
    have hX7 : (s7.st 6).length = rows.length + 2 := by simp [s7, dp_length_oh]
    rw [hX7]
    have hb := ufp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (ufp_Pr (kr :: rows) rows.length (rows.length + 1))
      (ufp_Ptr (kr :: rows) rows.length (rows.length + 1)) hE (by omega) (ufp_Pr_bd (kr :: rows) rows.length rfl (by omega))
      (ufp_Ptr_bd (kr :: rows) rows.length rfl (by omega))
    omega
  · simp [ufp_out, H, List.append_assoc]

theorem ufp_ex_main_all (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe ufp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (ufp_B ((enc L).length + 2)) ∧ s.R = rv (ufp_out L) := by
  rcases L with _ | ⟨kr, rows⟩
  · exact ufp_ex_main_nil
  · exact ufp_ex_main kr rows hsep

/-- The reduction program. -/
def ufp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) ufp_main))

theorem ufp_tb (X t : ℕ) (ht : t ≤ X) :
    2 * X + 3 + (4 * X + 6) + (2 * (2 * t) + 2) + ufp_B (2 * t + 2) ≤ tb 17 X := by
  unfold ufp_B tb
  have h1 : (2 * t + 2) ^ 4 ≤ (2 * (X + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e1 : (2 * (X + 2)) ^ 4 = 16 * (X + 2) ^ 4 := by ring
  have e2 : (X + 2) ^ 17 = (X + 2) ^ 13 * (X + 2) ^ 4 := by ring
  have h13 : 2 ^ 13 ≤ (X + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have h4 : X + 2 ≤ (X + 2) ^ 4 := by
    calc X + 2 = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 8192 * (X + 2) ^ 4 ≤ (X + 2) ^ 13 * (X + 2) ^ 4 :=
    Nat.mul_le_mul_right _ (le_trans (by norm_num) h13)
  rw [e2]
  omega

theorem ufp_exec_redCmd (x : Str) : ∃ σ', ExecLe ufp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((ufp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ₁ := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ₁ (by simp [σ₁, he 4 (by decide)])
  set σ₂ := update σ₁ 4 (((trunc w).flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 4 []) 1 ((σ₂ 4).reverse ++ σ₂ 1) =
      (hv_s0 [] (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 4 by omega]
  rw [hσ] at p3
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  obtain ⟨s, p4, hs⟩ := ufp_ex_main_all (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs, ufp_out_eq]; rfl

/-- **VERTEX COVER ≤ₚ UNDIRECTED FEEDBACK VERTEX SET** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `UFI`. -/
theorem vc_le_uf_of (h : ∀ x, VCLang x ↔ UFLang (UFI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang UFLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    ufp_redCmd 0 17 (fun x => ufp_T (FunBridge.dec2 x))
    (fun x => ufp_exec_redCmd x)
    ufp_T (fun t => (congrArg ufp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨ufp_T, hc, fun x => (h x).trans (ufp_lang x).symm⟩

end Pnp.Karp.UFVS
