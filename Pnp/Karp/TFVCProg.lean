import Pnp.Karp.TFVCProgA

/-!
# The triangle-free VERTEX COVER reduction program: TFIS ≤ₚ TFVC

`tvp_redCmd`, on the bit string `x` on stack `0`, prints `tvp_T (dec2 x)`
(`Pnp/Karp/TFVCProgA.lean`) on stack `0`, in the layout `hv_HS`:

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`;
2. if it is empty nothing is printed; otherwise `clauses w = kr :: rows`:
3. `tvp_kL` reads `k = |kr|` into `P`, `hv_cntL` counts the rows (`N`), `Z := N`;
4. `tvp_subL`: `Z := n - k`, `F := k - n`;
5. if `F` is empty (`k ≤ n`): `zero ^ (n - k) sep` (`BipDS.bdp_rep`), then the rows
   `UFVS.ufp_outL`; otherwise nothing.

`tvp_lang` and `FunBridge.computable_of_cmd_code` (time bound `tb 17`) give `tfis_le_tfvc_of`.
-/

namespace Pnp.Karp.TFVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.TFIS

/-- Print the header and the rows. -/
def tvp_pr : Cmd :=
  .seq (BipDS.bdp_rep [zero]) (.seq (dp_em [sep]) (.seq (copyVia 4 5 10)
    (.seq (.push 6 true) (.seq (.push 6 false) UFVS.ufp_outL))))

def tvp_body : Cmd :=
  .seq (copyVia 1 3 10) (.seq tvp_kL (.seq hv_cntL (.seq (copyVia 4 8 10)
    (.seq tvp_subL (.pop 13 tvp_pr .skip .skip)))))

def tvp_main : Cmd :=
  .seq (copyVia 1 9 10) (.pop 9 .skip (.seq (drain 9) tvp_body) (.seq (drain 9) tvp_body))

/-- The printed word for `kr :: rows`. -/
def tvp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  if rows.length < kr.length then [] else
    (List.replicate (rows.length - kr.length) zero ++ [sep]) ++
      UFVS.ufp_oRows rows 0 rows.length

/-- The cost bound of the body. -/
def tvp_TB (E k r n Pr : ℕ) : ℕ :=
  5 * E + 4 + (4 * k + 4) + (3 * r + 2) + (5 * n + 4) + (4 * k + 2) + 1 +
    (15 * n + 20 + n * (Pr + 1))

theorem tvp_ex_body (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe tvp_body (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (tvp_TB (enc (kr :: rows)).length kr.length (rows.flatMap (· ++ [sep])).length
        rows.length (UFVS.ufp_Pr (kr :: rows) rows.length (rows.length + 1))) ∧
      s.R = rv (tvp_out kr rows) := by
  set rest := rows.flatMap (· ++ [sep])
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc (kr :: rows))).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := tvp_ex_kL kr rest {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} hkr hencL
  simp only [List.append_nil] at h2
  have h3 := hv_ex_cntL rest
    {hv_s0 [] (enc (kr :: rows)) with Q := rest.flatMap ic, P := List.replicate kr.length true}
    rfl
  rw [hv_count_sep rows hrs] at h3
  simp only [List.append_nil] at h3
  set s3 : hv_HS := {hv_s0 [] (enc (kr :: rows)) with Q := [], P := List.replicate kr.length true, N := List.replicate rows.length true}
  have h4 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s3.st rfl
  simp only [hv_st4, hv_st8, hv_u8] at h4
  have h5 := tvp_ex_subL kr.length rows.length {s3 with Z := s3.N ++ s3.Z} rfl (by simp [s3])
  set s5 : hv_HS := {s3 with Z := List.replicate (rows.length - kr.length) true, P := [], F := List.replicate (kr.length - rows.length) true}
  have h5' : ExecLe tvp_subL {s3 with Z := s3.N ++ s3.Z}.st (.norm s5.st)
      (4 * kr.length + 2) := h5.cast (by simp [s5, s3]) le_rfl
  have hsl := sum_length_le rows
  have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
    rw [hencL, length_flatMap_ic]; simp; omega
  by_cases hk : rows.length < kr.length
  · have hF : s5.F = true :: List.replicate (kr.length - rows.length - 1) true := by
      simp only [s5]; rw [← List.replicate_succ]; congr 1; omega
    have hq : ExecLe (.pop 13 tvp_pr .skip .skip) s5.st
        (.norm {s5 with F := List.replicate (kr.length - rows.length - 1) true}.st) 2 :=
      ExecLe.pop_cons (b := true) (by simpa using hF)
        (by rw [if_pos rfl, hv_u13]; exact ExecLe.skip _)
    refine ⟨_, (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5'.seq_norm hq))))).cast rfl ?_, ?_⟩
    · simp only [tvp_TB, s3, List.length_replicate]; omega
    · simp [s5, s3, tvp_out, hk, rv]
  · have hF : s5.F = [] := by simp only [s5]; rw [List.replicate_eq_nil_iff]; omega
    have h6 := BipDS.bdp_ex_rep [zero] (rows.length - kr.length) s5 [] rfl rfl
    have h7 := dp_ex_em [sep] _ {s5 with Z := [], R := rv ([] ++ (List.replicate (rows.length - kr.length) [zero]).flatten)} rfl
    set H := [] ++ (List.replicate (rows.length - kr.length) [zero]).flatten ++ [sep]
    set s7 : hv_HS := {s5 with Z := [], R := rv H}
    have h8 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s7.st rfl
    simp only [hv_st4, hv_st5, hv_u5] at h8
    have h9 := ExecLe.push 6 true {s7 with I := s7.N ++ s7.I}.st
    rw [hv_u6] at h9
    have h10 := ExecLe.push 6 false {s7 with I := s7.N ++ s7.I, X := true :: s7.X}.st
    rw [hv_u6] at h10
    set s10 : hv_HS := {s7 with I := s7.N ++ s7.I, X := false :: true :: s7.X}
    have h11 := UFVS.ufp_ex_outL kr rows hsep rows.length 0 s10 H (by omega)
      (by simp [s10, s7, s5, s3]) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    have hpr := h6.seq_norm (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm h11))))
    have hq : ExecLe (.pop 13 tvp_pr .skip .skip) s5.st (.norm _) _ :=
      ExecLe.pop_nil (by simpa using hF) hpr
    refine ⟨_, (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5'.seq_norm hq))))).cast rfl ?_, ?_⟩
    · simp only [tvp_TB, s3, s7, s5, List.length_replicate,
        List.length_singleton]
      have : (rows.length - kr.length) * (2 * 1 + 3) ≤ 5 * rows.length := by
        have := Nat.mul_le_mul_right (2 * 1 + 3) (Nat.sub_le rows.length kr.length); omega
      omega
    · simp only [tvp_out, hk, if_false, H]
      simp [List.append_assoc]

/-- The printed word of the rows. -/
def tvp_TT : List (List SatSym) → List SatSym
  | [] => []
  | kr :: rows => tvp_out kr rows

theorem tvp_TT_eq (w : List SatSym) : tvp_TT (clauses w) = tvp_T w := by
  unfold tvp_T
  rcases clauses w with _ | ⟨kr, rows⟩
  · rfl
  · rfl

theorem tvp_bd (E k r n Pr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPr : Pr + 1 ≤ 130 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (1 + (2 * E + 2 + tvp_TB E k r n Pr)) ≤ UFVS.ufp_B (E + 2) := by
  unfold UFVS.ufp_B tvp_TB
  generalize hA : E + 2 = A at hPr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPr
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (130 * (A * (A * A))) = 130 * (A * (A * (A * A))) := by ring
  have h4 : 80 * A ≤ 10 * (A * (A * (A * A))) := by
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  rw [e4]
  omega

theorem tvp_ex_main (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe tvp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧ s.R = rv (tvp_TT L) := by
  have h1 := hv_ex_copy (a := 1) (b := 9) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc L)).st rfl
  simp only [hv_st1, hv_st9, hv_u9, List.append_nil] at h1
  rcases L with _ | ⟨kr, rows⟩
  · refine ⟨_, (h1.seq_norm (ExecLe.pop_nil (by simp [enc]) (ExecLe.skip _))).cast rfl ?_, rfl⟩
    simp [UFVS.ufp_B, enc]
  · obtain ⟨s, hb, hs⟩ := tvp_ex_body kr rows hsep
    set rest := rows.flatMap (· ++ [sep])
    have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
    obtain ⟨b, B, hbB⟩ : ∃ b B, enc (kr :: rows) = b :: B := by
      rw [hencL, List.flatMap_append, List.flatMap_cons]
      cases kr with
      | nil => exact ⟨_, _, rfl⟩
      | cons x kr => cases x <;> exact ⟨_, _, rfl⟩
    have h2 := hv_ex_drain 9 {hv_s0 [] (enc (kr :: rows)) with S := B}.st
    rw [hv_u9] at h2
    have e : ({{hv_s0 [] (enc (kr :: rows)) with S := B} with S := []} : hv_HS) =
        hv_s0 [] (enc (kr :: rows)) := rfl
    rw [e] at h2
    have hp : ExecLe (.pop 9 .skip (.seq (drain 9) tvp_body) (.seq (drain 9) tvp_body))
        {hv_s0 [] (enc (kr :: rows)) with S := enc (kr :: rows)}.st (.norm s.st) _ :=
      ExecLe.pop_same (b := b) (s := B) (by simp [hbB]) (by rw [hv_u9]; exact h2.seq_norm hb)
    refine ⟨s, (h1.seq_norm hp).cast rfl ?_, hs⟩
    have hsl := sum_length_le rows
    have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
      rw [hencL, length_flatMap_ic]; simp; omega
    have hrl : rest.length = (rows.map List.length).sum + rows.length := by
      simp only [rest]; omega
    have hB : B.length + 1 = (enc (kr :: rows)).length := by rw [hbB]; rfl
    simp only [hv_st9]
    have hbd := tvp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (UFVS.ufp_Pr (kr :: rows) rows.length (rows.length + 1)) hE (by omega)
      (UFVS.ufp_Pr_bd (kr :: rows) rows.length rfl (by omega))
    omega

/-! ## The program -/

/-- The reduction program. -/
def tvp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) tvp_main))

theorem tvp_exec_redCmd (x : Str) : ∃ σ', ExecLe tvp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((tvp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := tvp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs, tvp_TT_eq]; rfl

/-! ## The reduction -/

/-- **triangle-free INDEPENDENT SET ≤ₚ triangle-free VERTEX COVER** (official polynomial-time
many-one reducibility), given the correctness of the reduction instance `TFVI`. -/
theorem tfis_le_tfvc_of (h : ∀ x, TFISLang x ↔ TFVCLang (TFVI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) TFISLang TFVCLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    tvp_redCmd 0 17 (fun x => tvp_T (FunBridge.dec2 x))
    (fun x => tvp_exec_redCmd x)
    tvp_T (fun t => (congrArg tvp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨tvp_T, hc, fun x => (h x).trans (tvp_lang x).symm⟩

end Pnp.Karp.TFVC
