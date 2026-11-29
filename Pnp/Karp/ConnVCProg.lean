import Pnp.Karp.ConnVCProgA

/-!
# The CONNECTED VERTEX COVER reduction program: VERTEX COVER ≤ₚ CONNECTED VERTEX COVER

`cvp_redCmd`, on the bit string `x` on stack `0`, prints `cvp_T (clauses (dec2 x))`
(`Pnp/Karp/ConnVCProgA.lean`) on stack `0`, in the layout `hv_HS` (as the bipartite DOMINATING
SET program `Pnp/Karp/BipDSProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`;
2. if it is empty, nothing is printed; otherwise `clauses w = kr :: rows`:
3. `zero`, then `UFVS.ufp_hdL` prints `zero ^ |kr| sep`; `hv_cntL` counts the rows (`N`);
4. `UFVS.ufp_outL` prints the rows `u < n` truncated to `[0, n)`;
5. `cvp_tl` prints the row `pos ^ n zero pos` and the empty row.

`cvp_lang`: the printed word is equivalent to `CVI x`, so `vc_le_cvc_of` follows from
`FunBridge.computable_of_cmd_code` (time bound `tb 17`).
-/

namespace Pnp.Karp.ConnVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.VertexCover

/-! ## The tail rows -/

def cvp_tl : Cmd :=
  .seq (copyVia 4 8 10) (.seq (BipDS.bdp_rep [pos]) (dp_em [zero, pos, sep, sep]))

theorem cvp_ex_tl (n : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe cvp_tl s.st (.norm {s with R := rv (E ++ cvp_tailw n)}.st) (30 * n + 30) := by
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := BipDS.bdp_ex_rep [pos] n {s with Z := s.N} E hN hR
  set E1 := E ++ (List.replicate n [pos]).flatten
  have h3 := dp_ex_em [zero, pos, sep, sep] E1 ({s with Z := [], R := rv E1} : hv_HS) rfl
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 1; cases s; simp_all [E1, cvp_tailw, List.append_assoc]
  · simp only [hN, List.length_replicate, List.length_singleton, List.length_cons,
      List.length_nil]; omega

/-! ## The main phase -/

def cvp_body : Cmd :=
  .seq (copyVia 1 3 10) (.seq (dp_em [zero]) (.seq UFVS.ufp_hdL (.seq hv_cntL
    (.seq (copyVia 4 5 10) (.seq (.push 6 true) (.seq (.push 6 false)
      (.seq UFVS.ufp_outL cvp_tl)))))))

def cvp_main : Cmd :=
  .seq (copyVia 1 9 10) (.pop 9 .skip (.seq (drain 9) cvp_body) (.seq (drain 9) cvp_body))

theorem cvp_ex_body (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe cvp_body (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (5 * (enc (kr :: rows)).length + 4 + (3 + (5 * kr.length + 6 +
        (3 * (rows.flatMap (· ++ [sep])).length + 2 + (5 * rows.length + 4 + (1 + (1 +
        (rows.length * (UFVS.ufp_Pr (kr :: rows) rows.length (rows.length + 1) + 1) + 2 +
        (30 * rows.length + 30))))))))) ∧
      s.R = rv (cvp_out kr rows) := by
  set rest := rows.flatMap (· ++ [sep])
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc (kr :: rows))).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h1b := dp_ex_em [zero] [] {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} rfl
  have h2 := UFVS.ufp_ex_hdL kr rest
    {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows), R := rv ([] ++ [zero])}
    ([] ++ [zero]) hkr hencL rfl
  set H := List.replicate kr.length zero ++ [sep]
  have h3 := hv_ex_cntL rest
    {hv_s0 [] (enc (kr :: rows)) with Q := rest.flatMap ic, R := rv ([] ++ [zero] ++ H)} rfl
  rw [hv_count_sep rows hrs] at h3
  simp only [List.append_nil] at h3
  set s3 : hv_HS :=
    {hv_s0 [] (enc (kr :: rows)) with Q := [], R := rv ([] ++ [zero] ++ H), N := List.replicate rows.length true}
  have h4 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s3.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h4
  have h5 := ExecLe.push 6 true {s3 with I := s3.N ++ s3.I}.st
  rw [hv_u6] at h5
  have h6 := ExecLe.push 6 false {s3 with I := s3.N ++ s3.I, X := true :: s3.X}.st
  rw [hv_u6] at h6
  set s6 : hv_HS := {s3 with I := s3.N ++ s3.I, X := false :: true :: s3.X}
  have h7 := UFVS.ufp_ex_outL kr rows hsep rows.length 0 s6 ([] ++ [zero] ++ H) (by omega)
    (by simp [s6, s3]) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  set s7 : hv_HS :=
    {s6 with R := rv ([] ++ [zero] ++ H ++ UFVS.ufp_oRows rows 0 rows.length), X := dp_oh (0 + rows.length + 1), I := []}
  have h8 := cvp_ex_tl rows.length s7 ([] ++ [zero] ++ H ++ UFVS.ufp_oRows rows 0 rows.length)
    rfl rfl rfl rfl
  have hall := h1.seq_norm (h1b.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm (h7.seq_norm h8)))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · simp [s3, s6]
  · simp [cvp_out, H, s7, List.append_assoc]

theorem cvp_ex_main (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe cvp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧
      s.R = rv (cvp_T L) := by
  have h1 := hv_ex_copy (a := 1) (b := 9) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc L)).st rfl
  simp only [hv_st1, hv_st9, hv_u9, List.append_nil] at h1
  rcases L with _ | ⟨kr, rows⟩
  · refine ⟨_, (h1.seq_norm (ExecLe.pop_nil (by simp [enc]) (ExecLe.skip _))).cast rfl ?_, rfl⟩
    simp [UFVS.ufp_B, enc]
  · obtain ⟨s, hb, hs⟩ := cvp_ex_body kr rows hsep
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
    have hp : ExecLe (.pop 9 .skip (.seq (drain 9) cvp_body) (.seq (drain 9) cvp_body))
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
    have hPr := UFVS.ufp_Pr_bd (kr :: rows) rows.length rfl (by omega)
    have hbd := BipDS.bdp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (UFVS.ufp_Pr (kr :: rows) rows.length (rows.length + 1)) hE (by omega) (by omega)
    omega

/-! ## The program -/

/-- The reduction program. -/
def cvp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) cvp_main))

theorem cvp_exec_redCmd (x : Str) : ∃ σ', ExecLe cvp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧
      σ' 0 = ((cvp_T (clauses (FunBridge.dec2 x))).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := cvp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs]; rfl

/-! ## The reduction -/

/-- **VERTEX COVER ≤ₚ CONNECTED VERTEX COVER** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `CVI`. -/
theorem vc_le_cvc_of (h : ∀ x, VCLang x ↔ CVCLang (CVI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang CVCLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    cvp_redCmd 0 17 (fun x => cvp_T (clauses (FunBridge.dec2 x)))
    (fun x => cvp_exec_redCmd x)
    (fun t => cvp_T (clauses t))
    (fun t => (congrArg (fun t => cvp_T (clauses t)) (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨fun t => cvp_T (clauses t), hc, fun x => (h x).trans (cvp_lang x).symm⟩

end Pnp.Karp.ConnVC
