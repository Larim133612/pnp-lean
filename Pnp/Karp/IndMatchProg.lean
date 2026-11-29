import Pnp.Karp.IndMatchProgB

/-!
# The INDUCED MATCHING reduction program: INDEPENDENT SET ≤ₚ INDUCED MATCHING

`imp_redCmd`, on the bit string `x` on stack `0`, prints `imp_IMI2 (dec2 x)`
(`Pnp/Karp/IndMatchProgB.lean`, an instance equivalent to `IMI (dec2 x)`) on stack `0`, in the
layout `hv_HS`, as the bipartite DOMINATING SET program (`Pnp/Karp/BipDSProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`;
2. if it is empty, nothing is printed; otherwise `clauses w = kr :: rows`:
3. `UFVS.ufp_hdL` prints `zero ^ |kr| sep`; `hv_cntL` counts the rows (`N`);
4. `imp_outL` prints the rows `u < n` (`Pnp/Karp/IndMatchProgA.lean`);
5. `imp_tl` prints the `n` empty rows.

`is_le_im_of` follows from `FunBridge.computable_of_cmd_code` (time bound `tb 17`).
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.BipDS Pnp.Karp.IndSet

/-! ## The tail and the bounds -/

def imp_tl : Cmd := .seq (copyVia 4 8 10) (bdp_rep [sep])

theorem imp_ex_tl (n : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe imp_tl s.st (.norm {s with R := rv (E ++ List.replicate n sep)}.st) (10 * n + 6) := by
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := bdp_ex_rep [sep] n {s with Z := s.N} E hN hR
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 1; cases s; simp_all [bdp_rep1]
  · simp only [hN, List.length_replicate, List.length_singleton]; omega

theorem imp_Pr_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    imp_Pr L n + 1 ≤ 250 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := bdp_P_bd L n hl hn
  generalize hA : (enc L).length + 2 = A at h1 hn
  have hA2 : 2 ≤ A := by omega
  have := Nat.mul_le_mul (show n ≤ A by omega) h1
  have h3 : 60 * A + 61 ≤ 100 * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2, Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  have e : A * (150 * (A * A)) = 150 * (A * (A * A)) := by ring
  simp only [imp_Pr]; omega

theorem imp_bd (E k r n Pr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPr : Pr + 1 ≤ 250 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (2 * E + 2) + 1 + (5 * E + 4 + (5 * k + 6 + (3 * r + 2 + (5 * n + 4 +
      (1 + (1 + (n * (Pr + 1) + 2 + (10 * n + 6)))))))) ≤ UFVS.ufp_B (E + 2) := by
  unfold UFVS.ufp_B
  generalize hA : E + 2 = A at hPr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPr
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (250 * (A * (A * A))) = 250 * (A * (A * (A * A))) := by ring
  have h4 : 80 * A ≤ 10 * (A * (A * (A * A))) := by
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  rw [e4]
  omega

/-! ## The main phase -/

def imp_body : Cmd :=
  .seq (copyVia 1 3 10) (.seq UFVS.ufp_hdL (.seq hv_cntL
    (.seq (copyVia 4 5 10) (.seq (.push 6 true) (.seq (.push 6 false) (.seq imp_outL imp_tl))))))

def imp_main : Cmd :=
  .seq (copyVia 1 9 10) (.pop 9 .skip (.seq (drain 9) imp_body) (.seq (drain 9) imp_body))

theorem imp_ex_body (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe imp_body (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (5 * (enc (kr :: rows)).length + 4 + (5 * kr.length + 6 +
        (3 * (rows.flatMap (· ++ [sep])).length + 2 + (5 * rows.length + 4 + (1 + (1 +
        (rows.length * (imp_Pr (kr :: rows) rows.length + 1) + 2 +
        (10 * rows.length + 6)))))))) ∧
      s.R = rv (imp_out kr rows) := by
  set rest := rows.flatMap (· ++ [sep])
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc (kr :: rows))).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := UFVS.ufp_ex_hdL kr rest
    {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} [] hkr hencL rfl
  set H := List.replicate kr.length zero ++ [sep]
  have h3 := hv_ex_cntL rest
    {hv_s0 [] (enc (kr :: rows)) with Q := rest.flatMap ic, R := rv ([] ++ H)} rfl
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
  have h7 := imp_ex_outL kr rows hsep rows.length 0 s6 ([] ++ H) (by omega)
    (by simp [s6, s3]) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  set s7 : hv_HS := {s6 with R := rv ([] ++ H ++ imp_oRows rows 0 rows.length),
                             X := dp_oh (0 + rows.length + 1), I := []}
  have h8 := imp_ex_tl rows.length s7 ([] ++ H ++ imp_oRows rows 0 rows.length)
    rfl rfl rfl rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm (h7.seq_norm h8))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · simp [s3, s6]
  · simp [imp_out, H, s7, List.append_assoc]

/-- The printed word of the rows. -/
def imp_T : List (List SatSym) → List SatSym
  | [] => []
  | kr :: rows => imp_out kr rows

theorem imp_ex_main (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe imp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧
      s.R = rv (imp_T L) := by
  have h1 := hv_ex_copy (a := 1) (b := 9) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc L)).st rfl
  simp only [hv_st1, hv_st9, hv_u9, List.append_nil] at h1
  rcases L with _ | ⟨kr, rows⟩
  · refine ⟨_, (h1.seq_norm (ExecLe.pop_nil (by simp [enc]) (ExecLe.skip _))).cast rfl ?_, rfl⟩
    simp [UFVS.ufp_B, enc]
  · obtain ⟨s, hb, hs⟩ := imp_ex_body kr rows hsep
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
    have hp : ExecLe (.pop 9 .skip (.seq (drain 9) imp_body) (.seq (drain 9) imp_body))
        {hv_s0 [] (enc (kr :: rows)) with S := enc (kr :: rows)}.st (.norm s.st) _ :=
      ExecLe.pop_same (b := b) (s := B) (by simp [hbB]) (by rw [hv_u9]; exact h2.seq_norm hb)
    refine ⟨s, (h1.seq_norm hp).cast rfl ?_, hs⟩
    have hsl := sum_length_le rows
    have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
      rw [hencL, length_flatMap_ic]; simp; omega
    have hrl : rest.length = (rows.map List.length).sum + rows.length := by simp only [rest]; omega
    have hB : B.length + 1 = (enc (kr :: rows)).length := by rw [hbB]; rfl
    simp only [hv_st9]
    have hbd := imp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (imp_Pr (kr :: rows) rows.length) hE (by omega)
      (imp_Pr_bd (kr :: rows) rows.length rfl (by omega))
    omega

/-! ## The program -/

/-- The reduction program. -/
def imp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) imp_main))

theorem imp_exec_redCmd (x : Str) : ∃ σ', ExecLe imp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((imp_IMI2 (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := imp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs]
    rcases hc : clauses w with _ | ⟨kr, rows⟩
    · simp [imp_IMI2, hc, imp_T]
    · simp only [imp_IMI2_eq w kr rows hc, imp_T]; rfl

/-! ## The reduction -/

/-- **INDEPENDENT SET ≤ₚ INDUCED MATCHING** (official polynomial-time many-one reducibility),
given the correctness of the reduction instance `IMI`. -/
theorem is_le_im_of (h : ∀ x, ISLang x ↔ IMLang (IMI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) ISLang IMLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    imp_redCmd 0 17 (fun x => imp_IMI2 (FunBridge.dec2 x))
    (fun x => imp_exec_redCmd x)
    imp_IMI2 (fun t => (congrArg imp_IMI2 (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨imp_IMI2, hc, fun x => (h x).trans (imp_iff2 x).symm⟩

end Pnp.Karp.IndMatch
