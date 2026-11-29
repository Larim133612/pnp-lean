import Pnp.Karp.MinKeyProgC

/-!
# The MINIMUM CARDINALITY KEY reduction program: VERTEX COVER ≤ₚ MINIMUM CARDINALITY KEY

`mkp_redCmd`, on the bit string `x` on stack `0`, prints `mkp_T w` (`w = dec2 x`,
`Pnp/Karp/MinKeyProgC.lean`) on stack `0`, in the layout `hv_HS` of the HAMILTONIAN CYCLE
verifier:

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`; if it is empty
   (`clauses w = []`) nothing is printed (`mkp_gd`);
2. `UFVS.ufp_hdL` prints `zero ^ |kr| sep`, `hv_cntL` counts the remaining rows (`N`);
3. `mkp_row` (`Pnp/Karp/MinKeyProgB.lean`) prints the row `zero ^ (n + n²)`, the vertex rows
   `vRow rows i` (`mkp_vtxL`), `nRow rows` and `lRow rows`.

`mkp_lang`: `MKLang (mkp_T x) ↔ MKLang (MKI x)`, so `vc_le_mk_of` follows from
`FunBridge.computable_of_cmd_code` (time bound `tb 23`).
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.VertexCover

/-- Everything after parsing (for a nonempty input). -/
def mkp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq UFVS.ufp_hdL (.seq hv_cntL (.seq (.push 2 true)
    (.seq (mkp_row mkp_gz mkp_fz) (.seq (copyVia 4 5 10) (.seq mkp_vtxL
    (.seq (mkp_row mkp_gz mkp_fn) (mkp_row mkp_gl mkp_fl))))))))

/-- Print nothing for the empty input. -/
def mkp_gd : Cmd := .pop 1 .skip (.seq (.push 1 false) mkp_main) (.seq (.push 1 true) mkp_main)

/-- The bound of the main phase. -/
def mkp_B (A : ℕ) : ℕ := 2000 * A ^ 5

theorem mkp_Pr_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    mkp_Pr L n ≤ 300 * ((enc L).length + 2) ^ 4 := by
  have hP := UFVS.ufp_Pt_bd L n hl hn
  have hP0 : mkp_Pp L (n + 1) ≤ UFVS.ufp_Pt L (n + 1) := by
    simp only [mkp_Pp, UFVS.ufp_Pt, UFVS.ufp_P]; omega
  have hPp : mkp_Pp L (n + 1) ≤ 100 * (((enc L).length + 2) * ((enc L).length + 2)) :=
    le_trans hP0 hP
  have hA : 2 ≤ (enc L).length + 2 := by omega
  generalize (enc L).length + 2 = A at hPp hn hA ⊢
  have hnA : n ≤ A := by omega
  have h1 : n * (mkp_Pp L (n + 1) + 1) ≤ A * (100 * (A * A) + 1) :=
    Nat.mul_le_mul hnA (by omega)
  have h4 : 4 * A ≤ A * (A * A) := by nlinarith [Nat.mul_le_mul hA hA]
  have hPu : mkp_Pu L n ≤ 200 * (A * (A * A)) := by
    unfold mkp_Pu; nlinarith
  have h2 : n * (mkp_Pu L n + 1) ≤ A * (200 * (A * (A * A)) + 1) :=
    Nat.mul_le_mul hnA (by omega)
  have h8 : 8 * A ≤ A * (A * (A * A)) := by nlinarith [Nat.mul_le_mul hA hA]
  have e : A ^ 4 = A * (A * (A * A)) := by ring
  unfold mkp_Pr; rw [e]; nlinarith

theorem mkp_bd (E k r n Pr A : ℕ) (hA : A = E + 2) (hE : E = 2 * (k + 1 + r)) (hn : n ≤ r)
    (hPr : Pr ≤ 300 * A ^ 4) :
    5 * E + 4 + (5 * k + 6 + (3 * r + 2 + (1 + (Pr + (5 * n + 4 + (n * (Pr + 2) + 2 +
      (Pr + Pr))))))) + 2 ≤ mkp_B A := by
  unfold mkp_B
  have hA2 : 2 ≤ A := by omega
  have hnA : n ≤ A := by omega
  have m1 : n * (Pr + 2) ≤ A * (300 * A ^ 4 + 2) := Nat.mul_le_mul hnA (by omega)
  have e5 : A ^ 5 = A * A ^ 4 := by ring
  have h4 : 16 ≤ A ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ A ^ 4 := Nat.pow_le_pow_left hA2 4
  have h5 : 2 * A ^ 4 ≤ A ^ 5 := by rw [e5]; exact Nat.mul_le_mul_right _ hA2
  have hA4 : A ≤ A ^ 4 := by
    calc A = A ^ 1 := (pow_one _).symm
      _ ≤ A ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e5] at h5 ⊢
  nlinarith

theorem mkp_ex_main (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe mkp_main (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (mkp_B ((enc (kr :: rows)).length + 2) - 2) ∧ s.R = rv (mkp_out kr rows) := by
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
  have h4 := ExecLe.push 2 true s3.st
  rw [hv_u2, hv_st2] at h4
  have h5 := mkp_ex_row mkp_gz mkp_fz kr rows hsep 0 (by omega) {s3 with P := [true]} ([] ++ H)
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  set W1 := [] ++ H ++ mkp_rowL mkp_gz mkp_fz rows rows.length 0 ++ [sep]
  have h6 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s3 with P := [true], R := rv W1}.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h6
  rw [show s3.N ++ ({s3 with P := [true], R := rv W1} : hv_HS).I =
    List.replicate rows.length true by simp [s3]] at h6
  have h7 := mkp_ex_vtxL kr rows hsep rows.length 0
    {s3 with P := [true], R := rv W1, I := List.replicate rows.length true} W1 (by omega) rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  simp only [Nat.zero_add] at h7
  set W2 := W1 ++ mkp_vrows rows 0 rows.length
  have h8 := mkp_ex_row mkp_gz mkp_fn kr rows hsep rows.length le_rfl
    {s3 with P := dp_oh rows.length, R := rv W2, I := []} W2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  set W3 := W2 ++ mkp_rowL mkp_gz mkp_fn rows rows.length rows.length ++ [sep]
  have h9 := mkp_ex_row mkp_gl mkp_fl kr rows hsep rows.length le_rfl
    {s3 with P := dp_oh rows.length, R := rv W3, I := []} W3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm h9)))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · have hsl := sum_length_le rows
    have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
      rw [hencL, length_flatMap_ic]; simp; omega
    have hrl : rest.length = (rows.map List.length).sum + rows.length := by
      simp only [rest]; omega
    have hb := mkp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (mkp_Pr (kr :: rows) rows.length) _ rfl hE (by omega)
      (mkp_Pr_bd (kr :: rows) rows.length rfl (by omega))
    simp only [s3, List.length_replicate]
    omega
  · simp [mkp_out, W3, W2, W1, H, List.append_assoc]

/-- The printed word of the rows. -/
def mkp_outL : List (List SatSym) → List SatSym
  | [] => []
  | kr :: rows => mkp_out kr rows

theorem mkp_outL_eq (w : List SatSym) : mkp_outL (clauses w) = mkp_T w := by
  rcases h : clauses w with _ | ⟨kr, rows⟩
  · simp [mkp_outL, mkp_T, h]
  · exact mkp_out_eq w kr rows h

theorem mkp_ex_gd (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe mkp_gd (hv_s0 [] (enc L)).st (.norm s.st)
      (mkp_B ((enc L).length + 2)) ∧ s.R = rv (mkp_outL L) := by
  rcases L with _ | ⟨kr, rows⟩
  · refine ⟨hv_s0 [] (enc []), (ExecLe.pop_nil (by simp [enc]) (ExecLe.skip _)).cast rfl ?_, rfl⟩
    simp [mkp_B, enc]
  · obtain ⟨s, hs, hR⟩ := mkp_ex_main kr rows hsep
    have hne : enc (kr :: rows) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [enc, length_flatMap_ic] at this
      simp at this
    obtain ⟨b, t, he⟩ := List.exists_cons_of_ne_nil hne
    have h1 : (hv_s0 [] (enc (kr :: rows))).st 1 = b :: t := he
    refine ⟨s, (ExecLe.pop_cons (b := b) (s := t)
      (T := 1 + (mkp_B ((enc (kr :: rows)).length + 2) - 2)) h1 ?_).cast rfl ?_, hR⟩
    · have ec : (if b then Cmd.seq (.push 1 true) mkp_main else .seq (.push 1 false) mkp_main) =
          .seq (.push 1 b) mkp_main := by cases b <;> rfl
      rw [ec]
      have hp := ExecLe.push 1 b (update (hv_s0 [] (enc (kr :: rows))).st 1 t)
      rw [update_self, update_idem, ← h1, update_eq_self] at hp
      exact hp.seq_norm hs
    · have : 2 ≤ mkp_B ((enc (kr :: rows)).length + 2) := by
        unfold mkp_B
        have : 1 ≤ ((enc (kr :: rows)).length + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
        omega
      omega

/-- The reduction program. -/
def mkp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) mkp_gd))

theorem mkp_tb (X t : ℕ) (ht : t ≤ X) :
    2 * X + 3 + (4 * X + 6) + (2 * (2 * t) + 2) + mkp_B (2 * t + 2) ≤ tb 23 X := by
  unfold mkp_B tb
  have h1 : (2 * t + 2) ^ 5 ≤ (2 * (X + 2)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e1 : (2 * (X + 2)) ^ 5 = 32 * (X + 2) ^ 5 := by ring
  have e2 : (X + 2) ^ 23 = (X + 2) ^ 18 * (X + 2) ^ 5 := by ring
  have h18 : 2 ^ 18 ≤ (X + 2) ^ 18 := Nat.pow_le_pow_left (by omega) 18
  have h5 : X + 2 ≤ (X + 2) ^ 5 := by
    calc X + 2 = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : 262144 * (X + 2) ^ 5 ≤ (X + 2) ^ 18 * (X + 2) ^ 5 :=
    Nat.mul_le_mul_right _ (le_trans (by norm_num) h18)
  rw [e2]
  omega

theorem mkp_exec_redCmd (x : Str) : ∃ σ', ExecLe mkp_redCmd (init [x]).stk (.norm σ')
    (tb 23 x.length) ∧ σ' 0 = ((mkp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := mkp_ex_gd (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := mkp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs, mkp_outL_eq]; rfl

/-- **VERTEX COVER ≤ₚ MINIMUM CARDINALITY KEY** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `MKI`. -/
theorem vc_le_mk_of (h : ∀ x, VCLang x ↔ MKLang (MKI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang MKLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mkp_redCmd 0 23 (fun x => mkp_T (FunBridge.dec2 x))
    (fun x => mkp_exec_redCmd x)
    mkp_T (fun t => (congrArg mkp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨mkp_T, hc, fun x => (h x).trans (mkp_lang x).symm⟩

end Pnp.Karp.MinKey
