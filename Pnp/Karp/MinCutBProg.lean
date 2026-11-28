import Pnp.Karp.MinCutBProgA

/-!
# The MINIMUM CUT INTO BOUNDED SETS transformer program and SAT ≤ₚ MINIMUM CUT INTO BOUNDED SETS

`mb_redCmd`, on the bit string `x` on stack `0` (`w = dec2 x`), prints `mbT w` on stack `1`
(layout `st2`, registers as in `Pnp/Karp/MinCutBProgA.lean`):

1. `parseLoop`, `trimC 4`, `move 4 2`, `copyVia 2 4 11`: stack `4` holds the code of `trunc w`;
   if it is empty (`clauses w = []`) nothing is printed; otherwise (`clauses w = kr :: rows`)
2. `mb_cntSep`: register `6` = `n + 1` (the separators of `trunc w`); `copyVia 2 4 11`,
   `sip_cnt`: register `5` = `K = |kr|`, stack `4` holds the code of the rows;
3. `mb_sqr`, `mb_sub`: register `7` = `(n + 1)² - K`; `mb_hdr` prints the four unary rows;
4. `mb_rows`: the complemented rows `hRow rows i`, `i < n`; `mb_pos`: the rows `pos^i`,
   `n ≤ i < 2n + 2`.

`mbT_computable` follows from `FunBridge.computable_of_cmd_code`; `sat_le_mb_of` composes it with
the MAX CUT program (`Pnp/Karp/MaxCutProg.lean`).
-/

namespace Pnp.Karp.MinCutB

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.MaxCut

def mb_sqr : Cmd := .seq (copyVia 6 8 11) (sip_rep 8 (copyVia 6 7 11))

def mb_sub : Cmd := sip_rep 5 (.pop 7 .skip .skip .skip)

def mb_hdr : Cmd :=
  .seq (mb_line 7 8 zero) (.seq (mb_line 6 8 zero) (.seq (copyVia 6 9 11)
    (.seq (.pop 9 .skip .skip .skip) (.seq (mb_line 9 8 zero) (mb_line 6 8 zero)))))

def mb_main : Cmd :=
  .seq mb_cntSep (.seq (copyVia 2 4 11) (.seq sip_cnt (.seq mb_sqr (.seq mb_sub
    (.seq mb_hdr (.seq mb_rows mb_pos))))))

def mb_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11)
    (.pop 4 .skip (.seq (.push 4 false) mb_main) (.seq (.push 4 true) mb_main)))))

/-- The output of `mbT` on `kr :: rows`. -/
def mbOutL (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (List.replicate ((rows.length + 1) ^ 2 - kr.length) zero ::
    List.replicate (rows.length + 1) zero :: List.replicate rows.length zero ::
    List.replicate (rows.length + 1) zero ::
    (List.range (2 * rows.length + 2)).map (hRow rows)).flatMap (· ++ [sep])

theorem mbT_eq (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses x = kr :: rows) : mbT x = mbOutL kr rows := by
  simp only [mbT, h, mbOutL]

theorem mb_out_eq (kr : List SatSym) (rows : List (List SatSym)) :
    [] ++ List.replicate ((rows.length + 1) * (rows.length + 1) - kr.length) zero ++ [sep] ++
      List.replicate (rows.length + 1) zero ++ [sep] ++ List.replicate rows.length zero ++
      [sep] ++ List.replicate (rows.length + 1) zero ++ [sep] ++ mbOut 0 rows ++
      mbPos rows.length (rows.length + 2) = mbOutL kr rows := by
  have e1 : (List.range rows.length).map (hRow rows) =
      (List.range rows.length).map fun k => mbRow (0 + k) (rows.getD k []) := by
    refine List.map_congr_left (fun k hk => ?_)
    rw [List.mem_range] at hk
    simp [hRow, mbRow, hk]
  have e2 : ((List.range (rows.length + 2)).map (rows.length + ·)).map (hRow rows) =
      (List.range (rows.length + 2)).map fun k => List.replicate (rows.length + k) pos := by
    rw [List.map_map]
    refine List.map_congr_left (fun k _ => ?_)
    simp [hRow]
  rw [mbOutL, show 2 * rows.length + 2 = rows.length + (rows.length + 2) by omega,
    List.range_add, List.map_append, e2, mbOut_eq, ← e1, pow_two]
  simp [mbPos, List.append_assoc]

theorem mb_len_rows : ∀ rows : List (List SatSym),
    rows.length ≤ (rows.flatMap (· ++ [sep])).length
  | [] => le_rfl
  | r :: rows => by
    have := mb_len_rows rows
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem mb_ex_main (kr : List SatSym) (rows : List (List SatSym)) (hk : sep ∉ kr)
    (hrows : ∀ r ∈ rows, sep ∉ r) :
    ∃ σ', ExecLe mb_main
      (st2 (((kr :: rows).flatMap (· ++ [sep])).flatMap ic) []
        (((kr :: rows).flatMap (· ++ [sep])).flatMap ic) (rv []) (mbpv 0 0 0 0 0 0 0 0))
      (.norm σ') (100 * (((kr :: rows).flatMap (· ++ [sep])).length + 2) ^ 2) ∧
      σ' 1 = rv (mbOutL kr rows) := by
  set L := (kr :: rows).flatMap (· ++ [sep]) with hL
  set W := L.flatMap ic with hW
  set R := rows.flatMap (· ++ [sep]) with hR
  set n := rows.length with hn
  set K := kr.length with hK
  have hWe : W = (kr ++ sep :: R).flatMap ic := by simp [W, L, R]
  have hLl : L.length = K + 1 + R.length := by simp [L, R, K]; omega
  have hWl : W.length = 2 * L.length := length_flatMap_ic L
  have hnR : n ≤ R.length := mb_len_rows rows
  have hsep : mb_nsep L = n + 1 := by
    rw [hL, mb_nsep_rows (kr :: rows) (fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hk
      · exact hrows c hc)]
    simp [n]
  -- separators
  have s1 := mb_ex_cntSep W [] (rv []) L (mbpv 0 0 0 0 0 0 0 0)
  simp only [mbpv_6, mbpv_u6, Nat.zero_add, hsep] at s1
  have s2 := ex_copyW (W := W) (O := []) (rv []) (mbpv 0 (n + 1) 0 0 0 0 0 0) rfl
  have s3 := sip_ex_cnt (W := W) (O := []) (rv []) R kr (mbpv 0 (n + 1) 0 0 0 0 0 0) hk
  rw [← hWe] at s3
  simp only [mbpv_5, mbpv_u5, Nat.zero_add] at s3
  -- the square
  have c1 := ex_copy_reg (W := W) (O := []) (Q := R.flatMap ic) (a := 6) (b := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv []) (mbpv K (n + 1) 0 0 0 0 0 0) rfl
  simp only [mbpv_u8, mbpv_8, mbpv_6, Nat.zero_add] at c1
  have c2 := mb_ex_repU (r := 8) (copyVia 6 7 11) (n + 1)
    (fun j => st2 W [] (R.flatMap ic) (rv []) (mbpv K (n + 1) (j * (n + 1)) (n + 1 - j) 0 0 0 0))
    (5 * (n + 1) + 4)
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), mbpv_u8]
      refine (ex_copy_reg (W := W) (O := []) (Q := R.flatMap ic) (a := 6) (b := 7) (by norm_num)
        (by norm_num) (by decide) (by decide) (by decide) (rv [])
        (mbpv K (n + 1) (j * (n + 1)) (n + 1 - j - 1) 0 0 0 0) rfl).cast ?_ (by simp)
      simp only [mbpv_u7, mbpv_7, mbpv_6]
      rw [Nat.succ_mul, show n + 1 - j - 1 = n + 1 - (j + 1) by omega])
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.sub_self] at c2
  -- the subtraction
  have c3 := mb_ex_repU (r := 5) (.pop 7 .skip .skip .skip) K
    (fun j => st2 W [] (R.flatMap ic) (rv [])
      (mbpv (K - j) (n + 1) ((n + 1) * (n + 1) - j) 0 0 0 0 0)) 2
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), mbpv_u5]
      rcases h : (n + 1) * (n + 1) - j with _ | d
      · refine (ExecLe.pop_nil (by rw [st2_reg (by norm_num), mbpv_7]; rfl)
          (ExecLe.skip _)).cast ?_ le_rfl
        rw [show K - j - 1 = K - (j + 1) by omega, show (n + 1) * (n + 1) - (j + 1) = 0 by omega]
      · refine ExecLe.pop_same (s := List.replicate d true)
          (by rw [st2_reg (by norm_num), mbpv_7]; rfl) ((ExecLe.skip _).cast ?_ le_rfl)
        rw [upd2_reg (by norm_num), mbpv_u7, show K - j - 1 = K - (j + 1) by omega,
          show (n + 1) * (n + 1) - (j + 1) = d by omega])
  simp only [Nat.sub_zero, Nat.sub_self] at c3
  -- the header rows
  set A := (n + 1) * (n + 1) - K with hA
  have h1 := mb_ex_line (W := W) (O := []) (Q := R.flatMap ic) (a := 7) (t := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) zero (mbpv 0 (n + 1) A 0 0 0 0 0) rfl rfl []
  simp only [mbpv_7] at h1
  have h2 := mb_ex_line (W := W) (O := []) (Q := R.flatMap ic) (a := 6) (t := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) zero (mbpv 0 (n + 1) A 0 0 0 0 0) rfl rfl
    ([] ++ List.replicate A zero ++ [sep])
  simp only [mbpv_6] at h2
  set E2 := [] ++ List.replicate A zero ++ [sep] ++ List.replicate (n + 1) zero ++ [sep]
  have h3 := ex_copy_reg (W := W) (O := []) (Q := R.flatMap ic) (a := 6) (b := 9) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E2) (mbpv 0 (n + 1) A 0 0 0 0 0) rfl
  simp only [mbpv_u9, mbpv_9, mbpv_6, Nat.zero_add] at h3
  have h4 : ExecLe (.pop 9 .skip .skip .skip)
      (st2 W [] (R.flatMap ic) (rv E2) (mbpv 0 (n + 1) A 0 (n + 1) 0 0 0))
      (.norm (st2 W [] (R.flatMap ic) (rv E2) (mbpv 0 (n + 1) A 0 n 0 0 0))) 2 :=
    ExecLe.pop_same (s := List.replicate n true) (by rw [st2_reg (by norm_num), mbpv_9]; rfl)
      ((ExecLe.skip _).cast (by rw [upd2_reg (by norm_num), mbpv_u9]) le_rfl)
  have h5 := mb_ex_line (W := W) (O := []) (Q := R.flatMap ic) (a := 9) (t := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) zero (mbpv 0 (n + 1) A 0 n 0 0 0) rfl rfl E2
  simp only [mbpv_9] at h5
  have h6 := mb_ex_line (W := W) (O := []) (Q := R.flatMap ic) (a := 6) (t := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) zero (mbpv 0 (n + 1) A 0 n 0 0 0) rfl rfl
    (E2 ++ List.replicate n zero ++ [sep])
  simp only [mbpv_6] at h6
  set E3 := E2 ++ List.replicate n zero ++ [sep] ++ List.replicate (n + 1) zero ++ [sep]
  -- the rows
  have s7 := mb_ex_rows (W := W) (O := []) n rows E3 (mbpv 0 (n + 1) A 0 n 0 0 0) hrows rfl rfl
    (by simp [n])
  simp only [mbpv_10, mbpv_u10, Nat.zero_add] at s7
  have s8 := mb_ex_pos (W := W) (O := []) (Q := []) (E3 ++ mbOut 0 rows) 0 A n n
  refine ⟨_, (s1.seq_norm (s2.seq_norm (s3.seq_norm ((c1.seq_norm c2).seq_norm (c3.seq_norm
    ((h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).seq_norm
    (s7.seq_norm s8))))))).cast rfl ?_, ?_⟩
  · have hA' : A ≤ (n + 1) * (n + 1) := Nat.sub_le _ _
    have hn1 : n + 1 ≤ L.length := by omega
    have hKL : K ≤ L.length := by omega
    have hRL : R.length ≤ L.length := by omega
    have q1 : (n + 1) * (n + 1) ≤ L.length * L.length := Nat.mul_le_mul hn1 hn1
    rw [hWl]
    nlinarith
  · simp only [st2_1]
    rw [← mb_out_eq kr rows]

theorem mb_exec_redCmd (x : Str) : ∃ σ', ExecLe mb_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((mbT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) =
      st2 W [] [] (rv []) fun _ => 0 := by
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, W, L]
    split_ifs <;> simp_all
  rw [e3] at p3
  have p4 := ex_copyW (W := W) (O := []) (rv []) (fun _ => 0) rfl
  have hT0 : 2 * x.length + 3 + (4 * w.length + 6 + (2 * (σ2 4).length + 2 +
      (5 * W.length + 4))) ≤ 30 * x.length + 15 := by
    simp only [σ2, update_self, List.length_reverse]
    rw [← show W = L.flatMap ic from rfl, hW]; omega
  set S := st2 W [] W (rv []) fun _ => 0
  have key : ∀ σ' T, ExecLe (.pop 4 .skip (.seq (.push 4 false) mb_main)
      (.seq (.push 4 true) mb_main)) S (.norm σ') T →
      ExecLe mb_redCmd (init [x]).stk (.norm σ') (30 * x.length + 15 + T) := fun σ' T q =>
    (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm q)))).mono (by omega)
  rcases hcl : clauses w with _ | ⟨kr, rows⟩
  · have hL : W = [] := by simp [W, L, trunc, hcl]
    refine ⟨S, (key S 2 (ExecLe.pop_nil (by simp [S, hL]) (ExecLe.skip _))).mono ?_, ?_⟩
    · nlinarith
    · simp [S, mbT, hcl]
  · have hLe : L = (kr :: rows).flatMap (· ++ [sep]) := by simp [L, trunc, hcl]
    have hsk : sep ∉ kr := sep_not_mem_clauses w kr (by simp [hcl])
    have hsr : ∀ r ∈ rows, sep ∉ r := fun r hr => sep_not_mem_clauses w r (by simp [hcl, hr])
    obtain ⟨σ', mm, hσ⟩ := mb_ex_main kr rows hsk hsr
    rw [← hLe, ← mbpv_zero] at mm
    obtain ⟨b, W', hb⟩ : ∃ b W', W = b :: W' := by
      rcases hW' : W with _ | ⟨b, W'⟩
      · have h2 := hW; rw [hW'] at h2; simp only [List.length_nil] at h2
        have : 0 < L.length := by rw [hLe]; simp
        omega
      · exact ⟨b, W', rfl⟩
    have q0 : ExecLe (.push 4 b) (update S 4 W') (.norm S) 1 :=
      (ExecLe.push 4 b _).cast (by rw [update_self, update_idem, ← hb]; simp [S, upd2_4]) le_rfl
    have h := q0.seq_norm (d := mb_main) mm
    have q := ExecLe.pop_cons (cn := .skip) (cf := .seq (.push 4 false) mb_main)
      (ct := .seq (.push 4 true) mb_main) (b := b) (s := W') (show S 4 = b :: W' by simp [S, hb])
      (by cases b <;> exact h)
    refine ⟨_, (key _ _ q).mono ?_, ?_⟩
    · have hLx : L.length ≤ x.length := by omega
      have : (L.length + 2) ^ 2 ≤ (x.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · rw [hσ, mbT_eq w kr rows hcl]; rfl

theorem mb_T_le (n : ℕ) : 200 * (n + 2) ^ 2 ≤ tb 12 n := by
  unfold tb
  have hm : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 12 = (n + 2) ^ 10 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 200 ≤ (n + 2) ^ 10 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`mbT` is polynomial-time computable.** -/
theorem mbT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    mbT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mb_redCmd 1 12 (fun x => mbT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := mb_exec_redCmd x
      exact ⟨σ', h1.mono (mb_T_le _), h2⟩)
    mbT (fun t => (congrArg mbT (FunBridge.dec2_flatMap_ic t)).symm)

/-- The MAX CUT instance `MCI` is polynomial-time computable. -/
theorem mb_MCI_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    MCI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    mcp_redCmd 1 11 (fun x => MCI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := mcp_exec_redCmd x
      exact ⟨σ', h1.mono (mcp_Tred_le _), h2⟩)
    MCI (fun t => (congrArg MCI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ MINIMUM CUT INTO BOUNDED SETS** (official polynomial-time many-one reducibility),
given the correctness of the reduction instance `MBI`. -/
theorem sat_le_mb_of (h : ∀ w, SATLang w ↔ MBLang (MBI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang MBLang := by
  obtain ⟨hM⟩ := mb_MCI_computable
  obtain ⟨hT⟩ := mbT_computable
  exact ⟨mbT ∘ MCI, Pnp.TM2Comp.comp hM hT, h⟩

end Pnp.Karp.MinCutB
