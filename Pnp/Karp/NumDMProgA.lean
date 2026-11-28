import Pnp.Karp.NumDM
import Pnp.Karp.ThreePartUProg

/-!
# Unary NUMERICAL 3DM reduction program, part A: specifications, transformer, row and gadget loops

Copy of M64's `ThreePartUProgB` (specifications/transformer), `C` (one row) and `D` (loops)
with the reordered blocks `triBlk3`, `gadBlk3`; all generic parts are reused by import.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.NumDM

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.BinPacking Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-- The twelve items of a triple row. -/
def ndp_rowSp : List (List (List ℕ)) := (triBlk3 0 (0, 0, 0)).map (tpup_sp tpup_ipR)

/-- The three items of a gadget element of coordinate `c`. -/
def ndp_gadSp (c : ℕ) : List (List (List ℕ)) := (gadBlk3 0 0 c 0).map (tpup_sp fun _ => (12, 13))

/-! ## The transformer -/

/-- The printed items of row `r` (tag `t`). -/
def ndp_rowO (q M : ℕ) (r : List SatSym) (t : ℕ) : List SatSym :=
  let RW := (r.map tpp_bb).reverse
  tpup_blkO (tpup_rc q M t ((RW.drop q).drop q).reverse ((RW.drop q).take q).reverse
    (RW.take q).reverse) (uR M) ndp_rowSp

def ndp_rowsO (q M : ℕ) : List (List SatSym) → ℕ → List SatSym
  | [], _ => []
  | r :: rs, t => ndp_rowO q M r t ++ ndp_rowsO q M rs (t + 1)

def ndp_gadO (q K M c : ℕ) : List SatSym :=
  (List.range q).flatMap fun e =>
    tpup_blkO (tpup_gc q M (K + c * q + e) e) (uR M) (ndp_gadSp c)


/-- The transformer on the rows `cl`. -/
def ndp_Fc (cl : List (List SatSym)) : List SatSym :=
  let q := (cl.headD []).length
  let rows := cl.tail
  let K := rows.length
  let M := K + 3 * q
  ndp_rowsO q M rows 0 ++ ndp_gadO q K M 0 ++ ndp_gadO q K M 1 ++ ndp_gadO q K M 2 ++
    tpup_bO q M

/-- **The transformer.** -/
def ndp_F (w : List SatSym) : List SatSym := ndp_Fc (clauses w)

/-! ## One triple row -/

def ndp_rowB : Cmd :=
  .seq (tpp_rdL 8 tpp_bb) (.seq (tpp_spC 11) (.seq (tpp_spC 10) (.seq (move 8 9)
    (.seq (tpup_psL 9 14) (.seq (tpup_psL 10 16) (.seq (tpup_psL 11 17)
    (.seq (tpup_blkC ndp_rowSp) (.seq (drain 9) (.seq (drain 10) (.seq (drain 11)
    (.seq (drain 14) (.seq (drain 16) (.seq (drain 17)
    (.seq (.push 5 false) (tpp_pop1 6)))))))))))))))

theorem ndp_rowSp_CH {σ K : ℕ → Str} {q M V t : ℕ} {A B C : List Bool} (hK : tpup_KH K q M)
    (hσ : ∀ j, 18 ≤ j → σ j = K j) (hV : uR M ≤ V)
    (h5 : (σ 5).length = t) (h6 : (σ 6).length = M - 1 - t) (htM : t < M)
    (h14 : σ 14 = List.replicate (tpup_pf A) false) (h9 : σ 9 = tpup_sf A)
    (h16 : σ 16 = List.replicate (tpup_pf B) false) (h10 : σ 10 = tpup_sf B)
    (h17 : σ 17 = List.replicate (tpup_pf C) false) (h11 : σ 11 = tpup_sf C)
    (hA : A.length ≤ V) (hB : B.length ≤ V) (hC : C.length ≤ V) :
    ∀ ds ∈ ndp_rowSp, ds.length ≤ 9 ∧ tpup_CH σ (tpup_rc q M t A B C) V ds := by
  intro ds hds
  simp only [ndp_rowSp, List.mem_map] at hds
  obtain ⟨x, -, rfl⟩ := hds
  have hM := tpup_M_le M
  have pA := tpup_pf_le A; have sA := tpup_sf_le A
  have pB := tpup_pf_le B; have sB := tpup_sf_le B
  have pC := tpup_pf_le C; have sC := tpup_sf_le C
  refine ⟨by rw [tpup_sp_len], tpup_CH_sp tpup_ipR x hK hσ ?_ hV ?_ ?_ ?_⟩
  · intro j h1 h2; unfold tpup_rc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp [tpup_rc, h5]; omega
  · simp [tpup_rc, h6]; omega
  · intro c' hc'
    interval_cases c' <;> simp [tpup_ipR, tpup_rc, tpup_ok, h14, h9, h16, h10, h17, h11] <;> omega

theorem ndp_ex_rowB (q M t Z : ℕ) (r : List SatSym) (rest : Str) (s : tpup_S) (E : List SatSym)
    (hs : sep ∉ r) (hM : s.Mn = (r ++ [sep]).flatMap ic ++ rest) (hT : s.T = []) (hX : s.X = [])
    (hQ : s.QQ = List.replicate q false) (hP : s.PRE = List.replicate t false)
    (hS : s.SUF = List.replicate (M - 1 - t) false) (hT1 : s.T1 = []) (hRW : s.RW = [])
    (hA : s.A = []) (hB : s.B = []) (hC : s.C = []) (hAP : s.AP = []) (hBP : s.BP = [])
    (hCP : s.CP = []) (hCN : s.CN = []) (hR : s.R = rv E) (hK : tpup_KH s.K q M)
    (hZ1 : r.length ≤ Z) (hqZ : q ≤ Z) (htM : t < M) :
    ExecLe ndp_rowB s.st (.norm {s with Mn := rest, PRE := List.replicate (t + 1) false, SUF := List.replicate (M - 1 - t - 1) false, R := rv (E ++ ndp_rowO q M r t)}.st)
      (tpup_rowT (tpup_V M Z)) := by
  obtain ⟨R0, Mn0, T0, X0, QQ0, PRE0, SUF0, T10, RW0', A0, B0, C0, GP0, GS0, AP0, CN0, BP0, CP0,
    K0⟩ := s
  simp only at hM hT hX hQ hP hS hT1 hRW hA hB hC hAP hBP hCP hCN hR hK
  subst hM hT hX hQ hP hS hT1 hRW hA hB hC hAP hBP hCP hCN hR
  set s : tpup_S := ⟨rv E, (r ++ [sep]).flatMap ic ++ rest, [], [], List.replicate q false,
    List.replicate t false, List.replicate (M - 1 - t) false, [], [], [], [], [], GP0, GS0, [], [],
    [], [], K0⟩ with hs0
  have hM : s.Mn = (r ++ [sep]).flatMap ic ++ rest := rfl
  have hRW : s.RW = [] := rfl
  have hT : s.T = [] := rfl
  have hX : s.X = [] := rfl
  have hT1 : s.T1 = [] := rfl
  have hCN : s.CN = [] := rfl
  have hQ : s.QQ = List.replicate q false := rfl
  have hC : s.C = [] := rfl
  have hB : s.B = [] := rfl
  have hA : s.A = [] := rfl
  have hAP : s.AP = [] := rfl
  have hBP : s.BP = [] := rfl
  have hCP : s.CP = [] := rfl
  have hP : s.PRE = List.replicate t false := rfl
  have hS : s.SUF = List.replicate (M - 1 - t) false := rfl
  have hR : s.R = rv E := rfl
  set RW0 := (r.map tpp_bb).reverse with hRW0
  have p1 := tpp_ex_rdL (k := 8) (by norm_num) tpp_bb r rest s.st hs hM
  simp only [tpup_u1, tpup_st8, hRW, List.append_nil, tpup_u8] at p1
  set s1 : tpup_S := {s with Mn := rest, RW := RW0}
  have p2 := tpp_ex_spC (k := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) q RW0
    s1.st (by simp [s1, hX]) (by simp [s1, hCN]) (by simp [s1, hQ]) (by simp [s1])
  simp only [tpup_u8, tpup_u11, tpup_st11, s1, hC, List.append_nil] at p2
  set s2 : tpup_S := {s with Mn := rest, RW := RW0.drop q, C := (RW0.take q).reverse}
  have p3 := tpp_ex_spC (k := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) q
    (RW0.drop q) s2.st (by simp [s2, hX]) (by simp [s2, hCN]) (by simp [s2, hQ]) (by simp [s2])
  simp only [tpup_u8, tpup_u10, tpup_st10, s2, hB, List.append_nil] at p3
  set s3 : tpup_S := {s with Mn := rest, RW := (RW0.drop q).drop q, C := (RW0.take q).reverse, B := ((RW0.drop q).take q).reverse}
  have p4 := exec_move (a := 8) (b := 9) (by norm_num) _ s3.st rfl
  simp only [tpup_u8, tpup_u9, tpup_st9, tpup_st8, s3, hA, List.append_nil] at p4
  set Aa := ((RW0.drop q).drop q).reverse
  set Bb := ((RW0.drop q).take q).reverse
  set Cc := (RW0.take q).reverse
  set s4 : tpup_S := {s with Mn := rest, RW := [], C := Cc, B := Bb, A := Aa}
  have p5 := tpup_ex_psL (k := 9) (p := 14) (by norm_num) Aa s4.st (by simp [s4])
  simp only [tpup_u9, tpup_u14, tpup_st14, s4, hAP, List.append_nil] at p5
  set s5 : tpup_S := {s with Mn := rest, RW := [], C := Cc, B := Bb, A := tpup_sf Aa, AP := List.replicate (tpup_pf Aa) false}
  have p6 := tpup_ex_psL (k := 10) (p := 16) (by norm_num) Bb s5.st (by simp [s5])
  simp only [tpup_u10, tpup_u16, tpup_st16, s5, hBP, List.append_nil] at p6
  set s6 : tpup_S := {s with Mn := rest, RW := [], C := Cc, B := tpup_sf Bb, A := tpup_sf Aa, AP := List.replicate (tpup_pf Aa) false, BP := List.replicate (tpup_pf Bb) false}
  have p7 := tpup_ex_psL (k := 11) (p := 17) (by norm_num) Cc s6.st (by simp [s6])
  simp only [tpup_u11, tpup_u17, tpup_st17, s6, hCP, List.append_nil] at p7
  set s7 : tpup_S := {s with Mn := rest, RW := [], C := tpup_sf Cc, B := tpup_sf Bb, A := tpup_sf Aa, AP := List.replicate (tpup_pf Aa) false, BP := List.replicate (tpup_pf Bb) false, CP := List.replicate (tpup_pf Cc) false}
  set V := tpup_V M Z
  have hRl : RW0.length = r.length := by simp [RW0]
  have hAl : Aa.length ≤ Z := by simp [Aa]; omega
  have hBl : Bb.length ≤ Z := by simp [Bb]; omega
  have hCl : Cc.length ≤ Z := by simp [Cc]; omega
  have hZV : Z ≤ V := by unfold V tpup_V; omega
  have hRV : uR M ≤ V := by have := tpup_R_le_W M; unfold V tpup_V; omega
  have p8 := tpup_ex_blkC (tpup_rc q M t Aa Bb Cc) (uR M) V ndp_rowSp s7.st E rfl rfl rfl
    (tpup_QH_of hK (fun j hj => tpup_st_big _ _ hj) (by unfold V tpup_V; omega))
    (ndp_rowSp_CH hK (fun j hj => tpup_st_big _ _ hj) hRV (by simp [s7, hP]) (by simp [s7, hS]) htM
      rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega))
  simp only [tpup_u0] at p8
  have eO : tpup_blkO (tpup_rc q M t Aa Bb Cc) (uR M) ndp_rowSp = ndp_rowO q M r t := rfl
  rw [eO] at p8
  set s8 : tpup_S := {s7 with R := rv (E ++ ndp_rowO q M r t)}
  have p9 := exec_drain 9 _ s8.st rfl
  have p10 := exec_drain 10 _ (update s8.st 9 []) rfl
  have p11 := exec_drain 11 _ (update (update s8.st 9 []) 10 []) rfl
  have p12 := exec_drain 14 _ (update (update (update s8.st 9 []) 10 []) 11 []) rfl
  have p13 := exec_drain 16 _ (update (update (update (update s8.st 9 []) 10 []) 11 []) 14 []) rfl
  have p14 := exec_drain 17 _ (update (update (update (update (update s8.st 9 []) 10 []) 11 [])
    14 []) 16 []) rfl
  simp only [tpup_u9, tpup_u10, tpup_u11, tpup_u14, tpup_u16, tpup_u17] at p9 p10 p11 p12 p13 p14
  set s9 : tpup_S := {s8 with A := [], B := [], C := [], AP := [], BP := [], CP := []}
  have p15 := ExecLe.push 5 false s9.st
  simp only [tpup_u5, tpup_st5] at p15
  have p16 := tpp_ex_pop1 6 (M - 1 - t) {s9 with PRE := false :: s9.PRE}.st (by simp [s9, s8, s7, hS])
  simp only [tpup_u6] at p16
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm ((ExecLe.of p4).seq_norm (p5.seq_norm
    (p6.seq_norm (p7.seq_norm (p8.seq_norm ((ExecLe.of p9).seq_norm ((ExecLe.of p10).seq_norm
    ((ExecLe.of p11).seq_norm ((ExecLe.of p12).seq_norm ((ExecLe.of p13).seq_norm
    ((ExecLe.of p14).seq_norm (p15.seq_norm p16))))))))))))))).cast ?_ ?_
  · congr 1
  · have h12 : ndp_rowSp.length = 12 := rfl
    simp only [h12, s9, s8, s7, s6, s5, s4, s3, s2, s1, tpup_st9, tpup_st10, tpup_st11,
      tpup_st14, tpup_st16, tpup_st17, List.length_replicate, List.length_drop, List.length_reverse]
    unfold tpup_rowT
    exact tpup_rowB_T (tpup_sf_le Aa) (tpup_sf_le Bb) (tpup_sf_le Cc) (tpup_pf_le Aa)
      (tpup_pf_le Bb) (tpup_pf_le Cc) hAl hBl hCl hZ1 hqZ (hRl ▸ hZ1) hZV

/-! ## The row loop -/

def ndp_rowL : Cmd := .loop (tpp_pk 1 ndp_rowB)

theorem ndp_ex_rowL (q M Z : ℕ) (hqZ : q ≤ Z) :
    ∀ (rows : List (List SatSym)) (t : ℕ) (s : tpup_S) (E : List SatSym),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) → t + rows.length ≤ M →
    s.Mn = (rows.flatMap (· ++ [sep])).flatMap ic → s.T = [] → s.X = [] →
    s.QQ = List.replicate q false → s.PRE = List.replicate t false →
    s.SUF = List.replicate (M - 1 - t) false → s.T1 = [] → s.RW = [] → s.A = [] →
    s.B = [] → s.C = [] → s.AP = [] → s.BP = [] → s.CP = [] → s.CN = [] → s.R = rv E →
    tpup_KH s.K q M →
    ExecLe ndp_rowL s.st (.norm {s with Mn := [], PRE := List.replicate (t + rows.length) false, SUF := List.replicate (M - 1 - (t + rows.length)) false, R := rv (E ++ ndp_rowsO q M rows t)}.st)
      (rows.length * (tpup_rowT (tpup_V M Z) + 2) + 2)
  | [], t, s, E, _, _, hM, _, _, _, hP, hS, _, _, _, _, _, _, _, _, _, hR, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hM]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [ndp_rowsO]) (by simp)
  | r :: rs, t, s, E, hr, ht, hM, hT, hX, hQ, hP, hS, hT1, hRW, hA, hB, hC, hAP, hBP, hCP, hCN,
      hR, hK => by
    have hM1 : s.Mn = (r ++ [sep]).flatMap ic ++ (rs.flatMap (· ++ [sep])).flatMap ic := by
      rw [hM]; simp
    have hne : s.Mn ≠ [] := by rw [hM1]; simp [ic]
    obtain ⟨b, M', hbm⟩ := List.exists_cons_of_ne_nil hne
    have hl : List.length (r :: rs) = rs.length + 1 := rfl
    have hrow := ndp_ex_rowB q M t Z r _ s E (hr r List.mem_cons_self).1 hM1 hT hX hQ hP
      hS hT1 hRW hA hB hC hAP hBP hCP hCN hR hK (hr r List.mem_cons_self).2 hqZ
      (by simp only [List.length_cons] at ht; omega)
    have hb := tpp_ex_pk (k := 1) s.st (by simpa using hbm) hrow
    have ih := ndp_ex_rowL q M Z hqZ rs (t + 1) {s with Mn := (rs.flatMap (· ++ [sep])).flatMap ic, PRE := List.replicate (t + 1) false, SUF := List.replicate (M - 1 - t - 1) false, R := rv (E ++ ndp_rowO q M r t)}
      (E ++ ndp_rowO q M r t)
      (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')) (by simp only [List.length_cons] at ht; omega)
      rfl hT hX hQ rfl
      (by show List.replicate (M - 1 - t - 1) false = _; congr 1) hT1 hRW hA hB hC hAP hBP hCP
      hCN rfl hK
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [hl]; ring_nf; omega)
    congr 1; cases s
    simp [ndp_rowsO, show t + 1 + rs.length = t + (rs.length + 1) by omega]

/-! ## The gadget loops -/

def ndp_gB (c : ℕ) : Cmd :=
  .seq (tpup_blkC (ndp_gadSp c)) (.seq (.push 12 false) (.seq (tpp_pop1 13)
    (.seq (.push 5 false) (tpp_pop1 6))))

theorem ndp_gadSp_CH {σ K : ℕ → Str} {q M V P e : ℕ} (c : ℕ) (hK : tpup_KH K q M)
    (hσ : ∀ j, 18 ≤ j → σ j = K j) (hV : uR M ≤ V)
    (h5 : σ 5 = List.replicate P false) (h6 : σ 6 = List.replicate (M - 1 - P) false)
    (h12 : σ 12 = List.replicate e false) (h13 : σ 13 = List.replicate (q - 1 - e) false)
    (hPM : P < M) (heq : e < q) (hqM : q ≤ M) :
    ∀ ds ∈ ndp_gadSp c, ds.length ≤ 9 ∧ tpup_CH σ (tpup_gc q M P e) V ds := by
  intro ds hds
  simp only [ndp_gadSp, List.mem_map] at hds
  obtain ⟨x, -, rfl⟩ := hds
  have hM := tpup_M_le M
  refine ⟨by rw [tpup_sp_len], tpup_CH_sp _ x hK hσ ?_ hV ?_ ?_ ?_⟩
  · intro j h1 h2; unfold tpup_gc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  · simp [tpup_gc, h5]; omega
  · simp [tpup_gc, h6]; omega
  · intro c' _
    simp [tpup_gc, tpup_ok, h12, h13]; omega

theorem ndp_ex_gB (c q M Z e P : ℕ) (s : tpup_S) (E : List SatSym) (hT : s.T = [])
    (hX : s.X = []) (hT1 : s.T1 = [])
    (hP : s.PRE = List.replicate P false) (hS : s.SUF = List.replicate (M - 1 - P) false)
    (hGP : s.GP = List.replicate e false) (hGS : s.GS = List.replicate (q - 1 - e) false)
    (hR : s.R = rv E) (hK : tpup_KH s.K q M)
    (heq : e < q) (hPM : P < M) (hqM : q ≤ M) :
    ExecLe (ndp_gB c) s.st (.norm {s with GP := List.replicate (e + 1) false, GS := List.replicate (q - 1 - (e + 1)) false, PRE := List.replicate (P + 1) false, SUF := List.replicate (M - 1 - (P + 1)) false, R := rv (E ++ tpup_blkO (tpup_gc q M P e) (uR M) (ndp_gadSp c))}.st)
      (tpup_rowT (tpup_V M Z)) := by
  set V := tpup_V M Z
  have hRV : uR M ≤ V := by have := tpup_R_le_W M; unfold V tpup_V; omega
  have p1 := tpup_ex_blkC (tpup_gc q M P e) (uR M) V (ndp_gadSp c) s.st E (by simp [hR])
    (by simp [hX]) (by simp [hT1])
    (tpup_QH_of hK (fun j hj => tpup_st_big _ _ hj) (by unfold V tpup_V; omega))
    (ndp_gadSp_CH c hK (fun j hj => tpup_st_big _ _ hj) hRV (by simp [hP]) (by simp [hS])
      (by simp [hGP]) (by simp [hGS]) hPM heq hqM)
  simp only [tpup_u0] at p1
  set s1 : tpup_S := {s with R := rv (E ++ tpup_blkO (tpup_gc q M P e) (uR M) (ndp_gadSp c))}
  have p2 := ExecLe.push 12 false s1.st
  simp only [tpup_u12, tpup_st12] at p2
  have p3 := tpp_ex_pop1 13 (q - 1 - e) {s1 with GP := false :: s1.GP}.st (by simp [s1, hGS])
  simp only [tpup_u13] at p3
  have p4 := ExecLe.push 5 false ({s1 with GP := false :: s1.GP, GS := List.replicate (q - 1 - e - 1) false} : tpup_S).st
  simp only [tpup_u5, tpup_st5] at p4
  have p5 := tpp_ex_pop1 6 (M - 1 - P) ({s1 with GP := false :: s1.GP, GS := List.replicate (q - 1 - e - 1) false, PRE := false :: s1.PRE} : tpup_S).st (by simp [s1, hS])
  simp only [tpup_u6] at p5
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5)))).cast ?_ ?_
  · congr 1
    obtain ⟨R0, Mn0, T0, X0, QQ0, PRE0, SUF0, T10, RW0, A0, B0, C0, GP0, GS0, AP0, CN0, BP0, CP0,
      K0⟩ := s
    simp only at hGP hP ⊢
    subst hGP hP
    simp [s1, List.replicate_succ, show q - 1 - e - 1 = q - 1 - (e + 1) by omega,
      show M - 1 - P - 1 = M - 1 - (P + 1) by omega]
  · have h3 : (ndp_gadSp c).length = 3 := by unfold ndp_gadSp gadBlk3; split_ifs <;> rfl
    rw [h3]; unfold tpup_rowT
    have hX2 : 1 ≤ (V + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    generalize (V + 1) ^ 2 = X at hX2 ⊢
    omega

def ndp_gL (c : ℕ) : Cmd := .loop (.pop 15 .brk (ndp_gB c) (ndp_gB c))

/-- The printed items of gadget element `e` (coordinate `c`, tag `P`). -/
def ndp_gEl (q M c P e : ℕ) : List SatSym := tpup_blkO (tpup_gc q M P e) (uR M) (ndp_gadSp c)

theorem ndp_ex_gL (c q M Z P0 : ℕ) (hqM : q ≤ M) : ∀ (n e : ℕ) (s : tpup_S)
    (E : List SatSym), s.CN = List.replicate n false → e + n ≤ q → P0 + e + n ≤ M →
    s.T = [] → s.X = [] → s.T1 = [] → s.PRE = List.replicate (P0 + e) false →
    s.SUF = List.replicate (M - 1 - (P0 + e)) false → s.GP = List.replicate e false →
    s.GS = List.replicate (q - 1 - e) false → s.R = rv E → tpup_KH s.K q M →
    ExecLe (ndp_gL c) s.st (.norm {s with CN := [], GP := List.replicate (e + n) false, GS := List.replicate (q - 1 - (e + n)) false, PRE := List.replicate (P0 + e + n) false, SUF := List.replicate (M - 1 - (P0 + e + n)) false, R := rv (E ++ (List.range n).flatMap fun i => ndp_gEl q M c (P0 + e + i) (e + i))}.st)
      (n * (tpup_rowT (tpup_V M Z) + 1) + 2)
  | 0, e, s, E, hCN, _, _, _, _, _, hP, hS, hGP, hGS, hR, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hCN]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by simp)
  | n + 1, e, s, E, hCN, hen, hPn, hT, hX, hT1, hP, hS, hGP, hGS, hR, hK => by
    have hb := ndp_ex_gB c q M Z e (P0 + e) {s with CN := List.replicate n false} E hT hX hT1
      hP hS hGP hGS hR hK (by omega) (by omega) hqM
    have hb' : ExecLe (.pop 15 .brk (ndp_gB c) (ndp_gB c)) s.st _
        (tpup_rowT (tpup_V M Z) + 1) :=
      ExecLe.pop_same (b := false) (s := List.replicate n false) (by simp [hCN, List.replicate_succ])
        (by rw [tpup_u15]; exact hb)
    have ih := ndp_ex_gL c q M Z P0 hqM n (e + 1) {s with CN := List.replicate n false, GP := List.replicate (e + 1) false, GS := List.replicate (q - 1 - (e + 1)) false, PRE := List.replicate (P0 + e + 1) false, SUF := List.replicate (M - 1 - (P0 + e + 1)) false, R := rv (E ++ ndp_gEl q M c (P0 + e) e)}
      _ rfl (by omega) (by omega) hT hX hT1 (by simp [Nat.add_assoc]) (by simp [Nat.add_assoc])
      rfl rfl rfl hK
    refine (ExecLe.loop_norm hb' ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    congr 1; cases s
    simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero,
      List.append_assoc]
    simp [ndp_gEl, show e + 1 + n = e + (n + 1) by omega,
      show P0 + e + 1 + n = P0 + e + (n + 1) by omega, Nat.add_assoc, Nat.add_comm 1]

def ndp_gadC (c : ℕ) : Cmd :=
  .seq (drain 12) (.seq (copyVia 4 13 3) (.seq (tpp_pop1 13) (.seq (copyVia 4 15 3) (ndp_gL c))))

theorem ndp_ex_gadC (c q M Z P0 g : ℕ) (hqM : q ≤ M) (s : tpup_S)
    (E : List SatSym) (hCN : s.CN = []) (hPM : P0 + q ≤ M) (hT : s.T = []) (hX : s.X = [])
    (hT1 : s.T1 = []) (hQ : s.QQ = List.replicate q false)
    (hP : s.PRE = List.replicate P0 false) (hS : s.SUF = List.replicate (M - 1 - P0) false)
    (hGP : s.GP = List.replicate g false) (hGS : s.GS = []) (hR : s.R = rv E)
    (hK : tpup_KH s.K q M) :
    ExecLe (ndp_gadC c) s.st (.norm {s with GP := List.replicate q false, PRE := List.replicate (P0 + q) false, SUF := List.replicate (M - 1 - (P0 + q)) false, R := rv (E ++ (List.range q).flatMap fun e => ndp_gEl q M c (P0 + e) e)}.st)
      (q * (tpup_rowT (tpup_V M Z) + 1) + 2 * g + 12 * q + 20) := by
  obtain ⟨R0, Mn0, T0, X0, QQ0, PRE0, SUF0, T10, RW0, A0, B0, C0, GP0, GS0, AP0, CN0, BP0, CP0,
    K0⟩ := s
  simp only at hCN hT hX hT1 hQ hP hS hGP hGS hR hK
  subst hCN hT hX hT1 hQ hP hS hGP hGS hR
  set s : tpup_S := ⟨rv E, Mn0, [], [], List.replicate q false, List.replicate P0 false,
    List.replicate (M - 1 - P0) false, [], RW0, A0, B0, C0, List.replicate g false, [], AP0, [],
    BP0, CP0, K0⟩ with hs0
  have hX : s.X = [] := rfl
  have hT : s.T = [] := rfl
  have hT1 : s.T1 = [] := rfl
  have hR : s.R = rv E := rfl
  have hP : s.PRE = List.replicate P0 false := rfl
  have hS : s.SUF = List.replicate (M - 1 - P0) false := rfl
  have hGP : s.GP = List.replicate g false := rfl
  have hQ : s.QQ = List.replicate q false := rfl
  have hGS : s.GS = [] := rfl
  have hCN : s.CN = [] := rfl
  have p1 := exec_drain 12 _ s.st rfl
  rw [tpup_u12] at p1
  have p2 := ExecLe.of (exec_copyVia (a := 4) (b := 13) (t := 3) (by norm_num) (by norm_num)
    (by norm_num) {s with GP := []}.st (by simp [hX]))
  simp only [tpup_u13, tpup_st4, tpup_st13, hQ, hGS, List.append_nil] at p2
  have p3 := tpp_ex_pop1 13 q {s with GP := [], GS := List.replicate q false}.st rfl
  rw [tpup_u13] at p3
  have p4 := ExecLe.of (exec_copyVia (a := 4) (b := 15) (t := 3) (by norm_num) (by norm_num)
    (by norm_num) {s with GP := [], GS := List.replicate (q - 1) false}.st (by simp [hX]))
  simp only [tpup_u15, tpup_st4, tpup_st15, hQ, hCN, List.append_nil] at p4
  have p5 := ndp_ex_gL c q M Z P0 hqM q 0 {s with GP := [], GS := List.replicate (q - 1) false, CN := List.replicate q false} E rfl (by omega) (by omega) hT hX hT1 (by simp [hP])
    (by simp [hS]) rfl (by simp) hR hK
  refine ((ExecLe.of p1).seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5)))).cast ?_ ?_
  · refine congrArg Res.norm (congrArg tpup_S.st ?_)
    simp [s]
  · rw [tpup_st12, hGP]; simp; omega

end Pnp.Karp.NumDM
