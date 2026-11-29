import Pnp.Karp.DegConnVerB

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP: the whole verifier program

For the rows `dr :: kr :: M` of the instance (`n = |M|`, `l` the symbols of the rows of `M` with
their separators) and the certificate `y`, the verifier `dcv_ver`

1. parses (`phaseA`, `trimC 2`, `move 2 1`), strips `dr` into the unary `d` (stack `5`) and `kr`
   into the unary `K` (no such rows: reject), counts `n`;
2. builds the matrix `B` of the chosen entries from `M` and the first `|l|` bits of `y`
   (`mdv_bld`, `Pnp/Karp/MinEqDiVerB.lean`: an entry is chosen iff it is `pos` in `M` and its bit
   is set), puts its code on stack `1` and a copy on stack `23`, checks `K ≤ #B`;
3. runs the loop `dcv_outL` (`Pnp/Karp/DegConnVerB.lean`) over the entries of `B`;
4. runs the DEGREE-CONSTRAINED SPANNING TREE verifier core (`dcv_pre`, `dcv_mainL` of
   `Pnp/Karp/DegTreeVer.lean`) on the matrix `B` with the degree bound `n` and the rest of `y`:
   a spanning tree of the graph of `B`, i.e. connectivity.

`dcv_exec_ver`: the program halts with `dcv_res (dec z).1 (dec z).2` within `dcv_Tver |z|`
steps.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-- The answer of the spanning tree core on the matrix `B` (`m` vertices, degree bound `m`). -/
def dcv_dt (B : List (List SatSym)) (m : ℕ) (y : Str) : Bool :=
  decide (m = 0) || (hv_permOk (hv_tk m y) (List.replicate m false) &&
    dcv_mainF B m m (m - 1) (y.drop m) (hv_orV (hv_tk m y) (List.replicate m false)) [])

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def dcv_resR : List (List SatSym) → Str → Bool
  | dr :: kr :: M, y =>
    decide (kr.length ≤ (mdv_bl (M.flatMap (· ++ [sep])) y).count pos) &&
      match dcv_oF (mdv_rowsB M y) M.length dr.length
          ((mdv_rowsB M y).flatMap (· ++ [sep])) 0 0 M.length
          (y.drop (M.flatMap (· ++ [sep])).length) [] with
      | none => false
      | some (y2, _) => dcv_dt (mdv_rowsB M y) M.length y2
  | _, _ => false

/-- The answer of the verifier on `(w, y)`. -/
def dcv_res (w : List SatSym) (y : Str) : Bool := dcv_resR (clauses w) y

def dcv_cpre : Cmd :=
  .seq lcv_strip (.seq (hv_mvo 2 5) (.seq lcv_strip (.seq (hv_mvo 2 9) (.seq (copyVia 1 3 10)
    (.seq hv_cntL (.seq mdv_bld (.seq (move 3 1) (.seq (hv_mvo 2 11) (.seq (hv_mvo 9 2)
      (.seq lcv_kL (.seq (drain 11) (.seq (copyVia 1 23 10) (.seq (copyVia 4 19 10)
        (copyVia 4 22 10))))))))))))))

def dcv_cpost : Cmd :=
  .seq (drain 5) (.seq (drain 8) (.seq (hv_mvo 4 2)
    (.seq Pnp.Karp.DegTree.dcv_pre dcv_mainL)))

def dcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq dcv_cpre (.seq dcv_outL dcv_cpost))))

theorem dcv_oF_len (B : List (List SatSym)) (n d : ℕ) : ∀ (l : List SatSym) (u v c : ℕ)
    (R SS R' SS' : Str), dcv_oF B n d l u v c R SS = some (R', SS') →
    SS'.length = SS.length ∨ SS'.length = n * d
  | [], u, v, c, R, SS, R', SS', h => by
    simp only [dcv_oF, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; omega
  | x :: l, u, v, c, R, SS, R', SS', h => by
    cases x with
    | sep => exact dcv_oF_len B n d l _ _ _ _ _ _ _ h
    | zero => exact dcv_oF_len B n d l _ _ _ _ _ _ _ h
    | neg => exact dcv_oF_len B n d l _ _ _ _ _ _ _ h
    | pos =>
      rcases c with _ | c
      · simp [dcv_oF] at h
      · simp only [dcv_oF] at h
        rcases he : dcv_eF B n d u v R SS with _ | ⟨R1, SS1⟩
        · rw [he] at h; simp at h
        · rw [he] at h
          have h1 := dcv_oF_len B n d l _ _ _ _ _ _ _ h
          have h2 := dcv_eF_len B n d u v _ _ _ _ he
          omega

theorem dcv_ok_pre : siv_ok 19 (.seq Pnp.Karp.DegTree.dcv_pre dcv_mainL) = true := by decide

/-- Cost of the run (`L` bounds all lengths). -/
def dcv_Trun (L : ℕ) : ℕ := 50000 * (L + 2) ^ 3

theorem dcv_ex_pre (dr kr : List SatSym) (M : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ dr :: kr :: M, sep ∉ r) :
    ExecLe dcv_cpre (siv_s0 y (enc (dr :: kr :: M))).st
      (if kr.length ≤ (mdv_bl (M.flatMap (· ++ [sep])) y).count pos then
        .norm (⟨⟨y.drop (M.flatMap (· ++ [sep])).length, enc (mdv_rowsB M y), [], [],
          List.replicate M.length true, List.replicate dr.length true, [], [], [], [], [], [], [],
          [], [], [], [], [], []⟩, List.replicate M.length true, [], [],
          List.replicate M.length true, enc (mdv_rowsB M y)⟩ : siv_S).st
      else .halt false)
      (10 * dr.length + 20 * kr.length + 60 * (M.flatMap (· ++ [sep])).length + 100) := by
  have hdr : sep ∉ dr := hsep dr (by simp)
  have hkr : sep ∉ kr := hsep kr (by simp)
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set l := M.flatMap (· ++ [sep]) with hl
  set m := M.length
  set d := dr.length
  set k := kr.length
  set B := mdv_rowsB M y
  set cnt := (mdv_bl l y).count pos
  have hlen : (enc M).length = 2 * l.length := by simp only [enc, length_flatMap_ic, l]
  have hml : m ≤ l.length := by
    have := sum_length_le M; simp only [l]; omega
  have hcnt : cnt ≤ l.length := by
    have := List.count_le_length (a := pos) (l := mdv_bl l y); rw [mdv_length_bl] at this
    exact this
  -- 1. strip `dr`
  have h1 := mdv_lift (c := lcv_strip) (by decide) (s := siv_s0 y (enc (dr :: kr :: M)))
    (lcv_ex_strip dr (enc (kr :: M)) (hv_s0 y (enc (dr :: kr :: M))) hdr (lcv_enc_cons dr _))
  set s1 : siv_S := ⟨⟨y, enc (kr :: M), List.replicate d true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h1' : ExecLe lcv_strip (siv_s0 y (enc (dr :: kr :: M))).st (.norm s1.st) (3 * d + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  -- 2. `I := 1^d`
  have h2 := hv_ex_mvo (a := 2) (b := 5) (by decide) (by decide) (by decide) s1.b.st rfl
  simp only [hv_st2, hv_st5, hv_u2, hv_u5] at h2
  have h2' := mdv_lift (c := hv_mvo 2 5) (by decide) (s := s1) h2
  set s2 : siv_S := ⟨⟨y, enc (kr :: M), [], [], [], List.replicate d true, [], [], [], [], [], [],
    [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h2'' : ExecLe (hv_mvo 2 5) s1.st (.norm s2.st) (4 * d + 4) :=
    h2'.cast (by simp [s1, s2]) (by simp [s1])
  -- 3. strip `kr`
  have h3 := mdv_lift (c := lcv_strip) (by decide) (s := s2)
    (lcv_ex_strip kr (enc M) s2.b hkr (lcv_enc_cons kr M))
  set s3 : siv_S := ⟨⟨y, enc M, List.replicate k true, [], [], List.replicate d true, [], [], [],
    [], [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h3' : ExecLe lcv_strip s2.st (.norm s3.st) (3 * k + 3) :=
    h3.cast (by simp [s2, s3]; rfl) le_rfl
  -- 4. `S := 1^k`
  have h4 := hv_ex_mvo (a := 2) (b := 9) (by decide) (by decide) (by decide) s3.b.st rfl
  simp only [hv_st2, hv_st9, hv_u2, hv_u9] at h4
  have h4' := mdv_lift (c := hv_mvo 2 9) (by decide) (s := s3) h4
  set s4 : siv_S := ⟨⟨y, enc M, [], [], [], List.replicate d true, [], [], [],
    List.replicate k true, [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h4'' : ExecLe (hv_mvo 2 9) s3.st (.norm s4.st) (4 * k + 4) :=
    h4'.cast (by simp [s3, s4]) (by simp [s3])
  -- 5. count the rows
  have h5 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s4.st rfl
  simp only [siv_st1, siv_st3, siv_u3] at h5
  set s5 : siv_S := ⟨⟨y, enc M, [], enc M, [], List.replicate d true, [], [], [],
    List.replicate k true, [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h5' : ExecLe (copyVia 1 3 10) s4.st (.norm s5.st) (5 * (enc M).length + 4) :=
    h5.cast (by simp [s4, s5]) (by simp [s4])
  have h6 := hv_ex_cntL l s5.b (by simp [s5, enc, l])
  rw [hv_count_sep M hsM] at h6
  have h6' := mdv_lift (c := hv_cntL) (by decide) (s := s5) h6
  set s6 : siv_S := ⟨⟨y, enc M, [], [], List.replicate m true, List.replicate d true, [], [], [],
    List.replicate k true, [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h6'' : ExecLe hv_cntL s5.st (.norm s6.st) (3 * l.length + 2) :=
    h6'.cast (by simp [s5, s6]; rfl) le_rfl
  -- 6. build `B`
  have h7 := mdv_ex_bld l s6.b (by simp [s6, enc, l])
  have h7' := mdv_lift (c := mdv_bld) (by decide) (s := s6) h7
  set s7 : siv_S := ⟨⟨y.drop l.length, [], List.replicate cnt true,
    ((mdv_bl l y).flatMap ic).reverse, List.replicate m true, List.replicate d true, [], [], [],
    List.replicate k true, [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h7'' : ExecLe mdv_bld s6.st (.norm s7.st) (6 * l.length + 2) :=
    h7'.cast (by simp [s6, s7, cnt]) le_rfl
  have h8 := exec_move (a := 3) (b := 1) (by decide) _ s7.st rfl
  simp only [siv_st3, siv_st1, siv_u3, siv_u1] at h8
  set s8 : siv_S := ⟨⟨y.drop l.length, enc B, List.replicate cnt true, [], List.replicate m true,
    List.replicate d true, [], [], [], List.replicate k true, [], [], [], [], [], [], [], [], []⟩,
    [], [], [], [], []⟩
  have h8' : ExecLe (move 3 1) s7.st (.norm s8.st) (4 * l.length + 2) :=
    (ExecLe.of h8).cast (by simp [s7, s8, enc, B, mdv_bl_rows, l])
      (by simp only [s7, List.length_reverse, length_flatMap_ic, mdv_length_bl]; omega)
  -- 7. the count check
  have h9 := hv_ex_mvo (a := 2) (b := 11) (by decide) (by decide) (by decide) s8.b.st rfl
  simp only [hv_st2, hv_st11, hv_u2, hv_u11] at h9
  have h9' := mdv_lift (c := hv_mvo 2 11) (by decide) (s := s8) h9
  set s9 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    List.replicate d true, [], [], [], List.replicate k true, [], List.replicate cnt true, [], [],
    [], [], [], [], []⟩, [], [], [], [], []⟩
  have h9'' : ExecLe (hv_mvo 2 11) s8.st (.norm s9.st) (4 * cnt + 4) :=
    h9'.cast (by simp [s8, s9]) (by simp [s8])
  have h10 := hv_ex_mvo (a := 9) (b := 2) (by decide) (by decide) (by decide) s9.b.st rfl
  simp only [hv_st2, hv_st9, hv_u2, hv_u9] at h10
  have h10' := mdv_lift (c := hv_mvo 9 2) (by decide) (s := s9) h10
  set s10 : siv_S := ⟨⟨y.drop l.length, enc B, List.replicate k true, [], List.replicate m true,
    List.replicate d true, [], [], [], [], [], List.replicate cnt true, [], [],
    [], [], [], [], []⟩, [], [], [], [], []⟩
  have h10'' : ExecLe (hv_mvo 9 2) s9.st (.norm s10.st) (4 * k + 4) :=
    h10'.cast (by simp [s9, s10]) (by simp [s9])
  have h11 := lcv_ex_kL k cnt s10.b rfl rfl
  by_cases hk : k ≤ cnt
  swap
  · rw [if_neg hk] at h11
    have h11' := siv_lift (c := lcv_kL) (by decide) (s := s10) h11
    simp only [siv_glR_halt] at h11'
    rw [if_neg hk]
    refine (h1'.seq_norm (h2''.seq_norm (h3'.seq_norm (h4''.seq_norm (h5'.seq_norm
      (h6''.seq_norm (h7''.seq_norm (h8'.seq_norm (h9''.seq_norm (h10''.seq_norm
        (ExecLe.seq_halt h11'))))))))))).cast rfl ?_
    omega
  rw [if_pos hk] at h11
  rw [if_pos hk]
  have h11' := mdv_lift (c := lcv_kL) (by decide) (s := s10) h11
  have h12 := hv_ex_drain 11 {s10 with b := {s10.b with P := [], K := List.replicate (cnt - k) true}}.st
  simp only [siv_st11] at h12
  rw [siv_u_lo _ _ (by decide), hv_u11] at h12
  set s12 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    List.replicate d true, [], [], [], [], [], [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h12' : ExecLe (drain 11)
      {s10 with b := {s10.b with P := [], K := List.replicate (cnt - k) true}}.st
      (.norm s12.st) (2 * (cnt - k) + 2) := h12.cast (by simp [s10, s12]; rfl) (by simp)
  have h13 := hv_ex_copy (a := 1) (b := 23) (by decide) (by decide) (by decide) s12.st rfl
  simp only [siv_st1, siv_st23, siv_u23] at h13
  set s13 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    List.replicate d true, [], [], [], [], [], [], [], [], [], [], [], [], []⟩, [], [], [], [],
    enc B⟩
  have h13' : ExecLe (copyVia 1 23 10) s12.st (.norm s13.st) (5 * (enc B).length + 4) :=
    h13.cast (by simp [s12, s13]) (by simp [s12])
  have h14 := hv_ex_copy (a := 4) (b := 19) (by decide) (by decide) (by decide) s13.st rfl
  simp only [siv_st4, siv_st19, siv_u19] at h14
  set s14 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    List.replicate d true, [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate m true, [], [], [], enc B⟩
  have h14' : ExecLe (copyVia 4 19 10) s13.st (.norm s14.st) (5 * m + 4) :=
    h14.cast (by simp [s13, s14]) (by simp [s13])
  have h15 := hv_ex_copy (a := 4) (b := 22) (by decide) (by decide) (by decide) s14.st rfl
  simp only [siv_st4, siv_st22, siv_u22] at h15
  have h15' : ExecLe (copyVia 4 22 10) s14.st (.norm (⟨⟨y.drop l.length, enc B, [], [],
      List.replicate m true, List.replicate d true, [], [], [], [], [], [], [], [], [], [], [], [],
      []⟩, List.replicate m true, [], [], List.replicate m true, enc B⟩ : siv_S).st)
      (5 * m + 4) :=
    h15.cast (by simp [s14]) (by simp [s14])
  have hencB : (enc B).length = (enc M).length := by
    obtain ⟨hBl, hBs⟩ := mdv_rowsB_len M y
    rw [siv_length_enc, siv_length_enc, hBl, hBs]
  refine (h1'.seq_norm (h2''.seq_norm (h3'.seq_norm (h4''.seq_norm (h5'.seq_norm
    (h6''.seq_norm (h7''.seq_norm (h8'.seq_norm (h9''.seq_norm (h10''.seq_norm
      (h11'.seq_norm (h12'.seq_norm (h13'.seq_norm (h14'.seq_norm h15')))))))))))))).cast
    rfl ?_
  omega

theorem dcv_ex_crun (dr kr : List SatSym) (M : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ dr :: kr :: M, sep ∉ r) (L : ℕ) (hL : (enc (dr :: kr :: M)).length ≤ 2 * L)
    (hy : y.length ≤ L) :
    ExecLe (.seq dcv_cpre (.seq dcv_outL dcv_cpost)) (siv_s0 y (enc (dr :: kr :: M))).st
      (.halt (dcv_resR (dr :: kr :: M) y)) (dcv_Trun L) := by
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set l := M.flatMap (· ++ [sep]) with hl
  set m := M.length
  set d := dr.length
  set k := kr.length
  set B := mdv_rowsB M y
  set cnt := (mdv_bl l y).count pos
  set l' := B.flatMap (· ++ [sep]) with hl'
  have hll : l'.length = l.length := by
    rw [hl', ← mdv_bl_rows, mdv_length_bl]
  have hsB : ∀ r ∈ B, sep ∉ r := mdv_rowsB_sep M y hsM
  obtain ⟨hBl, hBs⟩ := mdv_rowsB_len M y
  have hencB : (enc B).length = 2 * l.length := by
    rw [siv_length_enc, hBl, hBs]; simp only [l]; rw [← sum_length_le]
  have hlen := siv_length_enc_cons dr (kr :: M)
  rw [siv_length_enc_cons kr M] at hlen
  have hencM : (enc M).length = 2 * l.length := by simp only [enc, length_flatMap_ic, l]
  have hml : m ≤ l.length := by
    have := sum_length_le M; simp only [l]; omega
  have hsl : (M.map List.length).sum ≤ l.length := by
    have := sum_length_le M; simp only [l]; omega
  have hdL : d ≤ L := by omega
  have hlL : l.length ≤ L := by omega
  have hmL : m ≤ L := by omega
  have hP := dcv_ex_pre dr kr M y hsep
  simp only [← hl] at hP
  simp only [dcv_resR, ← hl]
  have hTrun : 50000 * (L + 2) ^ 3 = dcv_Trun L := rfl
  have e3 : (L + 2) ^ 3 = L * L * L + 6 * (L * L) + 12 * L + 8 := by ring
  by_cases hk : k ≤ cnt
  swap
  · rw [if_neg hk] at hP
    rw [decide_eq_false (show ¬ kr.length ≤ cnt from hk), Bool.false_and]
    refine (ExecLe.seq_halt hP).mono ?_
    rw [← hTrun, e3]; nlinarith
  rw [if_pos hk] at hP
  rw [decide_eq_true (show kr.length ≤ cnt from hk), Bool.true_and]
  set s15 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    List.replicate d true, [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate m true, [], [], List.replicate m true, enc B⟩
  set Ts := hv_Tsc m B
  set C := dcv_Te m d (enc B).length Ts l.length l.length + 20 * l.length + 100
  have hi : dcv_OI B m d s15 := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, by simp [s15]⟩, rfl, rfl, rfl, rfl⟩
  have hO := dcv_ex_outL B m d hsB C l.length hml le_rfl l' 0 0 m s15 hi rfl rfl rfl
    (by simp [s15, enc, l']) (by omega) (by omega) le_rfl
  have hTs : Ts ≤ 7 * (L * L) + 32 * L + 8 := by
    simp only [Ts]
    rw [hv_Tsc_eq, hBl, hBs]
    have := Nat.mul_le_mul hmL (show 7 * m + 20 ≤ 7 * L + 20 by omega)
    nlinarith
  have hmd : m * d ≤ L * L := Nat.mul_le_mul hmL hdL
  have hC : C ≤ 67 * (L * L) + 226 * L + 268 := by
    simp only [C, dcv_Te, dcv_Th, hencB]; nlinarith
  have hCO := Nat.mul_le_mul (show l'.length + 1 ≤ L + 1 by omega) hC
  have hpost : ∀ (T1 T2 : ℕ), T1 ≤ 10 * d + 20 * k + 60 * l.length + 100 → T2 ≤ (L + 1) *
      (67 * (L * L) + 226 * L + 268) → T1 + T2 ≤ dcv_Trun L - (200 * (L * L * L) +
        1000 * (L * L) + 1000 * L + 1000) := by
    intro T1 T2 h1 h2
    rw [← hTrun, e3]
    have : T1 ≤ 100 * L + 100 := by omega
    have h3 : (L + 1) * (67 * (L * L) + 226 * L + 268) = 67 * (L * L * L) + 293 * (L * L) +
        494 * L + 268 := by ring
    omega
  rcases ho : dcv_oF B m d l' 0 0 m (y.drop l.length) [] with _ | ⟨y2, SS'⟩
  · have hO' : ExecLe dcv_outL s15.st (.halt false) ((l'.length + 1) * C) := by
      have := hO; simp only [s15] at this; rw [ho] at this; exact this
    refine (hP.seq_norm (ExecLe.seq_halt hO')).mono ?_
    have := hpost _ _ le_rfl hCO
    omega
  have hO' : ExecLe dcv_outL s15.st (.norm (⟨⟨y2, enc B, [], [], List.replicate m true,
      List.replicate d true, [], [], SS', [], [], [], [], [], [], [], [], [], []⟩,
      List.replicate m true, [], [], [], []⟩ : siv_S).st) ((l'.length + 1) * C) := by
    have := hO; simp only [s15] at this; rw [ho] at this; exact this
  have hSS : SS'.length ≤ m * d := by
    rcases dcv_oF_len B m d _ _ _ _ _ _ _ _ ho with h | h
    · rw [h, List.length_nil]; exact Nat.zero_le _
    · omega
  -- the post-processing
  set s16 : siv_S := ⟨⟨y2, enc B, [], [], List.replicate m true,
      List.replicate d true, [], [], SS', [], [], [], [], [], [], [], [], [], []⟩,
      List.replicate m true, [], [], [], []⟩
  have g1 := hv_ex_drain 5 s16.b.st
  simp only [hv_st5, hv_u5] at g1
  have g1' := mdv_lift (c := drain 5) (by decide) (s := s16) g1
  have g2 := hv_ex_drain 8 {s16.b with I := []}.st
  simp only [hv_st8, hv_u8] at g2
  have g2' := mdv_lift (c := drain 8) (by decide) (s := {s16 with b := {s16.b with I := []}}) g2
  have g3 := hv_ex_mvo (a := 4) (b := 2) (by decide) (by decide) (by decide)
    {s16.b with I := [], Z := []}.st rfl
  simp only [hv_st4, hv_u4, hv_st2, hv_u2] at g3
  have g3' := mdv_lift (c := hv_mvo 4 2) (by decide)
    (s := {s16 with b := {s16.b with I := [], Z := []}}) g3
  set s19 : siv_S := ⟨{hv_s0 y2 (enc B) with P := List.replicate m true},
    List.replicate m true, [], [], [], []⟩
  have g3'' : ExecLe (hv_mvo 4 2) {s16 with b := {s16.b with I := [], Z := []}}.st
      (.norm s19.st) (4 * m + 4) := g3'.cast (by simp [s16, s19]) (by simp [s16])
  have g4 := siv_lift dcv_ok_pre (s := s19)
    (Pnp.Karp.DegTree.dcv_ex_run B (List.replicate m true) y2 hsB)
  have hBm : B.length = m := hBl
  simp only [siv_glR_halt, hBm, List.length_replicate] at g4
  have hdt : (decide (m = 0) || (hv_permOk (hv_tk m y2) (List.replicate m false) &&
      dcv_mainF B m m (m - 1) (y2.drop m) (hv_orV (hv_tk m y2) (List.replicate m false)) [])) =
      dcv_dt B m y2 := rfl
  rw [hdt] at g4
  refine (hP.seq_norm (hO'.seq_norm (g1'.seq_norm (g2'.seq_norm (g3''.seq_norm g4))))).cast
    rfl ?_
  have hTb : dcv_Tb m m (enc B).length (hv_Tsc m B) + 1 ≤ 74 * (L * L) + 304 * L + 217 := by
    simp only [dcv_Tb, hencB]
    have := Nat.mul_le_mul hmL hmL
    change 60 * (m * m) + 200 * m + 10 * (2 * l.length) + 2 * Ts + 200 + 1 ≤ _
    omega
  have hD := Nat.mul_le_mul hmL hTb
  have h1 := hpost _ _ le_rfl hCO
  have h4 : 10 * (enc B).length + 100 * m + 100 ≤ 200 * L + 100 := by omega
  have h5 : L * (74 * (L * L) + 304 * L + 217) = 74 * (L * L * L) + 304 * (L * L) + 217 * L := by
    ring
  simp only [s16, List.length_replicate]
  omega

theorem dcv_ex_run_short (y : Str) (rs : List (List SatSym)) (hrs : rs.length ≤ 1)
    (hsep : ∀ r ∈ rs, sep ∉ r) :
    ExecLe (.seq dcv_cpre (.seq dcv_outL dcv_cpost)) (siv_s0 y (enc rs)).st
      (.halt (dcv_resR rs y)) (10 * (enc rs).length + 20) := by
  rcases rs with _ | ⟨dr, _ | ⟨kr, M⟩⟩
  · have h := siv_lift (c := lcv_strip) (by decide) (s := siv_s0 y (enc []))
      (lcv_ex_strip_nil (hv_s0 y (enc [])) rfl)
    exact (ExecLe.seq_halt (ExecLe.seq_halt h)).cast rfl (by omega)
  · have hdr : sep ∉ dr := hsep dr (by simp)
    have h1 := mdv_lift (c := lcv_strip) (by decide) (s := siv_s0 y (enc [dr]))
      (lcv_ex_strip dr (enc []) (hv_s0 y (enc [dr])) hdr (lcv_enc_cons dr []))
    set s1 : siv_S := ⟨⟨y, enc [], List.replicate dr.length true, [], [], [], [], [], [], [], [],
      [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
    have h1' : ExecLe lcv_strip (siv_s0 y (enc [dr])).st (.norm s1.st) (3 * dr.length + 3) :=
      h1.cast (by simp only [List.append_nil]; rfl) le_rfl
    have h2 := hv_ex_mvo (a := 2) (b := 5) (by decide) (by decide) (by decide) s1.b.st rfl
    simp only [hv_st2, hv_st5, hv_u2, hv_u5] at h2
    have h2' := mdv_lift (c := hv_mvo 2 5) (by decide) (s := s1) h2
    set s2 : siv_S := ⟨⟨y, enc [], [], [], [], List.replicate dr.length true, [], [], [], [], [],
      [], [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
    have h2'' : ExecLe (hv_mvo 2 5) s1.st (.norm s2.st) (4 * dr.length + 4) :=
      h2'.cast (by simp [s1, s2]) (by simp [s1])
    have h3 := siv_lift (c := lcv_strip) (by decide) (s := s2) (lcv_ex_strip_nil s2.b rfl)
    simp only [siv_glR_halt] at h3
    refine (ExecLe.seq_halt (h1'.seq_norm (h2''.seq_norm (ExecLe.seq_halt h3)))).cast rfl ?_
    rw [siv_length_enc_cons]; omega
  · simp at hrs

/-- Time bound of the verifier. -/
def dcv_Tver (L : ℕ) : ℕ := 100000 * (L + 2) ^ 3

theorem dcv_exec_ver (z : Str) :
    ExecLe dcv_ver (init [z]).stk (.halt (dcv_res (dec z).1 (dec z).2)) (dcv_Tver z.length) := by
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
  have hsep := sep_not_mem_clauses w
  have e3 : (z.length + 2) ^ 3 = z.length * z.length * z.length + 6 * (z.length * z.length) +
      12 * z.length + 8 := by ring
  unfold dcv_res dcv_ver
  by_cases hshort : (clauses w).length ≤ 1
  · have hR := dcv_ex_run_short y (clauses w) hshort hsep
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
    rw [htl, hen]
    unfold dcv_Tver; rw [e3]; nlinarith
  rcases hc : clauses w with _ | ⟨dr, _ | ⟨kr, M⟩⟩
  · rw [hc] at hshort; simp at hshort
  · rw [hc] at hshort; simp at hshort
  rw [hc] at hM hen hsep
  have hR := dcv_ex_crun dr kr M y hsep z.length (by omega) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  unfold dcv_Tver dcv_Trun; rw [e3]; nlinarith

theorem dcv_Tver_le (n : ℕ) : dcv_Tver n ≤ tb 20 n := by
  unfold dcv_Tver tb
  have h17 : 2 ^ 17 ≤ (n + 2) ^ 17 := Nat.pow_le_pow_left (by omega) 17
  have e : (n + 2) ^ 20 = (n + 2) ^ 17 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 100000 ≤ (n + 2) ^ 17 := le_trans (by norm_num) h17
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.DegConn
