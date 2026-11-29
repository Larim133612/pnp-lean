import Pnp.Karp.SplitDSVerA

/-!
# Split DOMINATING SET ∈ NP: the whole verifier

The certificate is `y = C ++ y'`: with `L = clauses w` and `n = |L| - 1` (the graph rows), the
first `n` bits (padded, `C = hv_tk n y`) are the colours (`true`: clique), the rest `y'` is the
DOMINATING SET certificate of `Pnp/Karp/DomSetVer.lean`.

`sdv_ver` parses its input as `dsv_ver` does, runs the split check `sdv_chk` (on the stack
layout `hv_HS`: copy the row code to `M`, count the rows, read `C`, the pair loop `sdv_oL`
of `Pnp/Karp/SplitDSVerA.lean`, clean up), which halts `false` or restores the parsed state
of the DOMINATING SET verifier with `R = y.drop n`; then the rest of that verifier
(`sdv_dsTail`, as `bdv_dsTail` of M130).

`sdv_exec_ver`: it halts with `sdv_vres (dec z).1 (dec z).2` within `sdv_Tver |z|` steps.
-/

namespace Pnp.Karp.SplitDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## The split check -/

/-- The parsed state: certificate `R`, row code `Q` (stack `3`). -/
abbrev sdv_s0 (y Q : Str) : hv_HS :=
  ⟨y, [], [], Q, [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def sdv_chk : Cmd :=
  .seq (copyVia 3 1 10) (.seq hv_cntL (.seq (.pop 4 .skip .skip .skip) (.seq hv_takeN
    (.seq (copyVia 7 13 10) (.seq (copyVia 7 8 10) (.seq (drain 7) (.seq (copyVia 4 5 10)
    (.seq (.push 6 true) (.seq sdv_oL (.seq (drain 6) (.seq (drain 8) (.seq (drain 4)
    (hv_mvo 1 3)))))))))))))

/-- The colours. -/
def sdv_col (L : List (List SatSym)) (y : Str) : Str := hv_tk (L.length - 1) y

/-- The answer of the split check. -/
def sdv_cres (L : List (List SatSym)) (y : Str) : Bool :=
  sdv_outOk L (sdv_col L y) (L.length - 1) (L.length - 1) 0 (sdv_col L y)

theorem sdv_s0_st (y Q : Str) : (sdv_s0 y Q).st = dsv_st y Q [] [] [] [] [] [] [] := by
  funext j
  by_cases h : j < 19
  · interval_cases j <;> rfl
  · rw [hv_st_big _ _ (by omega)]
    simp only [dsv_st]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]

theorem sdv_ex_chk (L : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ L, sep ∉ r) :
    ExecLe sdv_chk (sdv_s0 y (enc L)).st
      (if sdv_cres L y then .norm (sdv_s0 (y.drop (L.length - 1)) (enc L)).st else .halt false)
      (20 * (enc L).length + 50 * L.length + 100 + (L.length - 1) *
        (sdv_To (L.length - 1) (sdv_Tb (enc L).length (L.length - 1)
          (hv_Tsc (L.length - 1) L)) + 1)) := by
  set n := L.length - 1
  set M := enc L
  set C := sdv_col L y
  have hCl : C.length = n := hv_length_tk _ _
  have hl : (L.flatMap (· ++ [sep])).length * 2 = M.length := by
    simp only [M, enc, length_flatMap_ic]; ring
  have h1 := hv_ex_copy (a := 3) (b := 1) (by decide) (by decide) (by decide)
    (sdv_s0 y M).st rfl
  simp only [hv_st3, hv_st1, hv_u1, List.append_nil] at h1
  have h2 := hv_ex_cntL (L.flatMap (· ++ [sep])) {sdv_s0 y M with M := M} (by simp [M, enc])
  rw [hv_count_sep L hsep] at h2
  simp only [List.append_nil] at h2
  have h3 : ExecLe (.pop 4 .skip .skip .skip)
      {sdv_s0 y M with M := M, Q := [], N := List.replicate L.length true}.st
      (.norm {sdv_s0 y M with M := M, Q := [], N := List.replicate n true}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp only [hv_st4, hv_u4, List.tail_replicate, n]
  have h4 := hv_ex_takeN n {sdv_s0 y M with M := M, Q := [], N := List.replicate n true}
    rfl rfl rfl rfl
  simp only at h4
  rw [show hv_tk n y = C from rfl] at h4
  have h5 := hv_ex_copy (a := 7) (b := 13) (by decide) (by decide) (by decide)
    {sdv_s0 y M with M := M, Q := [], N := List.replicate n true, R := y.drop n, Y := C}.st rfl
  simp only [hv_st7, hv_st13, hv_u13, List.append_nil] at h5
  have h6 := hv_ex_copy (a := 7) (b := 8) (by decide) (by decide) (by decide)
    {sdv_s0 y M with M := M, Q := [], N := List.replicate n true, R := y.drop n, Y := C, F := C}.st rfl
  simp only [hv_st7, hv_st8, hv_u8, List.append_nil] at h6
  have h7 := hv_ex_drain 7
    {sdv_s0 y M with M := M, Q := [], N := List.replicate n true, R := y.drop n, Y := C, F := C, Z := C}.st
  simp only [hv_st7, hv_u7] at h7
  have h8 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {sdv_s0 y M with M := M, Q := [], N := List.replicate n true, R := y.drop n, Y := [], F := C, Z := C}.st rfl
  simp only [hv_st4, hv_st5, hv_u5, List.append_nil] at h8
  have h9 := ExecLe.push 6 true
    {sdv_s0 y M with M := M, Q := [], N := List.replicate n true, R := y.drop n, F := C, Z := C, I := List.replicate n true}.st
  simp only [hv_st6, hv_u6] at h9
  set s9 : hv_HS := {sdv_s0 y M with M := M, Q := [], N := List.replicate n true, R := y.drop n, F := C, Z := C, I := List.replicate n true, X := [true]}
  have h10 := sdv_ex_oL L n C hsep hCl n s9 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (by omega) rfl (by simp [s9, sdv_e])
  simp only [s9, Nat.zero_add] at h10
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c s9.st r T →
      ExecLe (.seq (copyVia 3 1 10) (.seq hv_cntL (.seq (.pop 4 .skip .skip .skip) (.seq hv_takeN
        (.seq (copyVia 7 13 10) (.seq (copyVia 7 8 10) (.seq (drain 7) (.seq (copyVia 4 5 10)
        (.seq (.push 6 true) c)))))))))
        (sdv_s0 y M).st r
        (5 * M.length + 4 + (3 * (L.flatMap (· ++ [sep])).length + 2 + (2 + (10 * n + 8 +
          (5 * C.length + 4 + (5 * C.length + 4 + (2 * C.length + 2 +
          (5 * (List.replicate n true).length + 4 + (1 + T))))))))) := by
    intro c r T h
    exact h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
      (h7.seq_norm (h8.seq_norm (h9.seq_norm h))))))))
  unfold sdv_chk sdv_cres
  rw [show sdv_col L y = C from rfl]
  by_cases hok : sdv_outOk L C n n 0 C = true
  · rw [if_pos hok] at h10
    rw [if_pos hok]
    set s10 : hv_HS := {s9 with I := [], X := sdv_e n, F := C.drop n}
    have d1 := hv_ex_drain 6 s10.st
    simp only [hv_st6, hv_u6] at d1
    have d2 := hv_ex_drain 8 {s10 with X := []}.st
    simp only [hv_st8, hv_u8] at d2
    have d3 := hv_ex_drain 4 {s10 with X := [], Z := []}.st
    simp only [hv_st4, hv_u4] at d3
    have d4 := hv_ex_mvo (a := 1) (b := 3) (by decide) (by decide) (by decide)
      {s10 with X := [], Z := [], N := []}.st rfl
    simp only [hv_st1, hv_st3, hv_u1, hv_u3, List.append_nil] at d4
    have t := hpre _ _ _ (h10.seq_norm (d1.seq_norm (d2.seq_norm (d3.seq_norm d4))))
    refine t.cast ?_ ?_
    · have : C.drop n = [] := List.drop_eq_nil_of_le (by omega)
      simp only [s10, s9, this, List.append_nil]
    · simp only [s10, s9, hCl, List.length_replicate, sdv_e_length]
      omega
  · rw [if_neg hok] at h10
    rw [if_neg hok]
    refine (hpre _ _ _ (ExecLe.seq_halt h10)).cast rfl ?_
    simp only [hCl, List.length_replicate]
    omega

/-! ## The rest of the DOMINATING SET verifier (as `bdv_dsTail`, M130) -/

def sdv_dsTail : Cmd :=
  .seq dsv_bL (.seq dsv_aL (.seq (move 7 3) (.seq (move 5 4) (.seq (move 10 9) dsv_mL))))

theorem sdv_ex_dsTail (w : List SatSym) (y : Str) :
    ExecLe sdv_dsTail (dsv_st y (enc (clauses w)) [] [] [] [] [] [] [])
      (.halt (dsv_vres w y)) (50 * (trunc w).length + 40) := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  unfold dsv_vres sdv_dsTail
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · exact (ExecLe.seq_halt (dsv_ex_bdEnd y [] [] [] [] [] [] [])).cast rfl (by omega)
  · rw [hcw] at hsum hsep
    rw [enc_cons]
    have hB := dsv_ex_bd y (enc rows) [] [] [] [] [] [] kr 0 (hsep kr (by simp))
    simp only [List.replicate_zero, Nat.add_zero] at hB
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
    have h1 := dsv_ex_pass1 rows y [] [] [] [] kr.length hrs
    simp only [List.append_nil] at h1
    set P := hsv_pad y rows.length
    have hPl : P.length = rows.length := hsv_pad_length _ _
    have hEl := dsv_enc_length rows
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    by_cases hc : P.count true ≤ kr.length
    · rw [if_pos hc] at h1
      set σ₃ := dsv_st (y.drop rows.length) [] [] P.reverse
        (List.replicate (kr.length - P.count true) true) (enc rows).reverse
        (dsv_dm rows y []) [] P.reverse
      have hM1 := exec_move (a := 7) (b := 3) (by decide) _ σ₃ rfl
      simp only [σ₃, dsv_u7, dsv_u3, dsv_st_3, dsv_st_7, List.reverse_reverse,
        List.append_nil] at hM1
      have hM2 := exec_move (a := 5) (b := 4) (by decide) _ _ (dsv_st_5 (R := y.drop rows.length)
        (Q := enc rows) (V := []) (W := P.reverse)
        (K := List.replicate (kr.length - P.count true) true) (C := []) (D := dsv_dm rows y [])
        (E := []) (F := P.reverse))
      simp only [dsv_u5, dsv_u4, dsv_st_4, List.reverse_reverse, List.append_nil] at hM2
      have hM3 := exec_move (a := 10) (b := 9) (by decide) _ _ (dsv_st_10
        (R := y.drop rows.length) (Q := enc rows) (V := P) (W := [])
        (K := List.replicate (kr.length - P.count true) true) (C := []) (D := dsv_dm rows y [])
        (E := []) (F := P.reverse))
      simp only [dsv_u10, dsv_u9, dsv_st_9, List.reverse_reverse, List.append_nil] at hM3
      have hR := dsv_ex_main (y.drop rows.length) P
        (List.replicate (kr.length - P.count true) true) rows (dsv_dm rows y []) P hrs
      have := hB.seq_norm (h1.seq_norm ((ExecLe.of hM1).seq_norm ((ExecLe.of hM2).seq_norm
        ((ExecLe.of hM3).seq_norm hR))))
      refine this.cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      simp only [List.length_reverse, hPl, hEl]
      omega
    · rw [if_neg hc] at h1
      have := hB.seq_norm (ExecLe.seq_halt
        (d := (move 7 3).seq ((move 5 4).seq ((move 10 9).seq dsv_mL))) h1)
      refine this.cast (by simp only [P] at hc ⊢; simp [hc]) ?_
      omega

/-! ## The whole verifier -/

def sdv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq sdv_chk sdv_dsTail)))

/-- The answer of the verifier on `(w, y)`. -/
def sdv_vres (w : List SatSym) (y : Str) : Bool :=
  sdv_cres (clauses w) y && dsv_vres w (y.drop ((clauses w).length - 1))

/-- Time bound of the verifier. -/
def sdv_Tver (L : ℕ) : ℕ := 2000 * (L + 2) ^ 4

theorem sdv_bound (Lz n m s Lm : ℕ) (hn : n ≤ Lz) (hm : m ≤ Lz) (hs : s ≤ Lz)
    (hLm : Lm ≤ 2 * Lz) :
    n * (sdv_To n (sdv_Tb Lm n (10 * s + m * (7 * n + 20) + 2 * n + 8)) + 1) ≤
      1000 * (Lz + 2) ^ 4 := by
  set P := Lz + 2 with hPdef
  have hP : 2 ≤ P := by omega
  have hmn : m * (7 * n + 20) ≤ P * (20 * P) := Nat.mul_le_mul (by omega) (by omega)
  have hP2 : 2 * P ≤ P * P := Nat.mul_le_mul_right _ hP
  have hP3 : 2 * (P * P) ≤ P * (P * P) := Nat.mul_le_mul_right _ hP
  have hP4 : 2 * (P * (P * P)) ≤ P * (P * (P * P)) := Nat.mul_le_mul_right _ hP
  have hTb : sdv_Tb Lm n (10 * s + m * (7 * n + 20) + 2 * n + 8) ≤ 200 * (P * P) := by
    unfold sdv_Tb
    have : P * (20 * P) = 20 * (P * P) := by ring
    omega
  have hTo : sdv_To n (sdv_Tb Lm n (10 * s + m * (7 * n + 20) + 2 * n + 8)) ≤
      300 * (P * (P * P)) := by
    unfold sdv_To
    have h1 : n * (sdv_Tb Lm n (10 * s + m * (7 * n + 20) + 2 * n + 8) + 1) ≤
        P * (200 * (P * P) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have : P * (200 * (P * P) + 1) = 200 * (P * (P * P)) + P := by ring
    omega
  have h2 : n * (sdv_To n (sdv_Tb Lm n (10 * s + m * (7 * n + 20) + 2 * n + 8)) + 1) ≤
      P * (300 * (P * (P * P)) + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e : P ^ 4 = P * (P * (P * P)) := by ring
  have e2 : P * (300 * (P * (P * P)) + 1) = 300 * (P * (P * (P * P))) + P := by ring
  rw [e]
  omega

theorem sdv_exec_ver (z : Str) :
    ExecLe sdv_ver (init [z]).stk (.halt (sdv_vres (dec z).1 (dec z).2)) (sdv_Tver z.length) := by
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
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      (sdv_s0 y (enc (clauses w))).st := by
    rw [sdv_s0_st]
    funext j
    simp only [σ₂, σ₁, dsv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (sdv_s0 y (enc (clauses w))).st r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hC := sdv_ex_chk (clauses w) y hsep
  have hb := sdv_bound z.length ((clauses w).length - 1) (clauses w).length
    ((clauses w).map List.length).sum (enc (clauses w)).length (by omega) (by omega) (by omega)
    (by omega)
  rw [← hv_Tsc_eq] at hb
  have hP2 : 2 * (z.length + 2) ≤ (z.length + 2) ^ 4 := by
    have : (z.length + 2) ^ 1 ≤ (z.length + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 * (z.length + 2) ≤ (z.length + 2) * (z.length + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold sdv_ver
  by_cases hok : sdv_cres (clauses w) y = true
  · rw [if_pos hok] at hC
    have hD := sdv_ex_dsTail w (y.drop ((clauses w).length - 1))
    rw [← sdv_s0_st] at hD
    refine (hpre _ _ _ (hC.seq_norm hD)).cast (by simp [sdv_vres, hok]) ?_
    simp only [htl, sdv_Tver]
    rw [hen] at hb ⊢
    omega
  · rw [if_neg hok] at hC
    refine (hpre _ _ _ (ExecLe.seq_halt hC)).cast (by simp [sdv_vres, hok]) ?_
    simp only [htl, sdv_Tver]
    rw [hen] at hb ⊢
    omega

theorem sdv_Tver_le (n : ℕ) : sdv_Tver n ≤ tb 15 n := by
  unfold sdv_Tver tb
  have h11 : 2 ^ 11 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have e : (n + 2) ^ 15 = (n + 2) ^ 11 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 2000 ≤ (n + 2) ^ 11 := le_trans (by norm_num) h11
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.SplitDS
