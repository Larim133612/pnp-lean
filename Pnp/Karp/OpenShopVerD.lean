import Pnp.Karp.OpenShopVerC

/-!
# OPEN-SHOP SCHEDULING ∈ NP: the whole verifier

Program (`osv_ver`):
1. `phaseA`, `trimC 2`, `move 2 3`: parse the input, the rows of `w` go to stack `3`;
2. `osv_init`: read `m` (unary, stack `9`) and `D` (bits, stack `11`), halt `false` if there
   are fewer than two rows; if `m = 0` put the code of the task rows on stack `9` instead (the
   unary `m'`); `B := m'`;
3. `osv_oL`: the main loop (`Pnp/Karp/OpenShopVerC.lean`).

`osv_exec_ver`: the program halts with `osv_res (dec z).1 (dec z).2` within
`osv_Tver |z| ≤ tb 14 |z|` steps.
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.JobSeq

/-! ## The main loop -/

theorem osv_hc_cons_len (S E : Str) (Hl : List (Str × Str)) :
    (osv_hc ((S, E) :: Hl)).length = 2 * S.length + 2 * E.length + 4 + (osv_hc Hl).length :=
  osv_length_hc (S, E) Hl

theorem osv_ex_oL (Nb : ℕ) : ∀ (rows : List (List SatSym)) (Hl : List (Str × Str)) (s : osv_S),
    osv_OI s → s.Q = enc rows → s.H = osv_hc Hl → (∀ r ∈ rows, sep ∉ r) →
    (osv_hc Hl).length + 4 * s.R.length + 3 * (enc rows).length ≤ Nb → s.MM.length ≤ Nb →
    s.D.length ≤ Nb → s.P.length + s.B.length ≤ s.MM.length →
    ExecLe osv_oL s.st (.halt (osv_go s.D s.MM Hl s.P s.B rows s.R))
      ((rows.length + 1) * (osv_O Nb + 2))
  | [], Hl, s, _, hQ, _, _, _, _, _, _ =>
    (ExecLe.loop_halt (jsv_ex_pk_nil (by simpa [enc] using hQ) (ExecLe.halt true _))).cast
      (by simp [osv_go]) (by simp)
  | r :: rows, Hl, s, hi, hQ, hH, hsep, hb, hMM, hD, hPB => by
    have hr : sep ∉ r := hsep r (by simp)
    have hB := osv_ex_oB s hi Nb r rows hQ hr Hl hH hb hMM hD (by omega)
    have hne : s.st 3 ≠ [] := by rw [osv_st3, hQ, enc_cons]; simp
    have hB' := jsv_ex_pk_cons (e := .halt true) hne hB
    have hsl := seg_length s.R
    have hel := osv_length_enc_cons r rows
    have hEl := osv_E_length (seg s.R).1.reverse r
    have hhl := osv_hc_cons_len (seg s.R).1.reverse (osv_E (seg s.R).1.reverse r) Hl
    simp only [List.length_reverse] at hEl hhl
    have ih := osv_ex_oL Nb rows (((seg s.R).1.reverse, osv_E (seg s.R).1.reverse r) :: Hl)
      {s with
        R := (seg s.R).2, Q := enc rows,
        H := osv_hc (((seg s.R).1.reverse, osv_E (seg s.R).1.reverse r) :: Hl),
        P := if s.B.tail = [] then [] else true :: s.P,
        B := if s.B.tail = [] then s.MM else s.B.tail}
      (by obtain ⟨⟩ := hi; constructor <;> assumption) rfl rfl
      (fun r' h' => hsep r' (by simp [h'])) (by simp only; omega) hMM hD
      (by
        simp only
        split_ifs with h
        · simp
        · have : s.B ≠ [] := fun e => h (by simp [e])
          have : s.B.tail.length + 1 = s.B.length := by
            obtain ⟨b, B', e⟩ := List.exists_cons_of_ne_nil this; rw [e]; simp
          simp only [List.length_cons]; omega)
    simp only at ih
    refine (osv_loop_okH hB' (fun _ => ih)).cast (by rw [osv_go]) ?_
    simp only [List.length_cons]
    rw [show (rows.length + 1 + 1) * (osv_O Nb + 2) = (rows.length + 1) * (osv_O Nb + 2) +
      (osv_O Nb + 2) by ring]
    omega

/-! ## Initialization -/

/-- The stacks after parsing (`R`: certificate, `Q`: the code of the rows). -/
abbrev osv_s0 (y Q : Str) : osv_S :=
  ⟨y, [], [], Q, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

/-- Read `m` (stack `9`) and `D` (stack `11`), compute `m'` and `B := m'`. -/
def osv_init : Cmd := .seq (jsv_pk 3 (jsv_rdL 3 9) (.halt false))
  (.seq (jsv_pk 3 (jsv_rdL 3 10) (.halt false)) (.seq (move 10 11)
    (.seq (jsv_pk 9 .skip (copyVia 3 9 10)) (copyVia 9 13 10))))

/-- The verifier. -/
def osv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq osv_init osv_oL)))

theorem osv_ex_init (y : Str) (mr dr : List SatSym) (J : List (List SatSym)) (hmr : sep ∉ mr)
    (hdr : sep ∉ dr) :
    ExecLe osv_init (osv_s0 y (enc (mr :: dr :: J))).st
      (.norm {osv_s0 y (enc J) with
        MM := osv_MM mr J, D := sv_bits dr, B := osv_MM mr J}.st)
      (3 * mr.length + 3 * dr.length + 2 * dr.length + 5 * (enc J).length +
        5 * (osv_MM mr J).length + 30) := by
  have h1 := jsv_ex_rdL (k := 3) (d := 9) (by decide) (enc (dr :: J)) mr
    (osv_s0 y (enc (mr :: dr :: J))).st hmr (by simp [enc_cons])
  simp only [osv_u3, osv_u9, osv_st9, List.append_nil] at h1
  have hP1 := jsv_ex_pk_cons (k := 3) (e := .halt false) (by simp [enc_cons]) h1
  have h2 := jsv_ex_rdL (k := 3) (d := 10) (by decide) (enc J) dr
    {osv_s0 y (enc (dr :: J)) with MM := (sv_bits mr).reverse}.st hdr (by simp [enc_cons])
  simp only [osv_u3, osv_u10, osv_st10, List.append_nil] at h2
  have hP2 := jsv_ex_pk_cons (k := 3) (e := .halt false) (by simp [enc_cons]) h2
  have h3 := exec_move (a := 10) (b := 11) (by decide) _
    {osv_s0 y (enc J) with MM := (sv_bits mr).reverse, T := (sv_bits dr).reverse}.st rfl
  simp only [osv_u10, osv_u11, osv_st10, osv_st11, List.reverse_reverse, List.append_nil] at h3
  have h4 : ExecLe (jsv_pk 9 .skip (copyVia 3 9 10))
      {osv_s0 y (enc J) with MM := (sv_bits mr).reverse, D := sv_bits dr}.st
      (.norm {osv_s0 y (enc J) with MM := osv_MM mr J, D := sv_bits dr}.st)
      (5 * (enc J).length + 6) := by
    by_cases hm : mr = []
    · have := hv_ex_copy (a := 3) (b := 9) (by decide) (by decide) (by decide)
        {osv_s0 y (enc J) with MM := (sv_bits mr).reverse, D := sv_bits dr}.st (by simp)
      simp only [osv_st3, osv_st9, osv_u9] at this
      refine (jsv_ex_pk_nil (by simp [hm, sv_bits]) this).cast ?_ (by osv_le)
      simp [osv_MM, hm, sv_bits]
    · refine (jsv_ex_pk_cons (by simp [hm, sv_bits]) (ExecLe.skip _)).cast ?_ (by omega)
      simp [osv_MM, hm]
  have h5 := hv_ex_copy (a := 9) (b := 13) (by decide) (by decide) (by decide)
    {osv_s0 y (enc J) with MM := osv_MM mr J, D := sv_bits dr}.st (by simp)
  simp only [osv_st9, osv_st13, osv_u13, List.append_nil] at h5
  refine (hP1.seq_norm (hP2.seq_norm ((ExecLe.of h3).seq_norm (h4.seq_norm h5)))).cast rfl ?_
  simp only [sv_bits, List.length_reverse, List.length_map]
  omega

/-! ## The whole verifier -/

/-- Time bound of the verifier. -/
def osv_Tver (L : ℕ) : ℕ := 2000 * (L + 2) ^ 3

theorem osv_bound (L W t a b e M n y : ℕ) (hW : 2 * W + y ≤ L) (ht : t ≤ W) (ha : a ≤ W)
    (hb : b ≤ W) (he : e ≤ 2 * t) (hM : M ≤ 2 * W) (hn : n ≤ L) :
    3 * L + 4 + (4 * W + 6 + (2 * (2 * t) + 2 + (3 * a + 3 * b + 2 * b + 5 * e + 5 * M + 30 +
      (n + 1) * (osv_O (4 * L + 4) + 2)))) ≤ osv_Tver L := by
  set m := L + 2 with hm
  have h2 : 2 ≤ m := by omega
  have hO : osv_O (4 * L + 4) + 2 ≤ 1300 * m ^ 2 := by
    unfold osv_O
    have e1 : 4 * L + 4 + 1 ≤ 4 * m := by omega
    have e2 : 60 * (4 * L + 4) + 62 ≤ 240 * m := by omega
    have e3 := Nat.mul_le_mul e1 e2
    nlinarith
  have hnO : (n + 1) * (osv_O (4 * L + 4) + 2) ≤ m * (1300 * m ^ 2) :=
    Nat.mul_le_mul (by omega) hO
  have hm3 : 100 * m ≤ 100 * m ^ 3 := by
    have : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    omega
  unfold osv_Tver
  rw [← hm]
  nlinarith

theorem osv_exec_ver (z : Str) :
    ExecLe osv_ver (init [z]).stk (.halt (osv_res (dec z).1 (dec z).2)) (osv_Tver z.length) := by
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
      (osv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 22
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, osv_S.st]
    · rw [osv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c (osv_s0 y (enc (clauses w))).st r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have hsep := sep_not_mem_clauses w
  have hc3 : 100 * (z.length + 2) ≤ osv_Tver z.length := by
    have : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    unfold osv_Tver; omega
  unfold osv_res osv_ver
  rcases hcw : clauses w with _ | ⟨mr, _ | ⟨dr, J⟩⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq osv_init osv_oL) (osv_s0 y (enc [])).st (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.seq_halt (jsv_ex_pk_nil (by simp [enc]) (ExecLe.halt false _)))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [htl]; omega
  · rw [hcw] at hpre hsep hsum
    have h1 := jsv_ex_rdL (k := 3) (d := 9) (by decide) (enc []) mr
      (osv_s0 y (enc [mr])).st (hsep mr (by simp)) (by simp [enc_cons])
    simp only [osv_u3, osv_u9, osv_st9, List.append_nil] at h1
    have hP1 := jsv_ex_pk_cons (k := 3) (e := .halt false) (by simp [enc_cons]) h1
    have hf : ExecLe (.seq osv_init osv_oL) (osv_s0 y (enc [mr])).st (.halt false)
        (3 * mr.length + 10) :=
      (ExecLe.seq_halt (hP1.seq_norm (ExecLe.seq_halt (jsv_ex_pk_nil (by simp [enc])
        (ExecLe.halt false _))))).cast rfl (by omega)
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hsum
    simp only [htl]; omega
  · rw [hcw] at hpre hsep hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hen : (enc J).length = 2 * ((J.map List.length).sum + J.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    have hMMl : (osv_MM mr J).length ≤ 2 * w.length := by
      unfold osv_MM; split_ifs
      · omega
      · simp [sv_bits]; omega
    have hI := osv_ex_init y mr dr J (hsep mr (by simp)) (hsep dr (by simp))
    have hO := osv_ex_oL (4 * z.length + 4) J []
      {osv_s0 y (enc J) with MM := osv_MM mr J, D := sv_bits dr, B := osv_MM mr J}
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (fun r hr => hsep r (by simp [hr])) (by simp [osv_hc]; omega) (by simp; omega)
      (by simp [sv_bits]; omega) (by simp)
    simp only at hO
    refine (hpre _ _ _ (hI.seq_norm hO)).cast rfl ?_
    simp only [htl]
    exact osv_bound z.length w.length (trunc w).length mr.length dr.length (enc J).length
      (osv_MM mr J).length J.length y.length (by omega) hw (by omega) (by omega) (by omega)
      (by omega) (by omega)

theorem osv_Tver_le (n : ℕ) : osv_Tver n ≤ tb 14 n := by
  unfold osv_Tver tb
  have h11 : 2 ^ 11 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have e : (n + 2) ^ 14 = (n + 2) ^ 11 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 2000 ≤ (n + 2) ^ 11 := le_trans (by norm_num) h11
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.OpenShop
