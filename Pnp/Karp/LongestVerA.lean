import Pnp.Karp.Longest
import Pnp.Karp.HamVer

/-!
# LONGEST CIRCUIT ∈ NP: the verifier program

The verifier `lcv_ver` adapts the HAMILTONIAN CYCLE verifier `hv_ver` (`Pnp/Karp/HamVer.lean`).
For an instance with rows `kr :: M` (`K = |kr|`, `m = |M|` vertices) and a certificate
`y = true^L ++ false :: y'`:

1. parse; strip the first row `kr` off the code of the rows, counting `K` (`lcv_strip`); count
   the remaining rows `m` (`hv_cntL`);
2. read the unary `L` from the certificate (`lcv_rdL`); check `3 ≤ L` (`lcv_chk3`) and `K ≤ L`
   (`lcv_kle`);
3. run the main loop of `hv_ver` on the rows `M` with blocks of `m` bits of `y'`, `L - 1`
   ordinary iterations and the wrap-around edge to the first block.
-/

namespace Pnp.Karp.Longest

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Stripping the first row -/

def lcv_strip : Cmd :=
  .loop (.pop 1 (.halt false) (.pop 1 (.halt false) .brk (.push 2 true))
    (.pop 1 (.halt false) (.push 2 true) (.push 2 true)))

theorem lcv_ex_strip_nil (s : hv_HS) (h : s.M = []) : ExecLe lcv_strip s.st (.halt false) 2 :=
  ExecLe.loop_halt (ExecLe.pop_nil (by simpa) (ExecLe.halt false _))

theorem lcv_ex_strip : ∀ (kr : List SatSym) (rest : Str) (s : hv_HS), sep ∉ kr →
    s.M = (kr ++ [sep]).flatMap ic ++ rest →
    ExecLe lcv_strip s.st
      (.norm {s with M := rest, P := List.replicate kr.length true ++ s.P}.st) (3 * kr.length + 3)
  | [], rest, s, _, h =>
    (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: rest) (by simp [h, ic])
      (ExecLe.pop_cons (b := false) (s := rest) (by simp) (ExecLe.brk _)))).cast
      (by simp) (by omega)
  | x :: kr, rest, s, hk, h => by
    have hx : x ≠ sep := fun e => hk (by simp [e])
    have ih := lcv_ex_strip kr rest
      {s with M := (kr ++ [sep]).flatMap ic ++ rest, P := true :: s.P}
      (fun e => hk (by simp [e])) rfl
    cases x with
    | sep => exact absurd rfl hx
    | zero =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false)
        (s := true :: ((kr ++ [sep]).flatMap ic ++ rest)) (by simp [h, ic])
        (ExecLe.pop_cons (b := true) (s := (kr ++ [sep]).flatMap ic ++ rest) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast ?_ (by simp; omega)
      simp [List.replicate_succ']
    | pos =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true)
        (s := false :: ((kr ++ [sep]).flatMap ic ++ rest)) (by simp [h, ic])
        (ExecLe.pop_cons (b := false) (s := (kr ++ [sep]).flatMap ic ++ rest) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast ?_ (by simp; omega)
      simp [List.replicate_succ']
    | neg =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true)
        (s := true :: ((kr ++ [sep]).flatMap ic ++ rest)) (by simp [h, ic])
        (ExecLe.pop_cons (b := true) (s := (kr ++ [sep]).flatMap ic ++ rest) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast ?_ (by simp; omega)
      simp [List.replicate_succ']

/-! ## Reading the unary `L` -/

/-- The number of leading `true` bits. -/
def lcv_lead : Str → ℕ
  | true :: y => lcv_lead y + 1
  | _ => 0

/-- What follows the leading `true` bits and the next bit. -/
def lcv_rest : Str → Str
  | true :: y => lcv_rest y
  | false :: y => y
  | [] => []

theorem lcv_lead_le : ∀ y : Str, lcv_lead y ≤ y.length
  | [] => by simp [lcv_lead]
  | false :: y => by simp [lcv_lead]
  | true :: y => by simp [lcv_lead, lcv_lead_le y]

theorem lcv_rest_length : ∀ y : Str, (lcv_rest y).length ≤ y.length
  | [] => by simp [lcv_rest]
  | false :: y => by simp [lcv_rest]
  | true :: y => by
    simp only [lcv_rest, List.length_cons]; have := lcv_rest_length y; omega

def lcv_rdL : Cmd := .loop (.pop 0 .brk .brk (.push 5 true))

theorem lcv_ex_rdL : ∀ (y : Str) (s : hv_HS), s.R = y →
    ExecLe lcv_rdL s.st
      (.norm {s with R := lcv_rest y, I := List.replicate (lcv_lead y) true ++ s.I}.st)
      (2 * y.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa) (ExecLe.brk _))).cast
      (by cases s; simp_all [lcv_rest, lcv_lead]) (by omega)
  | false :: y, s, h => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := y) (by simpa)
      (ExecLe.brk _))).cast (by simp [lcv_rest, lcv_lead]) (by simp)
  | true :: y, s, h => by
    have ih := lcv_ex_rdL y {s with R := y, I := true :: s.I} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := y) (by simpa)
      ((ExecLe.push 5 true _).cast (by simp) le_rfl)) ih).cast ?_ (by simp; omega)
    simp [lcv_rest, lcv_lead, List.replicate_succ']

/-! ## The checks `3 ≤ L`, `K ≤ L` -/

def lcv_chk3 : Cmd := .seq (copyVia 5 11 10) (.seq hv_p3 (.seq hv_p3 (.seq hv_p3 (drain 11))))

theorem lcv_ex_chk3 (n : ℕ) (s : hv_HS) (hN : s.I = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) :
    ExecLe lcv_chk3 s.st (if 3 ≤ n then .norm s.st else .halt false) (7 * n + 20) := by
  have h1 := hv_ex_copy (a := 5) (b := 11) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st5, hv_st11, hv_u11, hK, List.append_nil] at h1
  set s1 : hv_HS := {s with K := s.I} with hs1
  have hl : s.I.length = n := by simp [hN]
  rcases n with _ | _ | _ | n
  · exact (h1.seq_norm (ExecLe.seq_halt (hv_ex_p3_nil s1 (by simp [s1, hN])))).cast (by simp)
      (by omega)
  · exact (h1.seq_norm ((hv_ex_p3_cons s1 [] (by simp [s1, hN])).seq_norm
      (ExecLe.seq_halt (hv_ex_p3_nil {s1 with K := []} rfl)))).cast (by simp) (by omega)
  · exact (h1.seq_norm ((hv_ex_p3_cons s1 [true] (by simp [s1, hN])).seq_norm
      ((hv_ex_p3_cons {s1 with K := [true]} [] rfl).seq_norm
        (ExecLe.seq_halt (hv_ex_p3_nil {s1 with K := []} rfl))))).cast
      (by simp) (by omega)
  · have e : s1.K = true :: true :: true :: List.replicate n true := by
      simp [s1, hN, List.replicate_succ]
    refine (h1.seq_norm ((hv_ex_p3_cons s1 _ e).seq_norm
      ((hv_ex_p3_cons _ _ rfl).seq_norm ((hv_ex_p3_cons _ _ rfl).seq_norm
        (hv_ex_drain 11 _))))).cast ?_ (by simp; omega)
    simp only [hv_u11, if_pos (show 3 ≤ n + 1 + 1 + 1 by omega)]
    congr 1; cases s; simp_all

def lcv_kL : Cmd := .loop (.pop 2 .brk hv_p3 hv_p3)

theorem lcv_ex_kL : ∀ (a b : ℕ) (s : hv_HS), s.P = List.replicate a true →
    s.K = List.replicate b true →
    ExecLe lcv_kL s.st (if a ≤ b then .norm {s with P := [], K := List.replicate (b - a) true}.st
      else .halt false) (3 * a + 3)
  | 0, b, s, hP, hK => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa) (ExecLe.brk _))).cast
      (by simp only [Nat.zero_le, if_true, Nat.sub_zero]; congr 1; cases s; simp_all) (by omega)
  | a + 1, 0, s, hP, hK => (ExecLe.loop_halt (ExecLe.pop_same (b := true)
      (s := List.replicate a true) (by simp [hP, List.replicate_succ])
      (by rw [hv_u2]; exact hv_ex_p3_nil _ (by simpa using hK)))).cast (by simp) (by omega)
  | a + 1, b + 1, s, hP, hK => by
    have ih := lcv_ex_kL a b {s with P := List.replicate a true, K := List.replicate b true}
      rfl rfl
    have hs := hv_ex_p3_cons {s with P := List.replicate a true} (List.replicate b true)
      (by simp [hK, List.replicate_succ])
    by_cases hab : a ≤ b
    · rw [if_pos hab] at ih
      refine (ExecLe.loop_norm (ExecLe.pop_same (b := true) (s := List.replicate a true)
        (by simp [hP, List.replicate_succ]) (by rw [hv_u2]; exact hs)) ih).cast ?_ (by omega)
      rw [if_pos (by omega)]; simp
    · rw [if_neg hab] at ih
      refine (ExecLe.loop_norm (ExecLe.pop_same (b := true) (s := List.replicate a true)
        (by simp [hP, List.replicate_succ]) (by rw [hv_u2]; exact hs)) ih).cast ?_ (by omega)
      rw [if_neg (by omega)]

def lcv_kle : Cmd := .seq (copyVia 5 11 10) (.seq lcv_kL (drain 11))

theorem lcv_ex_kle (a b : ℕ) (s : hv_HS) (hP : s.P = List.replicate a true)
    (hI : s.I = List.replicate b true) (hK : s.K = []) (hT : s.T = []) :
    ExecLe lcv_kle s.st (if a ≤ b then .norm {s with P := []}.st else .halt false)
      (5 * b + 3 * a + 2 * b + 12) := by
  have h1 := hv_ex_copy (a := 5) (b := 11) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st5, hv_st11, hv_u11, hK, List.append_nil] at h1
  have h2 := lcv_ex_kL a b {s with K := s.I} hP (by simpa using hI)
  by_cases hab : a ≤ b
  · rw [if_pos hab] at h2 ⊢
    have h3 := hv_ex_drain 11 {s with P := [], K := List.replicate (b - a) true}.st
    simp only [hv_u11, hv_st11] at h3
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by simp [hI]; omega)
    congr 1; cases s; simp_all
  · rw [if_neg hab] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by simp [hI]; omega)

/-! ## The whole verifier -/

def lcv_pre2 : Cmd :=
  .seq lcv_rdL (.seq lcv_chk3 (.seq lcv_kle (.seq (.pop 5 .skip .skip .skip) (.seq hv_initS
    (.seq hv_takeN (.seq (copyVia 7 8 10) (hv_mvo 7 6)))))))

def lcv_pre : Cmd := .seq lcv_strip (.seq (copyVia 1 3 10) (.seq hv_cntL lcv_pre2))

def lcv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq lcv_pre hv_mainL)))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def lcv_res : List (List SatSym) → Str → Bool
  | [], _ => false
  | kr :: M, y => decide (3 ≤ lcv_lead y) && decide (kr.length ≤ lcv_lead y) &&
      hv_mainF M M.length (hv_tk M.length (lcv_rest y)) (lcv_lead y - 1)
        ((lcv_rest y).drop M.length) (hv_tk M.length (lcv_rest y)) (List.replicate M.length false)

/-- The answer of the verifier on `(w, y)`. -/
def lcv_vres (w : List SatSym) (y : Str) : Bool := lcv_res (clauses w) y

theorem lcv_enc_cons (kr : List SatSym) (M : List (List SatSym)) :
    enc (kr :: M) = (kr ++ [sep]).flatMap ic ++ enc M := by
  simp [enc, List.flatMap_cons, List.flatMap_append]

theorem lcv_Tb_mono (kr : List SatSym) (M : List (List SatSym)) :
    hv_Tb M.length (enc M).length (hv_Tsc M.length M) ≤
      hv_Tb (kr :: M).length (enc (kr :: M)).length (hv_Tsc (kr :: M).length (kr :: M)) := by
  have he : (enc (kr :: M)).length = (enc M).length + 2 * (kr.length + 1) := by
    rw [lcv_enc_cons, List.length_append, length_flatMap_ic]; simp; ring
  simp only [hv_Tb, hv_Tsc_eq, he, List.length_cons, List.map_cons, List.sum_cons]
  nlinarith

theorem lcv_ex_run (rows : List (List SatSym)) (y : Str) (Lr : ℕ) (hy : y.length ≤ Lr)
    (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe (.seq lcv_pre hv_mainL) (hv_s0 y (enc rows)).st (.halt (lcv_res rows y))
      (20 * (enc rows).length + 30 * Lr + 40 * rows.length + 100 +
        Lr * (hv_Tb rows.length (enc rows).length (hv_Tsc rows.length rows) + 1)) := by
  rcases rows with _ | ⟨kr, M⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (lcv_ex_strip_nil _ (by simp [enc])))).cast rfl
      (by omega)
  have hkr : sep ∉ kr := hsep kr (by simp)
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  have he : (enc (kr :: M)).length = (enc M).length + 2 * (kr.length + 1) := by
    rw [lcv_enc_cons, List.length_append, length_flatMap_ic]; simp; ring
  have hlenM : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  have hflat := sum_length_le M
  have hTb := lcv_Tb_mono kr M
  have hLy := lcv_lead_le y
  have hRy := lcv_rest_length y
  set m := M.length with hm
  set L := lcv_lead y with hL
  set y' := lcv_rest y with hy'
  set k := kr.length with hk
  have h1 := lcv_ex_strip kr (enc M) (hv_s0 y (enc (kr :: M))) hkr (lcv_enc_cons kr M)
  simp only [List.append_nil] at h1
  set s1 : hv_HS := {hv_s0 y (enc (kr :: M)) with M := enc M, P := List.replicate k true}
  have h2 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s1.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s1] at h2
  have h3 := hv_ex_cntL (M.flatMap (· ++ [sep])) {s1 with Q := enc M} (by simp [enc])
  rw [hv_count_sep M hsM] at h3
  simp only [List.append_nil, s1] at h3
  set s3 : hv_HS := {s1 with Q := [], N := List.replicate m true}
  have h4 := lcv_ex_rdL y s3 rfl
  simp only [List.append_nil, s3, s1] at h4
  set s4 : hv_HS := {s3 with R := y', I := List.replicate L true}
  have h5 := lcv_ex_chk3 L s4 rfl rfl rfl
  have h6 := lcv_ex_kle k L s4 rfl rfl rfl rfl
  by_cases h3L : 3 ≤ L
  · rw [if_pos h3L] at h5
    by_cases hkL : k ≤ L
    · rw [if_pos hkL] at h6
      have h7 : ExecLe (.pop 5 .skip .skip .skip) {s4 with P := []}.st
          (.norm {s4 with P := [], I := List.replicate (L - 1) true}.st) 2 :=
        (hv_pop3 (ExecLe.skip _)).cast (by simp [s4]) le_rfl
      set s7 : hv_HS := {s4 with P := [], I := List.replicate (L - 1) true}
      have h8 := hv_ex_initS m s7 rfl rfl rfl
      simp only [List.append_nil, s7, s4, s3, s1] at h8
      set s8 : hv_HS := {s7 with S := List.replicate m false}
      have h9 := hv_ex_takeN m s8 rfl rfl rfl rfl
      set s9 : hv_HS := {s8 with R := y'.drop m, Y := hv_tk m y'}
      have h10 := hv_ex_copy (a := 7) (b := 8) (by decide) (by decide) (by decide) s9.st rfl
      simp only [hv_st7, hv_st8, hv_u8, List.append_nil, s9, s8, s7, s4, s3, s1] at h10
      set s10 : hv_HS := {s9 with Z := hv_tk m y'}
      have h11 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide) s10.st rfl
      simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil, s10, s9, s8, s7, s4, s3,
        s1] at h11
      set s11 : hv_HS := {s10 with Y := [], X := hv_tk m y'}
      have hi : hv_Inv M m s11 := by
        constructor <;> simp [s11, s10, s9, s8, s7, s4, s3, s1, hv_length_tk]
      have h12 := hv_ex_mainL M m Lr hsM (L - 1) s11 hi rfl
        (by simp [s11, s10, s9, s8, s7, s4, s3, s1]; omega)
        (by simp [s11, s10, s9, s8, s7, s4, s3, s1, hv_length_tk])
      rw [show L - 1 + 1 = L by omega] at h12
      have hmul := Nat.mul_le_mul (show L ≤ Lr by omega) (Nat.add_le_add_right hTb 1)
      refine (ExecLe.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
        (h6.seq_norm (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm h11)))))))))) h12).cast
        ?_ ?_
      · have hkL' : kr.length ≤ L := hkL
        simp [lcv_res, s11, s10, s9, s8, s7, s4, s3, s1, h3L, hkL', ← hL, ← hy', ← hm]
      · simp only [s11, s10, s9, s8, s7, s4, s3, s1, hv_length_tk, List.length_cons,
          List.length_replicate] at hmul ⊢
        omega
    · rw [if_neg hkL] at h6
      refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
        (ExecLe.seq_halt h6))))))).cast (by simp [lcv_res, hkL, ← hL, ← hk]) ?_
      simp only [List.length_cons]
      omega
  · rw [if_neg h3L] at h5
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm
      (ExecLe.seq_halt h5)))))).cast (by simp [lcv_res, h3L, ← hL]) ?_
    simp only [List.length_cons]
    omega

/-- Time bound of the verifier. -/
def lcv_Tver (L : ℕ) : ℕ := 250 * (L + 2) ^ 3

theorem lcv_bound (L n t S : ℕ) (hn : n ≤ L) (ht : t ≤ L) (hS : S ≤ L) :
    (3 * L + 4) + (4 * L + 6) + (2 * (2 * t) + 2) + (20 * (2 * t) + 30 * L + 40 * n + 100 +
      L * (80 * n + 10 * (2 * t) + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80 + 1)) ≤
    lcv_Tver L := by
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hX : 80 * n + 10 * (2 * t) + 2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 80 + 1 ≤
      14 * (L * L) + 164 * L + 97 := by nlinarith
  have hY := Nat.mul_le_mul (le_refl L) hX
  unfold lcv_Tver
  nlinarith

theorem lcv_exec_ver (z : Str) :
    ExecLe lcv_ver (init [z]).stk (.halt (lcv_vres (dec z).1 (dec z).2)) (lcv_Tver z.length) := by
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
      (hv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hR := lcv_ex_run (clauses w) y z.length (by omega) (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [hv_Tsc_eq]
  simp only [hv_Tb, htl, hen]
  have hb := lcv_bound z.length (clauses w).length (trunc w).length
    ((clauses w).map List.length).sum (by omega) (by omega) (by omega)
  omega

theorem lcv_Tver_le (n : ℕ) : lcv_Tver n ≤ tb 11 n := by
  unfold lcv_Tver tb
  have h8 : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 11 = (n + 2) ^ 8 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 250 ≤ (n + 2) ^ 8 := le_trans (by norm_num) h8
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.Longest
