import Pnp.Karp.MinEqDiVerB
import Pnp.Karp.LongestVerA

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP: the whole verifier program

For the rows `kr :: M` of the instance (`m = |M|`, `l` the symbols of the rows of `M` with their
separators) and the certificate `y`, the verifier `mdv_ver`

1. parses (`phaseA`, `trimC 2`, `move 2 1`), strips `kr` (no row: reject) into the unary `K`,
   counts `m`, keeps a copy of the code of `M` on stack `23`;
2. builds the matrix of `B` from `M` and the first `|l|` bits of `y` (`mdv_bld`), puts its code
   on stack `1`, checks that `B` has at most `|kr|` `pos` entries;
3. runs the outer loop `mdv_outL` (`Pnp/Karp/MinEqDiVerB.lean`) on the rest of `y`.

`mdv_exec_ver`: the program halts with `mdv_res (dec z).1 (dec z).2` within `mdv_Tver |z|` steps.
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-- The rows of `B` for the rows `M` and the certificate bits `R`. -/
def mdv_rowsB : List (List SatSym) → Str → List (List SatSym)
  | [], _ => []
  | r :: M, R => mdv_bl r R :: mdv_rowsB M (R.drop (r.length + 1))

theorem mdv_bl_append : ∀ (a b : List SatSym) (R : Str),
    mdv_bl (a ++ b) R = mdv_bl a R ++ mdv_bl b (R.drop a.length)
  | [], b, R => rfl
  | x :: a, b, R => by
    simp only [List.cons_append, mdv_bl, mdv_bl_append a b R.tail, List.length_cons,
      List.drop_tail]

theorem mdv_bl_rows : ∀ (M : List (List SatSym)) (R : Str),
    mdv_bl (M.flatMap (· ++ [sep])) R = (mdv_rowsB M R).flatMap (· ++ [sep])
  | [], R => rfl
  | r :: M, R => by
    rw [List.flatMap_cons, mdv_bl_append, mdv_bl_append, mdv_rowsB, List.flatMap_cons,
      List.length_append, mdv_bl_rows M]
    simp [mdv_bl, mdv_bsym]

theorem mdv_bsym_ne (x : SatSym) (b : Bool) (hx : x ≠ sep) : sep ≠ mdv_bsym x b := by
  cases x <;> cases b <;> simp_all [mdv_bsym]

theorem mdv_bl_sep : ∀ (r : List SatSym) (R : Str), sep ∉ r → sep ∉ mdv_bl r R
  | [], _, _ => by simp [mdv_bl]
  | x :: r, R, h => by
    simp only [mdv_bl, List.mem_cons, not_or]
    exact ⟨mdv_bsym_ne x _ (fun e => h (by simp [e])),
      mdv_bl_sep r R.tail (fun e => h (List.mem_cons_of_mem _ e))⟩

theorem mdv_rowsB_sep : ∀ (M : List (List SatSym)) (R : Str), (∀ r ∈ M, sep ∉ r) →
    ∀ r ∈ mdv_rowsB M R, sep ∉ r
  | [], _, _ => by simp [mdv_rowsB]
  | r :: M, R, h => by
    simp only [mdv_rowsB, List.mem_cons, forall_eq_or_imp]
    exact ⟨mdv_bl_sep r R (h r (by simp)),
      mdv_rowsB_sep M _ (fun r' hr' => h r' (by simp [hr']))⟩

theorem mdv_rowsB_len : ∀ (M : List (List SatSym)) (R : Str),
    (mdv_rowsB M R).length = M.length ∧
      ((mdv_rowsB M R).map List.length).sum = (M.map List.length).sum
  | [], _ => ⟨rfl, rfl⟩
  | r :: M, R => by
    obtain ⟨h1, h2⟩ := mdv_rowsB_len M (R.drop (r.length + 1))
    simp [mdv_rowsB, h1, h2, mdv_length_bl]

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def mdv_resR : List (List SatSym) → Str → Bool
  | [], _ => false
  | kr :: M, y =>
    decide ((mdv_bl (M.flatMap (· ++ [sep])) y).count pos ≤ kr.length) &&
      mdv_oF (mdv_rowsB M y) M.length (M.flatMap (· ++ [sep])) 0 0 M.length
        (y.drop (M.flatMap (· ++ [sep])).length)

/-- The answer of the verifier on `(w, y)`. -/
def mdv_res (w : List SatSym) (y : Str) : Bool := mdv_resR (clauses w) y

def mdv_pre : Cmd :=
  .seq lcv_strip (.seq (hv_mvo 2 11) (.seq (copyVia 1 3 10) (.seq hv_cntL
    (.seq (copyVia 1 23 10) (.seq mdv_bld (.seq (move 3 1) (.seq lcv_kL (.seq (drain 11)
      (.seq (copyVia 4 19 10) (copyVia 4 22 10))))))))))

def mdv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq mdv_pre mdv_outL)))

theorem mdv_lift {c : Cmd} (hc : siv_ok 19 c = true) {s : siv_S} {t : hv_HS} {T : ℕ}
    (h : ExecLe c s.b.st (.norm t.st) T) : ExecLe c s.st (.norm {s with b := t}.st) T :=
  siv_lift hc h

/-- Cost of the run on `kr :: M`. -/
def mdv_Trun (Lm Ly k m Ts : ℕ) : ℕ :=
  30 * Lm + 20 * k + 20 * m + 60 +
    (Lm + 1) * (2 * Ly + (hv_Tb m Lm Ts + 2) + 80 * Lm + 100) + Ly * (hv_Tb m Lm Ts + 2)

theorem mdv_ex_run (kr : List SatSym) (M : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ kr :: M, sep ∉ r) :
    ExecLe (.seq mdv_pre mdv_outL) (siv_s0 y (enc (kr :: M))).st
      (.halt (mdv_resR (kr :: M) y))
      (mdv_Trun (enc M).length y.length kr.length M.length
        (hv_Tsc M.length (mdv_rowsB M y))) := by
  have hkr : sep ∉ kr := hsep kr (by simp)
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set l := M.flatMap (· ++ [sep]) with hl
  set m := M.length
  set k := kr.length
  set B := mdv_rowsB M y
  set cnt := (mdv_bl l y).count pos
  have hlen : (enc M).length = 2 * l.length := by simp only [enc, length_flatMap_ic, l]
  have hml : m ≤ l.length := by
    have := sum_length_le M; simp only [l]; omega
  have hcnt : cnt ≤ l.length := by
    have := List.count_le_length (a := pos) (l := mdv_bl l y); rw [mdv_length_bl] at this
    exact this
  -- 1. strip `kr`
  have h1 := mdv_lift (c := lcv_strip) (by decide) (s := siv_s0 y (enc (kr :: M)))
    (lcv_ex_strip kr (enc M) (hv_s0 y (enc (kr :: M))) hkr (lcv_enc_cons kr M))
  set s1 : siv_S := ⟨⟨y, enc M, List.replicate k true, [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, [], [], [], [], []⟩
  have h1' : ExecLe lcv_strip (siv_s0 y (enc (kr :: M))).st (.norm s1.st) (3 * k + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  -- 2. `K := 1^k`
  have h2 := hv_ex_mvo (a := 2) (b := 11) (by decide) (by decide) (by decide) s1.b.st rfl
  simp only [hv_st2, hv_st11, hv_u2, hv_u11] at h2
  have h2' := mdv_lift (c := hv_mvo 2 11) (by decide) (s := s1) h2
  set s2 : siv_S := ⟨⟨y, enc M, [], [], [], [], [], [], [], [], [], List.replicate k true, [], [],
    [], [], [], [], []⟩, [], [], [], [], []⟩
  have h2'' : ExecLe (hv_mvo 2 11) s1.st (.norm s2.st) (4 * k + 4) :=
    h2'.cast (by simp [s1, s2]) (by simp [s1])
  -- 3. count the rows
  have h3 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s2.st rfl
  simp only [siv_st1, siv_st3, siv_u3] at h3
  set s3 : siv_S := ⟨⟨y, enc M, [], enc M, [], [], [], [], [], [], [], List.replicate k true, [],
    [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h3' : ExecLe (copyVia 1 3 10) s2.st (.norm s3.st) (5 * (enc M).length + 4) :=
    h3.cast (by simp [s2, s3]) (by simp [s2])
  have h4 := hv_ex_cntL l s3.b (by simp [s3, enc, l])
  rw [hv_count_sep M hsM] at h4
  have h4' := mdv_lift (c := hv_cntL) (by decide) (s := s3) h4
  set s4 : siv_S := ⟨⟨y, enc M, [], [], List.replicate m true, [], [], [], [], [], [],
    List.replicate k true, [], [], [], [], [], [], []⟩, [], [], [], [], []⟩
  have h4'' : ExecLe hv_cntL s3.st (.norm s4.st) (3 * l.length + 2) :=
    h4'.cast (by simp [s3, s4]; rfl) le_rfl
  -- 4. a copy of the code of `M` on stack `23`
  have h5 := hv_ex_copy (a := 1) (b := 23) (by decide) (by decide) (by decide) s4.st rfl
  simp only [siv_st1, siv_st23, siv_u23] at h5
  set s5 : siv_S := ⟨⟨y, enc M, [], [], List.replicate m true, [], [], [], [], [], [],
    List.replicate k true, [], [], [], [], [], [], []⟩, [], [], [], [], enc M⟩
  have h5' : ExecLe (copyVia 1 23 10) s4.st (.norm s5.st) (5 * (enc M).length + 4) :=
    h5.cast (by simp [s4, s5]) (by simp [s4])
  -- 5. build `B`
  have h6 := mdv_ex_bld l s5.b (by simp [s5, enc, l])
  have h6' := mdv_lift (c := mdv_bld) (by decide) (s := s5) h6
  set s6 : siv_S := ⟨⟨y.drop l.length, [], List.replicate cnt true,
    ((mdv_bl l y).flatMap ic).reverse, List.replicate m true, [], [], [], [], [], [],
    List.replicate k true, [], [], [], [], [], [], []⟩, [], [], [], [], enc M⟩
  have h6'' : ExecLe mdv_bld s5.st (.norm s6.st) (6 * l.length + 2) :=
    h6'.cast (by simp [s5, s6, cnt]) le_rfl
  have h7 := exec_move (a := 3) (b := 1) (by decide) _ s6.st rfl
  simp only [siv_st3, siv_st1, siv_u3, siv_u1] at h7
  set s7 : siv_S := ⟨⟨y.drop l.length, enc B, List.replicate cnt true, [], List.replicate m true,
    [], [], [], [], [], [], List.replicate k true, [], [], [], [], [], [], []⟩, [], [], [], [],
    enc M⟩
  have h7' : ExecLe (move 3 1) s6.st (.norm s7.st) (4 * l.length + 2) :=
    (ExecLe.of h7).cast (by simp [s6, s7, enc, B, mdv_bl_rows, l])
      (by simp only [s6, List.length_reverse, length_flatMap_ic, mdv_length_bl]; omega)
  -- 6. the count check
  have h8 := lcv_ex_kL cnt k s7.b rfl rfl
  have hsB : ∀ r ∈ B, sep ∉ r := mdv_rowsB_sep M y hsM
  obtain ⟨hBl, hBs⟩ := mdv_rowsB_len M y
  set Ts := hv_Tsc m B
  set W := hv_Tb m (enc B).length Ts + 2
  have hencB : (enc B).length = (enc M).length := by
    rw [siv_length_enc, siv_length_enc, hBl, hBs]
  by_cases hk : cnt ≤ k
  swap
  · rw [if_neg hk] at h8
    have h8' := siv_lift (c := lcv_kL) (by decide) (s := s7) h8
    simp only [siv_glR_halt] at h8'
    refine (ExecLe.seq_halt (h1'.seq_norm (h2''.seq_norm (h3'.seq_norm (h4''.seq_norm
      (h5'.seq_norm (h6''.seq_norm (h7'.seq_norm (ExecLe.seq_halt h8'))))))))).cast ?_ ?_
    · simp only [mdv_resR, ← hl]
      rw [decide_eq_false (show ¬ (mdv_bl l y).count pos ≤ kr.length from hk), Bool.false_and]
    · unfold mdv_Trun; nlinarith
  rw [if_pos hk] at h8
  have h8' := mdv_lift (c := lcv_kL) (by decide) (s := s7) h8
  have h9 := hv_ex_drain 11 {s7 with b := {s7.b with P := [], K := List.replicate (k - cnt) true}}.st
  simp only [siv_st11] at h9
  rw [siv_u_lo _ _ (by decide), hv_u11] at h9
  set s9 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩, [], [], [], [], enc M⟩
  have h9' : ExecLe (drain 11) {s7 with b := {s7.b with P := [], K := List.replicate (k - cnt) true}}.st
      (.norm s9.st) (2 * (k - cnt) + 2) := h9.cast (by simp [s7, s9]; rfl) (by simp)
  have h10 := hv_ex_copy (a := 4) (b := 19) (by decide) (by decide) (by decide) s9.st rfl
  simp only [siv_st4, siv_st19, siv_u19] at h10
  set s10 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩, List.replicate m true, [], [], [], enc M⟩
  have h10' : ExecLe (copyVia 4 19 10) s9.st (.norm s10.st) (5 * m + 4) :=
    h10.cast (by simp [s9, s10]) (by simp [s9])
  have h11 := hv_ex_copy (a := 4) (b := 22) (by decide) (by decide) (by decide) s10.st rfl
  simp only [siv_st4, siv_st22, siv_u22] at h11
  set s11 : siv_S := ⟨⟨y.drop l.length, enc B, [], [], List.replicate m true,
    [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩, List.replicate m true, [], [],
    List.replicate m true, enc M⟩
  have h11' : ExecLe (copyVia 4 22 10) s10.st (.norm s11.st) (5 * m + 4) :=
    h11.cast (by simp [s10, s11]) (by simp [s10])
  -- 7. the outer loop
  have hi : mdv_OI B m s11 := ⟨by constructor <;> simp [s11], rfl, rfl, rfl⟩
  have hRl : (y.drop l.length).length ≤ y.length := by simp
  have h12 := mdv_ex_outL B m hsB W (2 * y.length + W + 80 * (enc M).length + 100) y.length
    (enc M).length rfl (by omega) le_rfl l 0 0 m s11 hi rfl rfl rfl
    (by simp [s11, enc, l]) (by omega) (by omega) le_rfl hRl
  refine (ExecLe.seq_norm (h1'.seq_norm (h2''.seq_norm (h3'.seq_norm (h4''.seq_norm
    (h5'.seq_norm (h6''.seq_norm (h7'.seq_norm (h8'.seq_norm (h9'.seq_norm
      (h10'.seq_norm h11')))))))))) h12).cast ?_ ?_
  · simp only [mdv_resR, ← hl]
    rw [decide_eq_true (show (mdv_bl l y).count pos ≤ kr.length from hk), Bool.true_and]
  · have hW' : hv_Tb m (enc M).length Ts + 2 = W := by rw [← hencB]
    have hm1 := Nat.mul_le_mul_right (2 * y.length + W + 80 * (enc M).length + 100)
      (show l.length + 1 ≤ (enc M).length + 1 by omega)
    have hm2 := Nat.mul_le_mul_right W hRl
    unfold mdv_Trun
    rw [hW']
    simp only [s11] at hm1 hm2 ⊢
    omega

theorem mdv_ex_run_nil (y : Str) :
    ExecLe (.seq mdv_pre mdv_outL) (siv_s0 y (enc [])).st (.halt (mdv_resR [] y)) 2 := by
  have h := siv_lift (c := lcv_strip) (by decide) (s := siv_s0 y (enc []))
    (lcv_ex_strip_nil (hv_s0 y (enc [])) rfl)
  exact (ExecLe.seq_halt (ExecLe.seq_halt h)).cast rfl le_rfl

/-- Time bound of the verifier. -/
def mdv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 3

theorem mdv_bound (L Lm Ly k m Ts : ℕ) (hm : Lm ≤ 2 * L) (hy : Ly ≤ L) (hk : k ≤ L) (hn : m ≤ L)
    (hT : Ts ≤ 7 * (L * L) + 32 * L + 8) : mdv_Trun Lm Ly k m Ts + 20 * L + 20 ≤ mdv_Tver L := by
  have hW : hv_Tb m Lm Ts + 2 ≤ 14 * (L * L) + 164 * L + 98 := by unfold hv_Tb; omega
  have hC : 2 * Ly + (hv_Tb m Lm Ts + 2) + 80 * Lm + 100 ≤ 14 * (L * L) + 326 * L + 198 := by
    omega
  have h1 := Nat.mul_le_mul (show Lm + 1 ≤ 2 * L + 1 by omega) hC
  have h2 := Nat.mul_le_mul hy hW
  unfold mdv_Trun mdv_Tver
  have e : (L + 2) ^ 3 = (L + 2) * (L + 2) * (L + 2) := by ring
  rw [e]
  nlinarith [Nat.zero_le L, Nat.mul_le_mul (Nat.zero_le L) (Nat.zero_le L)]

theorem mdv_exec_ver (z : Str) :
    ExecLe mdv_ver (init [z]).stk (.halt (mdv_res (dec z).1 (dec z).2)) (mdv_Tver z.length) := by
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
  have hcl := length_clauses_le w
  unfold mdv_res
  rcases hc : clauses w with _ | ⟨kr, M⟩
  · rw [hc] at hM
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (mdv_ex_run_nil y)))).cast rfl ?_
    rw [htl]
    unfold mdv_Tver
    have : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  rw [hc] at hM hen hcl
  have hsep := sep_not_mem_clauses w
  rw [hc] at hsep
  have hR := mdv_ex_run kr M y hsep
  have hLm : (enc M).length ≤ 2 * z.length := by
    have := siv_length_enc_cons kr M; omega
  have hk : 2 * kr.length ≤ (enc (kr :: M)).length := by
    rw [siv_length_enc_cons]; omega
  obtain ⟨hBl, hBs⟩ := mdv_rowsB_len M y
  have hsum := siv_length_enc M
  have hsum' := siv_length_enc (kr :: M)
  have hTs : hv_Tsc M.length (mdv_rowsB M y) ≤ 7 * (z.length * z.length) + 32 * z.length + 8 := by
    rw [hv_Tsc_eq, hBl, hBs]
    have hm : M.length ≤ z.length := by simp at hcl; omega
    have := Nat.mul_le_mul hm (show 7 * M.length + 20 ≤ 7 * z.length + 20 by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum'
    nlinarith
  have hb := mdv_bound z.length (enc M).length y.length kr.length M.length
    (hv_Tsc M.length (mdv_rowsB M y)) hLm (by omega) (by omega) (by simp at hcl; omega) hTs
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  omega

theorem mdv_Tver_le (n : ℕ) : mdv_Tver n ≤ tb 13 n := by
  unfold mdv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 13 = (n + 2) ^ 10 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.MinEqDi
