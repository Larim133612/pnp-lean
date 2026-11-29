import Pnp.Karp.PCSProgD
import Pnp.Karp.UFVSProg
import Pnp.Karp.POKnapProg

/-!
# The PRECEDENCE CONSTRAINED SCHEDULING reduction program: CLIQUE ≤ₚ PCS

`pp_redCmd`, on the bit string `x` on stack `0`, prints `PCSI w` (`w = dec2 x`) on stack `0`, in
the layout `hv_HS` (as the POKNAP program `Pnp/Karp/POKnapProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`;
2. `pkp_hdL` counts `J = |kr|` into `P` (printing `zero ^ J sep`); the output stack is empty iff
   `clauses w = []`, and then `pcsNo` is printed; otherwise the output is cleared;
3. `pp_cmp`: count the rows (`N`, `n`) and `K := J - n`; if `K` is nonempty (`n < J`) print
   `pcsNo`, otherwise run `pp_mainA` (`Pnp/Karp/PCSProgD.lean`).

The printed word is `PCSI w` (`pp_PCSI`), so `clique_le_pcs_of` follows from
`FunBridge.computable_of_cmd_code` (time bound `tb 20`).
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

def pp_no : Cmd := dp_em pcsNo

def pp_cmp : Cmd := .seq hv_cntL (.seq (copyVia 2 11 10) (.seq (copyVia 4 9 10) (pp_subL 9 11)))

def pp_sel : Cmd := .pop 11 pp_mainA pp_no pp_no

def pp_rest : Cmd := .seq (drain 0) (.seq pp_cmp pp_sel)

def pp_main : Cmd := .seq (copyVia 1 3 10) (.seq pkp_hdL (.pop 0 pp_no pp_rest pp_rest))

/-- The time bound of `pp_main` in `W = |enc L| + 2`. -/
def pp_B (W : ℕ) : ℕ := 1000 * W ^ 4

theorem pp_TA_bd (L : List (List SatSym)) (n J W : ℕ) (hl : L.length = n + 1)
    (hW : (enc L).length + 2 = W) (hn : n + 2 ≤ W) :
    pp_TA L n J ≤ 640 * (W * (W * (W * W))) := by
  have hP := pkp_Pt_bd L n hl (by omega)
  rw [hW] at hP
  unfold pkp_Pt at hP
  unfold pp_TA pp_Ptr pp_Pt pp_Tp1 pp_Tp2
  generalize pkp_Pe L (n + 1) = P at hP ⊢
  have hnW : n + 1 ≤ W := by omega
  have hsq : (n + 1) * (n + 1) ≤ W * W := Nat.mul_le_mul hnW hnW
  have esq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
  have hf : n + n * n + (n + n * n) + 1 - J ≤ 2 * (W * W) := by omega
  generalize n + n * n + (n + n * n) + 1 - J = f at hf ⊢
  have hV : 2 * (n + n * n) + 2 ≤ 2 * (W * W) := by omega
  generalize 2 * (n + n * n) + 2 = V at hV ⊢
  have hW2 : 2 ≤ W := by omega
  have x1 : P + 40 * (n + 1) + 10 * f + 60 + 1 ≤ 220 * (W * W) + 1 := by omega
  have x2 := Nat.mul_le_mul (show n ≤ W by omega) x1
  have x3 : n * (P + 40 * (n + 1) + 10 * f + 60 + 1) + 14 * n + 40 + 1 ≤
      W * (220 * (W * W) + 1) + 14 * W + 41 := by omega
  have x4 := Nat.mul_le_mul (show n ≤ W by omega) x3
  have x5 := Nat.mul_le_mul hV hV
  have e4 : W * (W * (220 * (W * W) + 1) + 14 * W + 41) =
      220 * (W * (W * (W * W))) + 15 * (W * W) + 41 * W := by ring
  have e5 : 2 * (W * W) * (2 * (W * W)) = 4 * (W * (W * (W * W))) := by ring
  have w1 : 4 * (W * W) ≤ W * (W * (W * W)) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hW2 hW2) (le_refl (W * W))
    nlinarith
  have w2 : 2 * W ≤ W * W := Nat.mul_le_mul_right W hW2
  rw [e4] at x4
  rw [e5] at x5
  have hnn : n * n ≤ W * W := Nat.mul_le_mul (by omega) (by omega)
  generalize n * (n * (P + 40 * (n + 1) + 10 * f + 60 + 1) + 14 * n + 40 + 1) = a at x4 ⊢
  generalize V * V = b at x5 ⊢
  generalize W * (W * (W * W)) = c at x4 x5 w1 ⊢
  generalize W * W = d at *
  omega

theorem pp_rv_ne (X : List SatSym) (h : X ≠ []) : rv X ≠ [] := by
  intro e
  have := congrArg List.length e
  simp only [rv, List.length_reverse, length_flatMap_ic, List.length_nil] at this
  exact h (List.length_eq_zero_iff.1 (by omega))

theorem pp_ex_main_nil :
    ∃ s : hv_HS, ExecLe pp_main (hv_s0 [] (enc [])).st (.norm s.st) (pp_B 2) ∧
      s.R = rv (pp_out []) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc [])).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := pkp_ex_hdL_nil {hv_s0 [] (enc []) with Q := enc []} rfl
  have h3 := dp_ex_em pcsNo [] {hv_s0 [] (enc []) with Q := enc []} rfl
  have h3' : ExecLe (.pop 0 pp_no pp_rest pp_rest) {hv_s0 [] (enc []) with Q := enc []}.st
      (.norm {hv_s0 [] (enc []) with Q := enc [], R := rv ([] ++ pcsNo)}.st) (2 * 4 + 1 + 1) :=
    ExecLe.pop_nil rfl h3
  refine ⟨_, (h1.seq_norm (h2.seq_norm h3')).cast rfl ?_, ?_⟩
  · simp [pp_B, enc]
  · simp [pp_out]

theorem pp_ex_main (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe pp_main (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (pp_B ((enc (kr :: rows)).length + 2)) ∧ s.R = rv (pp_out (kr :: rows)) := by
  set rest := rows.flatMap (· ++ [sep])
  set n := rows.length
  set J := kr.length
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  set s0 := hv_s0 [] (enc (kr :: rows))
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h1' : ExecLe (copyVia 1 3 10) s0.st (.norm {s0 with Q := enc (kr :: rows)}.st)
      (5 * (enc (kr :: rows)).length + 4) := h1.cast (by simp [s0, hv_s0]) (by simp [s0])
  have h2 := pkp_ex_hdL kr rest {s0 with Q := enc (kr :: rows)} [] hkr hencL rfl
  set H1 := List.replicate J zero ++ [sep]
  set s2 : hv_HS := {s0 with Q := rest.flatMap ic, P := List.replicate J true, R := rv H1}
  have h2' : ExecLe pkp_hdL {s0 with Q := enc (kr :: rows)}.st (.norm s2.st) (7 * J + 6) :=
    h2.cast (by simp [s2, s0, hv_s0, H1] <;> rfl) le_rfl
  obtain ⟨b, R', hR'⟩ : ∃ b R', s2.R = b :: R' := by
    rcases h : s2.R with _ | ⟨b, R'⟩
    · exact absurd h (pp_rv_ne H1 (by simp [H1]))
    · exact ⟨b, R', rfl⟩
  have hRl : R'.length + 1 = 2 * (J + 1) := by
    have := congrArg List.length hR'
    simp only [s2, rv, List.length_reverse, length_flatMap_ic, H1, List.length_append,
      List.length_replicate, List.length_singleton, List.length_cons, List.length_nil] at this
    omega
  have h3 := hv_ex_drain 0 {s2 with R := R'}.st
  rw [hv_u0, hv_st0] at h3
  set s3 : hv_HS := {s2 with R := []}
  have h4 := hv_ex_cntL rest s3 rfl
  rw [hv_count_sep rows hrs] at h4
  set s4 : hv_HS := {s3 with Q := [], N := List.replicate n true}
  have h4' : ExecLe hv_cntL s3.st (.norm s4.st) (3 * rest.length + 2) :=
    h4.cast (by simp [s4, s3, s2, s0] <;> rfl) le_rfl
  have h5 := pp_ex_copyU (a := 2) (b := 11) (by decide) (by decide) (by decide) s4.st J 0
    rfl rfl rfl
  rw [hv_u11] at h5
  have h6 := pp_ex_copyU (a := 4) (b := 9) (by decide) (by decide) (by decide)
    {s4 with K := List.replicate (J + 0) true}.st n 0 rfl rfl rfl
  rw [hv_u9] at h6
  have h7 := pp_ex_subL (a := 9) (b := 11) (by decide) (n + 0) (J + 0)
    {s4 with K := List.replicate (J + 0) true, S := List.replicate (n + 0) true}.st rfl rfl
  rw [hv_u9, hv_u11] at h7
  set s7 : hv_HS := {s4 with K := List.replicate (J - n) true}
  have h7' : ExecLe (pp_subL 9 11)
      {s4 with K := List.replicate (J + 0) true, S := List.replicate (n + 0) true}.st
      (.norm s7.st) (3 * (n + 0) + 2) := h7.cast rfl le_rfl
  have hpre : ∀ (r : Res) (T : ℕ), ExecLe pp_sel s7.st r T →
      ExecLe pp_main s0.st r (5 * (enc (kr :: rows)).length + 12 * J + 3 * rest.length +
        2 * R'.length + 8 * n + 40 + T) := by
    intro r T hT
    have hc : ExecLe pp_cmp s3.st (.norm s7.st)
        (3 * rest.length + 2 + (5 * J + 4 + (5 * n + 4 + (3 * (n + 0) + 2)))) :=
      h4'.seq_norm (h5.seq_norm (h6.seq_norm h7'))
    have hr : ExecLe pp_rest (update s2.st 0 R') r
        (2 * R'.length + 2 + (3 * rest.length + 2 + (5 * J + 4 + (5 * n + 4 +
          (3 * (n + 0) + 2))) + T)) := by
      rw [hv_u0]
      exact (h3.cast (by rfl) le_rfl).seq_norm (hc.seq_norm hT)
    have hp := ExecLe.pop_same (cn := pp_no) (by simpa using hR') hr
    exact (h1'.seq_norm (h2'.seq_norm hp)).cast rfl (by omega)
  have hE : (enc (kr :: rows)).length = 2 * (J + 1 + rest.length) := by
    rw [hencL, length_flatMap_ic]; simp; omega
  have hnr : n ≤ rest.length := by
    have := sum_length_le rows; simp only [rest]; omega
  by_cases hlt : n < J
  · obtain ⟨k, hk⟩ : ∃ k, J - n = k + 1 := ⟨J - n - 1, by omega⟩
    have hn := dp_ex_em pcsNo [] {s7 with K := List.replicate k true} rfl
    have hsel : ExecLe pp_sel s7.st
        (.norm {s7 with K := List.replicate k true, R := rv ([] ++ pcsNo)}.st) (2 * 4 + 1 + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [s7, hk, List.replicate_succ]) (by rw [hv_u11]; exact hn)
    refine ⟨_, (hpre _ _ hsel).cast rfl ?_, ?_⟩
    · unfold pp_B
      have hW : 2 ≤ (enc (kr :: rows)).length + 2 := by omega
      have : (enc (kr :: rows)).length + 2 ≤ ((enc (kr :: rows)).length + 2) ^ 4 := by
        calc _ = (((enc (kr :: rows)).length + 2)) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · simp [pp_out, show rows.length < kr.length from hlt]
  · have hle : J ≤ n := by omega
    obtain ⟨s', hA, hR⟩ := pp_ex_mainA kr rows hsep hle
    have hs7 : s7 = {hv_s0 [] (enc (kr :: rows)) with P := List.replicate kr.length true,
                                                      N := List.replicate rows.length true} := by
      simp [s7, s4, s3, s2, s0, show J - n = 0 by omega] <;> exact ⟨rfl, rfl⟩
    have hsel : ExecLe pp_sel s7.st (.norm s'.st) (pp_TA (kr :: rows) n J + 1) :=
      ExecLe.pop_nil (by simp [s7, show J - n = 0 by omega]) (by rw [hs7]; exact hA)
    refine ⟨s', (hpre _ _ hsel).cast rfl ?_, hR⟩
    have hb := pp_TA_bd (kr :: rows) n J ((enc (kr :: rows)).length + 2) rfl rfl (by omega)
    unfold pp_B
    generalize hW : (enc (kr :: rows)).length + 2 = W at hb
    have e4 : W ^ 4 = W * (W * (W * W)) := by ring
    have hW2 : 2 ≤ W := by omega
    have w1 : 8 * W ≤ W * (W * (W * W)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hW2 hW2) (Nat.mul_le_mul hW2 (le_refl W))
      nlinarith
    rw [e4]
    omega

theorem pp_ex_main_all (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe pp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (pp_B ((enc L).length + 2)) ∧ s.R = rv (pp_out L) := by
  rcases L with _ | ⟨kr, rows⟩
  · exact pp_ex_main_nil
  · exact pp_ex_main kr rows hsep

theorem pp_tb (X t : ℕ) (ht : t ≤ X) :
    2 * X + 3 + (4 * X + 6) + (2 * (2 * t) + 2) + pp_B (2 * t + 2) ≤ tb 20 X := by
  unfold pp_B tb
  have h1 : (2 * t + 2) ^ 4 ≤ (2 * (X + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e1 : (2 * (X + 2)) ^ 4 = 16 * (X + 2) ^ 4 := by ring
  have e2 : (X + 2) ^ 20 = (X + 2) ^ 16 * (X + 2) ^ 4 := by ring
  have h16 : 2 ^ 16 ≤ (X + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  have h4 : X + 2 ≤ (X + 2) ^ 4 := by
    calc X + 2 = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 65536 * (X + 2) ^ 4 ≤ (X + 2) ^ 16 * (X + 2) ^ 4 :=
    Nat.mul_le_mul_right _ (le_trans (by norm_num) h16)
  rw [e2]
  omega

/-- The reduction program. -/
def pp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) pp_main))

theorem pp_exec_redCmd (x : Str) : ∃ σ', ExecLe pp_redCmd (init [x]).stk (.norm σ')
    (tb 20 x.length) ∧ σ' 0 = ((PCSI (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := pp_ex_main_all (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := pp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs, pp_PCSI]; rfl

/-- **CLIQUE ≤ₚ PRECEDENCE CONSTRAINED SCHEDULING** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `PCSI`. -/
theorem clique_le_pcs_of (h : ∀ x, CliqueLang x ↔ PCSLang (PCSI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) CliqueLang PCSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    pp_redCmd 0 20 (fun x => PCSI (FunBridge.dec2 x))
    (fun x => pp_exec_redCmd x)
    PCSI (fun t => (congrArg PCSI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨PCSI, hc, h⟩

end Pnp.Karp.PCS
