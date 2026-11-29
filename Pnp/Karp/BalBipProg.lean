import Pnp.Karp.BalBipProgC

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH: the reduction program and SAT ≤ₚ BALANCED COMPLETE
BIPARTITE SUBGRAPH

`bcp_redCmd`, on the bit string `x` on stack `0`, prints `bcp_T w` (`w = dec2 x`,
`Pnp/Karp/BalBipProgA.lean`) on stack `1`.  It is `sip_redCmd` of `Pnp/Karp/SubIsoProg.lean`
(parsing, trimming, the test for `clauses w = []`) with the main phase `bcp_main`
(`Pnp/Karp/BalBipProgC.lean`): count `k` and `n`, compute `c`, `Q`, `K`, print the header row
and the `K + k` left rows (`Pnp/Karp/BalBipProgB.lean`), each one a streaming pass over the
matrix rows with the masks `j ≤ i`, `i = u`, `j = u`.

`bcp_exec_redCmd` bounds the run by `300 (|x| + 2)^5 ≤ tb 15 |x|`, so `bcp_T` is polynomial-time
computable (`bcp_T_computable`).  Since the CLIQUE graphs are symmetric with full rows,
`bcp_T (G w) = bcT (G w) = BCI w` (`bcp_T_G`), and `sat_le_bc_of` composes `bcp_T` with the
CLIQUE reduction `G` (`sip_G_computable`) by `Pnp.TM2Comp.comp`.
-/

namespace Pnp.Karp.BalBip

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso Pnp.Karp.MinCutB

def bcp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11)
    (.pop 4 .skip (.seq (.push 4 false) bcp_main) (.seq (.push 4 true) bcp_main)))))

/-! ## The time bound -/

theorem bcp_TM_le (k n S M : ℕ) (hM : 2 ≤ M) (hk : k ≤ M) (hn : n ≤ M) (hS : S ≤ M) :
    bcp_TM k n S ≤ 250 * (M * M * (M * M * M)) := by
  unfold bcp_TM bcp_TA
  have hB : 2 * M ≤ M * M := Nat.mul_le_mul_right M hM
  have hC : 2 * (M * M) ≤ M * M * M := by nlinarith
  have hc : bcp_c k ≤ M * M := by
    unfold bcp_c
    have : k * (k - 1) ≤ M * M := Nat.mul_le_mul hk (by omega)
    exact (Nat.div_le_self _ _).trans this
  set c := bcp_c k
  set q := n - k - c
  set m := c + q + k
  have hm : m ≤ 3 * (M * M) := by omega
  have h1 : n * (7 * n + 7 * m + 42) ≤ M * (39 * (M * M)) := Nat.mul_le_mul hn (by omega)
  have e1 : M * (39 * (M * M)) = 39 * (M * M * M) := by ring
  have hTR : bcp_TR n S m q + 1 ≤ 69 * (M * M * M) := by unfold bcp_TR; omega
  have h2 : m * (bcp_TR n S m q + 1) ≤ 3 * (M * M) * (69 * (M * M * M)) := Nat.mul_le_mul hm hTR
  have e2 : 3 * (M * M) * (69 * (M * M * M)) = 207 * (M * M * (M * M * M)) := by ring
  have h3 : k * (5 * k + 6) ≤ M * (8 * M) := Nat.mul_le_mul hk (by omega)
  have e3 : M * (8 * M) = 8 * (M * M) := by ring
  have hD : 8 * (M * M) ≤ M * M * (M * M * M) := by
    have : 8 ≤ M * M * M := by nlinarith
    calc 8 * (M * M) = M * M * 8 := by ring
      _ ≤ M * M * (M * M * M) := Nat.mul_le_mul_left _ this
  omega

theorem bcp_T_le (L : ℕ) (T : ℕ) (hT : T ≤ 250 * ((L + 2) * (L + 2) * ((L + 2) * (L + 2) * (L + 2)))) :
    30 * L + 15 + (T + 2) ≤ tb 15 L := by
  unfold tb
  have hL : L + 2 ≥ 2 := by omega
  generalize hM : L + 2 = M at hT hL ⊢
  have hm : 2 ^ 10 ≤ M ^ 10 := Nat.pow_le_pow_left hL 10
  have e : M ^ 15 = M ^ 10 * (M * M * (M * M * M)) := by
    rw [show M * M * (M * M * M) = M ^ 5 by ring, ← pow_add]
  have hP : M ≤ M * M * (M * M * M) := by
    have h1 : 1 ≤ M * M * (M * M) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc M = 1 * M := by ring
      _ ≤ M * M * (M * M) * M := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  rw [e]
  have : 1024 * (M * M * (M * M * M)) ≤ M ^ 10 * (M * M * (M * M * M)) :=
    Nat.mul_le_mul_right _ (by simpa using hm)
  omega

/-! ## The run -/

theorem bcp_exec_redCmd (x : Str) : ∃ σ', ExecLe bcp_redCmd (init [x]).stk (.norm σ')
    (tb 15 x.length) ∧ σ' 1 = ((bcp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have key : ∀ σ' T, ExecLe (.pop 4 .skip (.seq (.push 4 false) bcp_main)
      (.seq (.push 4 true) bcp_main)) S (.norm σ') T →
      ExecLe bcp_redCmd (init [x]).stk (.norm σ') (30 * x.length + 15 + T) := fun σ' T q =>
    (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm q)))).mono (by omega)
  rcases hcl : clauses w with _ | ⟨kr, rows⟩
  · have hL : W = [] := by simp [W, L, trunc, hcl]
    refine ⟨S, (key S 2 (ExecLe.pop_nil (by simp [S, hL]) (ExecLe.skip _))).mono ?_, ?_⟩
    · exact bcp_T_le _ 0 (Nat.zero_le _)
    · simp [S, bcp_T, hcl]
  · set R := rows.flatMap (· ++ [sep])
    have hWe : W = (kr ++ sep :: R).flatMap ic := by simp [W, L, trunc, hcl, R]
    have hLe : L = kr ++ sep :: R := by simp [L, trunc, hcl, R]
    have hLl : L.length = kr.length + 1 + R.length := by rw [hLe]; simp; omega
    obtain ⟨b, W', hb⟩ : ∃ b W', W = b :: W' := by
      rcases hW' : W with _ | ⟨b, W'⟩
      · have h2 := hW; rw [hW'] at h2; simp only [List.length_nil] at h2; omega
      · exact ⟨b, W', rfl⟩
    have hsk : sep ∉ kr := sep_not_mem_clauses w kr (by simp [hcl])
    have hs : ∀ r ∈ rows, sep ∉ r := fun r hr => sep_not_mem_clauses w r (by simp [hcl, hr])
    have mm0 := bcp_ex_main W kr rows hsk hs
    have eS : S = st2 W [] ((kr ++ sep :: R).flatMap ic) (rv []) (fun _ => 0) := by
      simp only [S]; rw [← hWe]
    have mm := mm0
    rw [← eS] at mm
    have q0 : ExecLe (.push 4 b) (update S 4 W') (.norm S) 1 :=
      (ExecLe.push 4 b _).cast (by rw [update_self, update_idem, ← hb]; simp [S, upd2_4]) le_rfl
    have h := q0.seq_norm (d := bcp_main) mm
    have q := ExecLe.pop_cons (cn := .skip) (cf := .seq (.push 4 false) bcp_main)
      (ct := .seq (.push 4 true) bcp_main) (b := b) (s := W') (show S 4 = b :: W' by simp [S, hb])
      (by cases b <;> exact h)
    refine ⟨_, (key _ _ q).mono ?_, ?_⟩
    · have hnR : rows.length ≤ R.length := bcp_flatMap_len rows
      have := bcp_TM_le kr.length rows.length R.length (x.length + 2) (by omega) (by omega)
        (by omega) (by omega)
      have h2 := bcp_T_le x.length _ this
      simp only [R] at *
      omega
    · rw [st2_1]
      unfold rv
      rw [bcp_T, hcl, List.nil_append]

theorem bcp_T_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    bcp_T) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    bcp_redCmd 1 15 (fun x => bcp_T (FunBridge.dec2 x)) bcp_exec_redCmd
    bcp_T (fun t => (congrArg bcp_T (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ BALANCED COMPLETE BIPARTITE SUBGRAPH** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `BCI`. -/
theorem sat_le_bc_of (h : ∀ w, SATLang w ↔ BCLang (BCI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang BCLang := by
  obtain ⟨hG⟩ := sip_G_computable
  obtain ⟨hS⟩ := bcp_T_computable
  exact ⟨bcp_T ∘ G, Pnp.TM2Comp.comp hG hS, fun w => by
    rw [h w, Function.comp_apply, bcp_T_G]; rfl⟩

end Pnp.Karp.BalBip
