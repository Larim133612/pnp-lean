import Pnp.Karp.BipDSProgA

/-!
# The bipartite DOMINATING SET reduction program: DOMINATING SET ≤ₚ bipartite DOMINATING SET

`bdp_redCmd`, on the bit string `x` on stack `0`, prints `BDI (dec2 x)` (`Pnp/Karp/BipDS.lean`)
on stack `0`, in the layout `hv_HS` of the HAMILTONIAN CYCLE verifier (as the UNDIRECTED FVS
program `Pnp/Karp/UFVSProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`;
2. if it is empty (`clauses w = []`), nothing is printed; otherwise `clauses w = kr :: rows`:
3. `zero`, then `UFVS.ufp_hdL` prints `zero ^ |kr| sep`; `hv_cntL` counts the rows (`N`);
4. `bdp_outL` prints the rows `u < n` (`Pnp/Karp/BipDSProgA.lean`);
5. `bdp_tl` prints the `n` empty rows, the row `pos ^ n zero ^ n zero pos` and the empty row.

`bdp_BDI_eq` is the closed form of `BDI w` in this order; `ds_le_bds_of` follows from
`FunBridge.computable_of_cmd_code` (time bound `tb 17`).
-/

namespace Pnp.Karp.BipDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.DomSet

/-! ## The closed form -/

theorem bdp_flatMap_rep {α β : Type} (f : α → List β) (a : α) : ∀ n : ℕ,
    (List.replicate n a).flatMap f = (List.replicate n (f a)).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.flatten_cons,
      bdp_flatMap_rep f a n]

theorem bdp_bdRow (rows : List (List SatSym)) (u : ℕ) :
    bdRow rows u = List.replicate rows.length zero ++ bdp_seg rows u 0 rows.length := by
  apply List.ext_getElem
  · simp [bdRow, bdp_seg]; omega
  · intro c h1 h2
    simp only [bdRow, List.getElem_map, List.getElem_range, List.getElem_append,
      List.length_replicate, List.getElem_replicate]
    by_cases hc : c < rows.length
    · simp [hc]
    · simp only [hc, dite_false, bdp_seg, List.getElem_map, List.getElem_range', Nat.zero_add,
        Nat.one_mul]
      have hl : rows.length ≤ c := by omega
      simp only [hl, true_and, dp_sym, bdp_e, Bool.or_eq_true, decide_eq_true_eq,
        UFVS.ufp_isPos, or_assoc]

/-- The printed tail rows. -/
def bdp_tailw (n : ℕ) : List SatSym :=
  (List.replicate n [sep]).flatten ++ ((List.replicate n [pos]).flatten ++
    ((List.replicate n [zero]).flatten ++ [zero, pos, sep, sep]))

/-- The printed word for `kr :: rows`. -/
def bdp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (zero :: (List.replicate kr.length zero ++ [sep])) ++
    (bdp_oRows rows 0 rows.length ++ bdp_tailw rows.length)

theorem bdp_rep1 {α : Type} (a : α) : ∀ n : ℕ, (List.replicate n [a]).flatten = List.replicate n a
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.flatten_cons, bdp_rep1 a n]; rfl

/-- **The instance in printing order.** -/
theorem bdp_BDI_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) : BDI w = bdp_out kr rows := by
  unfold BDI
  rw [h]
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map, bdp_flatMap_rep,
    bdp_out, bdp_oRows, bdp_tailw, bdp_rep1, List.flatMap_nil, List.flatten_replicate_nil]
  have e : (List.range rows.length).flatMap (fun u => bdRow rows u ++ [sep]) =
      (List.range' 0 rows.length).flatMap (bdp_oRow rows) := by
    rw [List.range_eq_range']
    refine List.flatMap_congr fun u _ => ?_
    rw [bdp_bdRow, bdp_oRow]
  rw [e]
  simp [List.replicate_succ, List.append_assoc]

/-! ## The tail rows -/

/-- Print `L ^ |Z|`, emptying `Z`. -/
def bdp_rep (L : List SatSym) : Cmd := .loop (.pop 8 .brk (dp_em L) (dp_em L))

theorem bdp_ex_rep (L : List SatSym) : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym),
    s.Z = List.replicate k true → s.R = rv E →
    ExecLe (bdp_rep L) s.st
      (.norm {s with Z := [], R := rv (E ++ (List.replicate k L).flatten)}.st)
      (k * (2 * L.length + 3) + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hZ, hR => by
    have h1 := dp_ex_em L E {s with Z := List.replicate k true} hR
    have hb : ExecLe (.pop 8 .brk (dp_em L) (dp_em L)) s.st
        (.norm {s with Z := List.replicate k true, R := rv (E ++ L)}.st)
        (2 * L.length + 2) :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp)
    have ih := bdp_ex_rep L k {s with Z := List.replicate k true, R := rv (E ++ L)}
      (E ++ L) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [Nat.add_mul, Nat.one_mul]; omega)
    simp [List.replicate_succ, List.append_assoc]

def bdp_tl : Cmd :=
  .seq (copyVia 4 8 10) (.seq (bdp_rep [sep]) (.seq (copyVia 4 8 10) (.seq (bdp_rep [pos])
    (.seq (copyVia 4 8 10) (.seq (bdp_rep [zero]) (dp_em [zero, pos, sep, sep]))))))

theorem bdp_ex_tl (n : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe bdp_tl s.st (.norm {s with R := rv (E ++ bdp_tailw n)}.st) (30 * n + 30) := by
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := bdp_ex_rep [sep] n {s with Z := s.N} E hN hR
  set E1 := E ++ (List.replicate n [sep]).flatten
  have h3 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide)
    ({s with Z := [], R := rv E1} : hv_HS).st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, List.append_nil] at h3
  have h4 := bdp_ex_rep [pos] n ({s with Z := s.N, R := rv E1} : hv_HS) E1 hN rfl
  set E2 := E1 ++ (List.replicate n [pos]).flatten
  have h5 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide)
    ({s with Z := [], R := rv E2} : hv_HS).st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, List.append_nil] at h5
  have h6 := bdp_ex_rep [zero] n ({s with Z := s.N, R := rv E2} : hv_HS) E2 hN rfl
  set E3 := E2 ++ (List.replicate n [zero]).flatten
  have h7 := dp_ex_em [zero, pos, sep, sep] E3 ({s with Z := [], R := rv E3} : hv_HS) rfl
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    h7)))))).cast ?_ ?_
  · congr 1; cases s; simp_all [E3, E2, E1, bdp_tailw, List.append_assoc]
  · simp only [hN, List.length_replicate, List.length_singleton, List.length_cons,
      List.length_nil]; omega

/-! ## The bounds -/

theorem bdp_P_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    bdp_P L (n + 1) + 1 ≤ 150 * (((enc L).length + 2) * ((enc L).length + 2)) := by
  have hS : (L.map List.length).sum ≤ (enc L).length := by
    have := sum_length_le L
    simp only [enc, length_flatMap_ic]; omega
  simp only [bdp_P, hv_Tsc_eq, hl]
  generalize (enc L).length = E at hS hn ⊢
  generalize (L.map List.length).sum = S at hS ⊢
  have := Nat.mul_le_mul hn hn
  nlinarith

theorem bdp_Pr_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    bdp_Pr L n + 1 ≤ 200 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := bdp_P_bd L n hl hn
  generalize hA : (enc L).length + 2 = A at h1 hn
  have hA2 : 2 ≤ A := by omega
  have := Nat.mul_le_mul (show n ≤ A by omega) h1
  have h3 : 40 * A + 61 ≤ 50 * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2, Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  have e : A * (150 * (A * A)) = 150 * (A * (A * A)) := by ring
  simp only [bdp_Pr]; omega

theorem bdp_bd (E k r n Pr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPr : Pr + 1 ≤ 200 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (2 * E + 2) + 1 + (5 * E + 4 + (3 + (5 * k + 6 + (3 * r + 2 + (5 * n + 4 +
      (1 + (1 + (n * (Pr + 1) + 2 + (30 * n + 30))))))))) ≤ UFVS.ufp_B (E + 2) := by
  unfold UFVS.ufp_B
  generalize hA : E + 2 = A at hPr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPr
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (200 * (A * (A * A))) = 200 * (A * (A * (A * A))) := by ring
  have h4 : 80 * A ≤ 10 * (A * (A * (A * A))) := by
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  rw [e4]
  omega

/-! ## The main phase -/

def bdp_body : Cmd :=
  .seq (copyVia 1 3 10) (.seq (dp_em [zero]) (.seq UFVS.ufp_hdL (.seq hv_cntL
    (.seq (copyVia 4 5 10) (.seq (.push 6 true) (.seq (.push 6 false) (.seq bdp_outL bdp_tl)))))))

def bdp_main : Cmd :=
  .seq (copyVia 1 9 10) (.pop 9 .skip (.seq (drain 9) bdp_body) (.seq (drain 9) bdp_body))

theorem bdp_ex_body (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe bdp_body (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (5 * (enc (kr :: rows)).length + 4 + (3 + (5 * kr.length + 6 +
        (3 * (rows.flatMap (· ++ [sep])).length + 2 + (5 * rows.length + 4 + (1 + (1 +
        (rows.length * (bdp_Pr (kr :: rows) rows.length + 1) + 2 +
        (30 * rows.length + 30))))))))) ∧
      s.R = rv (bdp_out kr rows) := by
  set rest := rows.flatMap (· ++ [sep])
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc (kr :: rows))).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h1b := dp_ex_em [zero] [] {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} rfl
  have h2 := UFVS.ufp_ex_hdL kr rest
    {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows), R := rv ([] ++ [zero])}
    ([] ++ [zero]) hkr hencL rfl
  set H := List.replicate kr.length zero ++ [sep]
  have h3 := hv_ex_cntL rest
    {hv_s0 [] (enc (kr :: rows)) with Q := rest.flatMap ic, R := rv ([] ++ [zero] ++ H)} rfl
  rw [hv_count_sep rows hrs] at h3
  simp only [List.append_nil] at h3
  set s3 : hv_HS :=
    {hv_s0 [] (enc (kr :: rows)) with Q := [], R := rv ([] ++ [zero] ++ H), N := List.replicate rows.length true}
  have h4 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s3.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h4
  have h5 := ExecLe.push 6 true {s3 with I := s3.N ++ s3.I}.st
  rw [hv_u6] at h5
  have h6 := ExecLe.push 6 false {s3 with I := s3.N ++ s3.I, X := true :: s3.X}.st
  rw [hv_u6] at h6
  set s6 : hv_HS := {s3 with I := s3.N ++ s3.I, X := false :: true :: s3.X}
  have h7 := bdp_ex_outL kr rows hsep rows.length 0 s6 ([] ++ [zero] ++ H) (by omega)
    (by simp [s6, s3]) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  set s7 : hv_HS := {s6 with R := rv ([] ++ [zero] ++ H ++ bdp_oRows rows 0 rows.length),
                             X := dp_oh (0 + rows.length + 1), I := []}
  have h8 := bdp_ex_tl rows.length s7 ([] ++ [zero] ++ H ++ bdp_oRows rows 0 rows.length)
    rfl rfl rfl rfl
  have hall := h1.seq_norm (h1b.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm (h7.seq_norm h8)))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · simp [s3, s6]
  · simp [bdp_out, H, s7, List.append_assoc]

/-- The printed word of the rows. -/
def bdp_T : List (List SatSym) → List SatSym
  | [] => []
  | kr :: rows => bdp_out kr rows

theorem bdp_ex_main (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe bdp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧
      s.R = rv (bdp_T L) := by
  have h1 := hv_ex_copy (a := 1) (b := 9) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc L)).st rfl
  simp only [hv_st1, hv_st9, hv_u9, List.append_nil] at h1
  rcases L with _ | ⟨kr, rows⟩
  · refine ⟨_, (h1.seq_norm (ExecLe.pop_nil (by simp [enc]) (ExecLe.skip _))).cast rfl ?_, rfl⟩
    simp [UFVS.ufp_B, enc]
  · obtain ⟨s, hb, hs⟩ := bdp_ex_body kr rows hsep
    set rest := rows.flatMap (· ++ [sep])
    have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
    obtain ⟨b, B, hbB⟩ : ∃ b B, enc (kr :: rows) = b :: B := by
      rw [hencL, List.flatMap_append, List.flatMap_cons]
      cases kr with
      | nil => exact ⟨_, _, rfl⟩
      | cons x kr => cases x <;> exact ⟨_, _, rfl⟩
    have h2 := hv_ex_drain 9 {hv_s0 [] (enc (kr :: rows)) with S := B}.st
    rw [hv_u9] at h2
    have e : ({{hv_s0 [] (enc (kr :: rows)) with S := B} with S := []} : hv_HS) =
        hv_s0 [] (enc (kr :: rows)) := rfl
    rw [e] at h2
    have hp : ExecLe (.pop 9 .skip (.seq (drain 9) bdp_body) (.seq (drain 9) bdp_body))
        {hv_s0 [] (enc (kr :: rows)) with S := enc (kr :: rows)}.st (.norm s.st) _ :=
      ExecLe.pop_same (b := b) (s := B) (by simp [hbB]) (by rw [hv_u9]; exact h2.seq_norm hb)
    refine ⟨s, (h1.seq_norm hp).cast rfl ?_, hs⟩
    have hsl := sum_length_le rows
    have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
      rw [hencL, length_flatMap_ic]; simp; omega
    have hrl : rest.length = (rows.map List.length).sum + rows.length := by simp only [rest]; omega
    have hB : B.length + 1 = (enc (kr :: rows)).length := by rw [hbB]; rfl
    simp only [hv_st9]
    have hbd := bdp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (bdp_Pr (kr :: rows) rows.length) hE (by omega)
      (bdp_Pr_bd (kr :: rows) rows.length rfl (by omega))
    omega

/-! ## The program -/

/-- The reduction program. -/
def bdp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) bdp_main))

theorem bdp_exec_redCmd (x : Str) : ∃ σ', ExecLe bdp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((BDI (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := bdp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs]
    rcases hc : clauses w with _ | ⟨kr, rows⟩
    · simp [BDI, hc, bdp_T]
    · simp only [bdp_BDI_eq w kr rows hc, bdp_T]; rfl

/-! ## The reduction -/

/-- **DOMINATING SET ≤ₚ bipartite DOMINATING SET** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `BDI`. -/
theorem ds_le_bds_of (h : ∀ x, DSLang x ↔ BDSLang (BDI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) DSLang BDSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    bdp_redCmd 0 17 (fun x => BDI (FunBridge.dec2 x))
    (fun x => bdp_exec_redCmd x)
    BDI (fun t => (congrArg BDI (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨BDI, hc, h⟩

end Pnp.Karp.BipDS
