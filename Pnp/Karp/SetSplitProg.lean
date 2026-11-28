import Pnp.Karp.SetSplit
import Pnp.Karp.CliqueProg
import Pnp.Karp.NAEProg

/-!
# A polynomial-time program for the SET SPLITTING transformer `ssT`

`ssp_cmd`, on the bit string `x` on stack `0` (`w = dec2 x`), with the layout `st2` of
`Pnp/Karp/CliqueGen.lean`:

1. `ssp_parse`: decode `x` onto stack `4` (reversed code, as `parseLoop`), pushing one mark per
   symbol onto stack `5` (register `5 = |w|`); `trimC 4`, `move 4 2`: stack `2` holds the code
   of `trunc w`;
2. `copyVia 2 4 11`, `mapLoop ssG`: print `ssG s` for every symbol of `trunc w` (`dblS` on
   members, `sep ↦ sep`), i.e. the rows `dbl c`, `c ∈ clauses w`;
3. `ssp_pairs`: for `i < |w|` (register `6 = i`, register `5` counts down) print
   `pairRow i ++ [sep]` (`ThreeSAT.emitZ 6` prints the `2i` zeros).

`sat_le_ss_of` composes it with the NAE-3SAT program (`Pnp/Karp/NAEProg.lean`).
-/

namespace Pnp.Karp.SetSplit

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.NAE

/-! ## Parsing with a symbol counter -/

/-- Push one mark onto `5` and the two bits `c`, `d` onto `4`. -/
def ssp_pp (c d : Bool) : Cmd := .seq (.push 5 true) (.seq (.push 4 c) (.push 4 d))

def ssp_parseB : Cmd :=
  .pop 0 .brk (.pop 0 .brk (ssp_pp false false) (ssp_pp false true))
    (.pop 0 .brk (ssp_pp true false) (ssp_pp true true))

def ssp_parse : Cmd := .loop ssp_parseB

theorem ex_ssp_parse : ∀ (x : Str) (σ : ℕ → Str), σ 0 = x →
    ExecLe ssp_parse σ
      (.norm (update (update (update σ 0 []) 4 (((FunBridge.dec2 x).flatMap ic).reverse ++ σ 4))
        5 (List.replicate (FunBridge.dec2 x).length true ++ σ 5)))
      (3 * x.length + 3)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [FunBridge.dec2])
      (by simp)
  | [a], σ, h => by
    cases a <;> exact (ExecLe.loop_brk (ExecLe.pop_cons (s := []) h
      (ExecLe.pop_nil (by simp) (ExecLe.brk _)))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [FunBridge.dec2])
      (by simp)
  | a :: b :: r, σ, h => by
    have hb : ExecLe ssp_parseB σ
        (.norm (update (update (update σ 0 r) 4 (b :: a :: σ 4)) 5 (true :: σ 5))) 5 := by
      have e : ∀ c d : Bool, ExecLe (ssp_pp c d) (update σ 0 r)
          (.norm (update (update (update σ 0 r) 4 (d :: c :: σ 4)) 5 (true :: σ 5))) 3 :=
        fun c d =>
        ((ExecLe.push 5 true _).seq_norm ((ExecLe.push 4 c _).seq_norm
          (ExecLe.push 4 d _))).cast
          (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) le_rfl
      refine ExecLe.pop_cons (b := a) (s := b :: r) h ?_
      have h2 : update σ 0 (b :: r) 0 = b :: r := by simp
      cases a <;> cases b <;> exact (ExecLe.pop_cons h2 (by rw [update_idem]; exact e _ _)).cast
        rfl le_rfl
    have ih := ex_ssp_parse r (update (update (update σ 0 r) 4 (b :: a :: σ 4)) 5 (true :: σ 5))
      (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [FunBridge.dec2, ic_sym, List.replicate_succ']

/-! ## The map loop with two output symbols per symbol -/

theorem ex_mapLoop2 (W O : Str) (v : ℕ → ℕ) (g : SatSym → List SatSym)
    (hg : ∀ s, (g s).length ≤ 2) :
    ∀ (l E : List SatSym), ExecLe (mapLoop g) (st2 W O (l.flatMap ic) (rv E) v)
      (.norm (st2 W O [] (rv (E ++ l.flatMap g)) v)) (7 * l.length + 2)
  | [], E => (ex_disp_nil rfl).cast (by simp) le_rfl
  | s :: l, E => by
    have ih := ex_mapLoop2 W O v g hg l (E ++ g s)
    have hb := ex_disp (k := 4) (f := fun s => emL (g s)) (s := s) (Q' := l.flatMap ic)
      (σ := st2 W O ((s :: l).flatMap ic) (rv E) v) (by simp)
      (by rw [upd2_4]; exact ex_emL (g s) E v)
    refine (ExecLe.loop_norm hb ih).cast (by simp) ?_
    have := hg s; simp; omega

/-- The symbol map of the clause rows. -/
def ssG : SatSym → List SatSym
  | sep => [sep]
  | s => dblS s

theorem ssG_len (s : SatSym) : (ssG s).length ≤ 2 := by cases s <;> simp [ssG, dblS]

theorem ssG_row : ∀ c : List SatSym, sep ∉ c → c.flatMap ssG = dbl c
  | [], _ => rfl
  | s :: c, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := ssG_row c (fun e => h (List.mem_cons_of_mem _ e))
    simp only [List.flatMap_cons, dbl] at ih ⊢
    rw [ih]
    cases s <;> simp_all [ssG]

theorem ssG_rows : ∀ L : List (List SatSym), (∀ c ∈ L, sep ∉ c) →
    (L.flatMap (· ++ [sep])).flatMap ssG = (L.map dbl).flatMap (· ++ [sep])
  | [], _ => rfl
  | c :: L, h => by
    simp only [List.flatMap_cons, List.flatMap_append, List.map_cons,
      ssG_row c (h c (by simp)), ssG_rows L (fun c' hc' => h c' (by simp [hc']))]
    simp [ssG]

theorem ssG_trunc (w : List SatSym) :
    (trunc w).flatMap ssG = ((clauses w).map dbl).flatMap (· ++ [sep]) :=
  ssG_rows _ (sep_not_mem_clauses w)

/-! ## The pair rows -/

def ssp_pb : Cmd := .seq (ThreeSAT.emitZ 6) (.seq (emL [pos, pos, sep]) (.push 6 true))

def ssp_pairs : Cmd := .loop (.pop 5 .brk ssp_pb ssp_pb)

theorem ex_ssp_pb (W O : Str) (E : List SatSym) (v : ℕ → ℕ) :
    ExecLe ssp_pb (st2 W O [] (rv E) v)
      (.norm (st2 W O [] (rv (E ++ (pairRow (v 6) ++ [sep]))) (update v 6 (v 6 + 1))))
      (9 * v 6 + 12) := by
  have h1 := ThreeSAT.exec_emitZ (a := 6) (by decide) (by decide) (v 6) E
    (st2 W O [] (rv E) v) (st2_reg (by norm_num)) rfl rfl
  rw [upd2_1] at h1
  have h2 := ex_emL (W := W) (O := O) (Q := []) [pos, pos, sep] (E ++ ThreeSAT.zs (2 * v 6)) v
  have h3 := ex_push_reg (W := W) (O := O) (Q := []) (r := 6) (by norm_num)
    (rv (E ++ ThreeSAT.zs (2 * v 6) ++ [pos, pos, sep])) v
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by simp)
  simp [pairRow, List.append_assoc]

theorem ex_ssp_pairs (W O : Str) : ∀ (m : ℕ) (E : List SatSym) (v : ℕ → ℕ), v 5 = m →
    ∃ v' : ℕ → ℕ, ExecLe ssp_pairs (st2 W O [] (rv E) v)
      (.norm (st2 W O [] (rv (E ++ ((List.range' (v 6) m).map pairRow).flatMap (· ++ [sep]))) v'))
      (m * (9 * (v 6 + m) + 14) + 2)
  | 0, E, v, h => ⟨v, (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h]; rfl)
      (ExecLe.brk _))).cast (by simp) (by simp)⟩
  | m + 1, E, v, h => by
    have h5 : st2 W O [] (rv E) v 5 = true :: List.replicate m true := by
      rw [st2_reg (by norm_num), h]; rfl
    have hb := ex_ssp_pb W O E (update v 5 m)
    rw [← upd2_reg (by norm_num)] at hb
    have hb' : ExecLe (.pop 5 .brk ssp_pb ssp_pb) (st2 W O [] (rv E) v) _ _ :=
      ExecLe.pop_same h5 hb
    have e6 : update v 5 m 6 = v 6 := by simp
    rw [e6] at hb'
    obtain ⟨v', ih⟩ := ex_ssp_pairs W O m (E ++ (pairRow (v 6) ++ [sep]))
      (update (update v 5 m) 6 (v 6 + 1)) (by simp)
    refine ⟨v', (ExecLe.loop_norm hb' ih).cast ?_ ?_⟩
    · congr 3
      simp [List.range'_succ, List.append_assoc]
    · simp only [update_self]
      nlinarith

/-! ## The whole program -/

def ssp_cmd : Cmd :=
  .seq ssp_parse (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11)
    (.seq (mapLoop ssG) ssp_pairs))))

theorem ssT_eq (w : List SatSym) :
    [] ++ (trunc w).flatMap ssG ++ ((List.range' 0 w.length).map pairRow).flatMap (· ++ [sep]) =
      ssT w := by
  rw [ssG_trunc, ← List.range_eq_range', ssT, List.flatMap_append, List.nil_append]

theorem ssp_bound (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ a) :
    3 * n + 3 + (4 * a + 6 + (2 * (2 * b) + 2 + (5 * (2 * b) + 4 + (7 * b + 2 +
      (a * (9 * a + 14) + 2))))) ≤ (n + 2) ^ 5 := by
  have e : (n + 2) ^ 5 = n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
  have hm : a * (9 * a + 14) ≤ n * (9 * n + 14) := Nat.mul_le_mul ha (by omega)
  rw [e]; nlinarith [Nat.zero_le (n ^ 5), Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]

theorem exec_ssp_cmd (x : Str) : ∃ σ', ExecLe ssp_cmd (init [x]).stk (.norm σ')
    (tb 5 x.length) ∧ σ' 1 = ((ssT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have p1 := ex_ssp_parse x _ h0
  set σ1 := update (update (update (init [x]).stk 0 []) 4
    ((w.flatMap ic).reverse ++ (init [x]).stk 4)) 5
    (List.replicate w.length true ++ (init [x]).stk 5)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  set v0 : ℕ → ℕ := update (fun _ => 0) 5 w.length
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) = st2 W [] [] (rv []) v0 := by
    funext j
    by_cases hj : j < 6
    · interval_cases j <;> simp [σ2, σ1, he, W, L, Clique.st2, v0]
    · rw [st2_reg (by omega)]
      simp [σ2, σ1, he j (by omega), show j ≠ 0 by omega, show j ≠ 2 by omega,
        show j ≠ 4 by omega, show j ≠ 5 by omega, v0]
  rw [e3] at p3
  have q1 := ex_copyW (W := W) (O := []) (rv []) v0 (by simp [v0])
  have q2 := ex_mapLoop2 W [] v0 ssG ssG_len L []
  obtain ⟨v', q3⟩ := ex_ssp_pairs W [] w.length ([] ++ L.flatMap ssG) v0 (by simp [v0])
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm
    (q2.seq_norm q3))))).cast rfl ?_, ?_⟩
  · have hv6 : v0 6 = 0 := by simp [v0]
    simp only [σ2, update_self, List.length_reverse, length_flatMap_ic, hv6, tb, Nat.zero_add]
    rw [hW]
    have := ssp_bound _ _ _ hwx hLw
    omega
  · have hv6 : v0 6 = 0 := by simp [v0]
    rw [st2_1, hv6, ← ssT_eq w]
    rfl

/-- `ssT` is polynomial-time computable. -/
theorem ssT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    ssT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    ssp_cmd 1 5 (fun x => ssT (FunBridge.dec2 x)) exec_ssp_cmd ssT
    (fun t => (congrArg ssT (FunBridge.dec2_flatMap_ic t)).symm)

/-- `naeI` is polynomial-time computable (`Pnp/Karp/NAEProg.lean`). -/
theorem naeI_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    naeI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    nap_cmd 1 5 (fun x => naeI (FunBridge.dec2 x)) nap_exec_cmd naeI
    (fun w => by
      show naeI w = naeI (FunBridge.dec2 (w.flatMap ic))
      rw [FunBridge.dec2_flatMap_ic])

/-- **SAT ≤ₚ SET SPLITTING**, given the correctness of the instance `SSI`. -/
theorem sat_le_ss_of (h : ∀ w, SATLang w ↔ SSLang (SSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang SSLang := by
  obtain ⟨hN⟩ := naeI_computable
  obtain ⟨hS⟩ := ssT_computable
  exact ⟨ssT ∘ naeI, Pnp.TM2Comp.comp hN hS, h⟩

end Pnp.Karp.SetSplit
