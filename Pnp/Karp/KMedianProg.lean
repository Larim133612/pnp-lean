import Pnp.Karp.KMedian
import Pnp.Karp.DomSetProg

/-!
# The K-MEDIAN reduction program, SAT ≤ₚ K-MEDIAN (given the correctness of `KMI`)

The DOMINATING SET program (`Pnp/Karp/DomSetProg.lean`) with the row `B = n - K = 2N + m`
printed right after the budget row: `zero^(2N)` (register `5` twice), then one `zero` for every
`sep` of `trunc w` (a symbolwise map, `kmp_sepZ`), then `sep`.
-/

namespace Pnp.Karp.KMedian

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.DomSet

/-- One `zero` per `sep`. -/
def kmp_sepZ : SatSym → List SatSym
  | sep => [zero]
  | _ => []

theorem kmp_flatMap_sepZ : ∀ l : List (List SatSym), (∀ c ∈ l, sep ∉ c) →
    (l.flatMap (· ++ [sep])).flatMap kmp_sepZ = List.replicate l.length zero
  | [], _ => rfl
  | c :: l, h => by
    have hc : c.flatMap kmp_sepZ = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro s hs
      cases s with
      | sep => exact absurd hs (h c (by simp))
      | _ => rfl
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, hc,
      kmp_flatMap_sepZ l (fun c' hc' => h c' (by simp [hc'])), List.length_cons,
      List.replicate_succ]
    rfl

/-- **The instance in printing order.** -/
theorem kmp_KMI_eq (w : List SatSym) : KMI w =
    List.replicate (NV w) zero ++ [sep] ++ List.replicate (NV w + NV w) zero ++
      (trunc w).flatMap kmp_sepZ ++ [sep] ++
      (List.range' 0 (NV w)).flatMap (dsp_triO3 (NV w)) ++ (trunc w).flatMap dsp_trpS := by
  have h := dsp_DSI_eq w
  unfold DSI at h
  unfold KMI
  rw [List.flatMap_cons] at h
  rw [List.flatMap_cons, List.flatMap_cons]
  simp only [List.append_assoc] at h ⊢
  rw [List.append_cancel_left_eq, List.append_cancel_left_eq] at h
  rw [h]
  have hl : (dsRows w).length - NV w = NV w + NV w + (clauses w).length := by
    simp [dsRows]; omega
  rw [hl, trunc, kmp_flatMap_sepZ _ (sep_not_mem_clauses w), ← List.replicate_append_replicate]
  simp only [List.append_assoc]

/-! ## The `sep`-counting map -/

/-- Print `kmp_sepZ s` for every symbol `s` of stack `4`. -/
def kmp_mapL : Cmd := .loop (disp 4 fun s => emL (kmp_sepZ s))

theorem kmp_len_sepZ (s : SatSym) : (kmp_sepZ s).length ≤ 1 := by cases s <;> simp [kmp_sepZ]

theorem kmp_ex_mapL (W O : Str) (v : ℕ → ℕ) : ∀ (l E : List SatSym),
    ExecLe kmp_mapL (st2 W O (l.flatMap ic) (rv E) v)
      (.norm (st2 W O [] (rv (E ++ l.flatMap kmp_sepZ)) v)) (9 * l.length + 2)
  | [], E => (ex_disp_nil rfl).cast (by simp) le_rfl
  | s :: l, E => by
    have ih := kmp_ex_mapL W O v l (E ++ kmp_sepZ s)
    have hb := ex_disp (k := 4) (f := fun s => emL (kmp_sepZ s)) (s := s) (Q' := l.flatMap ic)
      (σ := st2 W O ((s :: l).flatMap ic) (rv E) v) (by simp)
      (by rw [upd2_4]; exact ex_emL (kmp_sepZ s) E v)
    refine (ExecLe.loop_norm hb ih).cast (by simp) ?_
    have := kmp_len_sepZ s; simp; omega

def kmp_mapC : Cmd := .seq (copyVia 2 4 11) kmp_mapL

theorem kmp_ex_map (l : List SatSym) (O : Str) (E : List SatSym) (v : ℕ → ℕ) (h11 : v 11 = 0) :
    ExecLe kmp_mapC (st2 (l.flatMap ic) O [] (rv E) v)
      (.norm (st2 (l.flatMap ic) O [] (rv (E ++ l.flatMap kmp_sepZ)) v))
      (19 * l.length + 7) := by
  have p1 := ex_copyW (W := l.flatMap ic) (O := O) (rv E) v h11
  have p2 := kmp_ex_mapL (l.flatMap ic) O v l E
  refine (p1.seq_norm p2).cast rfl ?_
  rw [length_flatMap_ic]; omega

/-! ## The whole program -/

/-- Print the budget row and `zero^(2N)`. -/
def kmp_hdC : Cmd := .seq dsp_hdC (mg_zsL [5, 5])

/-- The reduction program. -/
def kmp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11) (.seq (.push 5 true)
  (.seq sg_cntLoop (.seq kmp_hdC (.seq kmp_mapC (.seq (emL [sep])
  (.seq dsp_triC dsp_mapC)))))))))

/-- Time bound of the program. -/
def kmp_Tred (n : ℕ) : ℕ := dsp_Tred n + 100 * (n + 1) + 100

set_option maxHeartbeats 1600000 in
theorem kmp_exec_redCmd (x : Str) : ∃ σ', ExecLe kmp_redCmd (init [x]).stk (.norm σ')
    (kmp_Tred x.length) ∧ σ' 1 = ((KMI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set N := NV w
  set V := x.length + 1 with hVd
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hN : N = L.length + 1 := rfl
  have hNV : N ≤ V := by omega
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
      Clique.st2 W [] [] (rv []) fun _ => 0 := by
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, W, L]
    split_ifs <;> simp_all
  rw [e3] at p3
  have q1 := ex_copyW (W := W) (O := []) (rv []) (fun _ : ℕ => (0 : ℕ)) rfl
  have q2 := ex_push_reg (W := W) (O := []) (Q := W) (r := 5) (by norm_num) (rv [])
    (fun _ : ℕ => (0 : ℕ))
  obtain ⟨v1, c1, c2, -, q3⟩ := sg_ex_cnt W [] L []
    (update (fun _ : ℕ => (0 : ℕ)) 5 ((fun _ : ℕ => (0 : ℕ)) 5 + 1))
  have v1_5 : v1 5 = N := by rw [c2]; simp [hN]; omega
  have v1_o : ∀ r, r ≠ 5 → r ≠ 9 → v1 r = 0 := fun r a b => by rw [c1 r a b]; simp [a]
  have z7 := v1_o 7 (by norm_num) (by norm_num)
  have z11 := v1_o 11 (by norm_num) (by norm_num)
  have b := mg_em_zsL V z7 z11 [5, 5] (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr
    subst hr; exact ⟨by norm_num, by norm_num, by norm_num, by omega⟩)
  have q4 := ((dsp_em_hd (U := V) v1_5 hNV z7 z11).seq b) W [] [] []
  set E0 := [] ++ ((List.replicate N zero ++ [sep]) ++ List.replicate (mg_sum v1 [5, 5]) zero)
  have qa := kmp_ex_map L [] E0 v1 z11
  have qb := sg_em_emL [sep] v1 W [] [] (E0 ++ L.flatMap kmp_sepZ)
  set E1 := E0 ++ L.flatMap kmp_sepZ ++ [sep]
  obtain ⟨v2, z2, q5⟩ := dsp_ex_tri N V hNV W [] [] E1 v1 v1_5 z7 z11
    (v1_o 15 (by norm_num) (by norm_num)) (v1_o 16 (by norm_num) (by norm_num))
    (v1_o 17 (by norm_num) (by norm_num))
  set E2 := E1 ++ (List.range' 0 N).flatMap (dsp_triO3 N)
  have q6 := dsp_ex_map L [] E2 v2 z2
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (q1.seq_norm (q2.seq_norm
    (q3.seq_norm (q4.seq_norm (qa.seq_norm (qb.seq_norm (q5.seq_norm q6)))))))))).cast rfl ?_, ?_⟩
  · have tσ : (σ2 4).length = W.length := by simp [σ2, W]
    rw [tσ, hW]
    unfold kmp_Tred dsp_Tred
    rw [← hVd]
    simp only [List.length_cons, List.length_nil]
    omega
  · simp only [st2_1, rv, E2, E1, E0, mg_sum_cons, mg_sum_nil, v1_5, Nat.add_zero]
    rw [kmp_KMI_eq w]
    simp only [List.append_assoc, List.nil_append]
    rfl

theorem kmp_Tred_le (n : ℕ) : kmp_Tred n ≤ tb 12 n := by
  unfold kmp_Tred dsp_Tred dsp_tP dsp_tTB tb
  set V := n + 1
  set P := n + 2
  have hVP : V ≤ P := by omega
  have h1 : 1 ≤ P := by omega
  have e : 100 * V + 100 + (9 * V + 6) + 4 + (V * (162 * V + 160 + 1) + 12 * V + 20) +
      100 * V + 100 = 162 * (V * V) + 382 * V + 230 := by ring
  rw [e]
  have k2 : V * V ≤ P * P := Nat.mul_le_mul hVP hVP
  have k1 : V ≤ P * P := le_trans hVP (Nat.le_mul_of_pos_left P (by omega))
  have k0 : 4 ≤ P * P := Nat.mul_le_mul (show 2 ≤ P by omega) (show 2 ≤ P by omega)
  have h2 : 2 ^ 10 ≤ P ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have h3 : 2 ^ 10 * (P * P) ≤ P ^ 10 * (P * P) := Nat.mul_le_mul h2 le_rfl
  have e2 : P ^ 12 = P ^ 10 * (P * P) := by ring
  rw [e2]
  norm_num at h3
  generalize P ^ 10 * (P * P) = A at *
  generalize P * P = B at *
  generalize V * V = a2 at *
  clear_value V P
  omega

theorem kmp_computable :
    Nonempty (Turing.TM2ComputableInPolyTime (Millennium.fin_encoding_string SatSym).encode
      (Millennium.fin_encoding_string SatSym).encode KMI) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    kmp_redCmd 1 12 (fun x => KMI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := kmp_exec_redCmd x
      exact ⟨σ', h1.mono (kmp_Tred_le _), h2⟩)
    KMI (fun t => (congrArg KMI (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ K-MEDIAN** (official polynomial-time many-one reducibility), given the
correctness of the reduction instance `KMI`. -/
theorem sat_le_km_of (h : ∀ w, SATLang w ↔ KMLang (KMI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang KMLang := by
  obtain ⟨hc⟩ := kmp_computable
  exact ⟨KMI, hc, h⟩

end Pnp.Karp.KMedian
