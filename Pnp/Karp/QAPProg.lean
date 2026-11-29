import Pnp.Karp.QAPProgA
import Pnp.Karp.TspProg

/-!
# The QUADRATIC ASSIGNMENT reduction program: HAMILTONIAN CYCLE ≤ₚ QUADRATIC ASSIGNMENT

`qp_redCmd`, on the bit string `x` on stack `0`, prints `qp_T w` (`w = dec2 x`,
`Pnp/Karp/QAPProgA.lean`) on stack `0`.  It is the TSP program `tp_redCmd`
(`Pnp/Karp/TspProg.lean`) with the header `qp_hdr` inserted after the empty budget row:

1. `Z := N` (copy of the row count), then `qp_max`: `Z := max N 3 = n`;
2. print `zero^n sep` (counter `K`);
3. for `i < n - 1` print `neg^(i+1) pos sep` (`qp_rowsL`, counter `Z`, `Y = i + 1` in unary),
   then `pos sep`; these are the rows `qcRow n i`.

Then the distance rows are printed by `tp_outL`.  With `qp_T_iff` and `QAPLang`'s
correctness hypothesis this gives `uham_le_qap_of`.
-/

namespace Pnp.Karp.QAP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Tsp

/-! ## Printing a word `k` times -/

/-- Print `L` once for each bit of the counter `K`. -/
def qp_emK (L : List SatSym) : Cmd := .loop (.pop 11 .brk (dp_em L) (dp_em L))

theorem qp_ex_emK (L : List SatSym) : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym),
    s.K = List.replicate k true → s.R = rv E →
    ExecLe (qp_emK L) s.st
      (.norm {s with K := [], R := rv (E ++ (List.replicate k L).flatten)}.st)
      (k * (2 * L.length + 2) + 2)
  | 0, s, E, hK, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hK, hR => by
    have hp := dp_ex_em L E {s with K := List.replicate k true} hR
    have ih := qp_ex_emK L k {s with K := List.replicate k true, R := rv (E ++ L)} (E ++ L)
      rfl rfl
    have hb : ExecLe (.pop 11 .brk (dp_em L) (dp_em L)) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ L)}.st) (2 * L.length + 1 + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.add_mul]; omega)
    simp [List.replicate_succ, List.append_assoc]

/-! ## `Z := max Z 3` -/

def qp_P3 : Cmd := .seq (.push 8 true) (.seq (.push 8 true) (.push 8 true))

theorem qp_ex_P3 (s : hv_HS) :
    ExecLe qp_P3 s.st (.norm {s with Z := true :: true :: true :: s.Z}.st) 3 := by
  have h1 := ExecLe.push 8 true s.st
  rw [hv_u8, hv_st8] at h1
  have h2 := ExecLe.push 8 true {s with Z := true :: s.Z}.st
  rw [hv_u8, hv_st8] at h2
  have h3 := ExecLe.push 8 true {s with Z := true :: true :: s.Z}.st
  rw [hv_u8, hv_st8] at h3
  exact (h1.seq_norm (h2.seq_norm h3)).cast (by simp) (by omega)

def qp_m (c : Cmd) : Cmd := .pop 8 qp_P3 c c

/-- Pop up to three bits of `Z`, then push three. -/
def qp_max : Cmd := qp_m (qp_m (qp_m qp_P3))

theorem qp_ex_max (N : ℕ) (s : hv_HS) (hZ : s.Z = List.replicate N true) :
    ExecLe qp_max s.st (.norm {s with Z := List.replicate (max N 3) true}.st) 7 := by
  have hm : ∀ (c : Cmd) (t : hv_HS) (Z' : Str) (T : ℕ), t.Z = true :: Z' →
      ExecLe c {t with Z := Z'}.st (.norm {t with Z := List.replicate 3 true}.st) T →
      ExecLe (qp_m c) t.st (.norm {t with Z := List.replicate 3 true}.st) (T + 1) :=
    fun c t Z' T hz h => ExecLe.pop_same (b := true) (s := Z') (by simp [hz]) (by simpa using h)
  have hn : ∀ (c : Cmd) (t : hv_HS), t.Z = [] →
      ExecLe (qp_m c) t.st (.norm {t with Z := List.replicate 3 true}.st) 4 := fun c t hz =>
    (ExecLe.pop_nil (by simp [hz]) (qp_ex_P3 t)).cast (by simp [hz]) le_rfl
  match N, hZ with
  | 0, hZ => exact (hn _ s hZ).cast (by simp) (by omega)
  | 1, hZ =>
    exact (hm _ s [] _ (by simpa using hZ) (hn _ _ rfl)).cast (by simp) (by omega)
  | 2, hZ =>
    exact (hm _ s [true] _ (by simpa [List.replicate_succ] using hZ)
      (hm _ _ [] _ rfl (hn _ _ rfl))).cast (by simp) (by omega)
  | k + 3, hZ =>
    have h3 := qp_ex_P3 {s with Z := List.replicate k true}
    have e : {s with Z := List.replicate (max (k + 3) 3) true} =
        {{s with Z := List.replicate k true} with Z := true :: true :: true ::
          ({s with Z := List.replicate k true} : hv_HS).Z} := by
      simp [List.replicate_succ]
    have hb : ExecLe (qp_m (qp_m (qp_m qp_P3))) s.st
        (.norm {s with Z := List.replicate (max (k + 3) 3) true}.st) 7 := by
      rw [e]
      refine ExecLe.pop_same (b := true) (s := List.replicate (k + 2) true)
        (by simp [hZ, List.replicate_succ]) ?_
      rw [hv_u8]
      refine ExecLe.pop_same (b := true) (s := List.replicate (k + 1) true)
        (by simp [List.replicate_succ]) ?_
      rw [hv_u8]
      refine ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [List.replicate_succ]) ?_
      rw [hv_u8]
      exact h3.cast (by simp) (by omega)
    exact hb

/-! ## The cost rows -/

/-- The cost rows `i, …, i + k - 1` (all but the last). -/
def qp_rws (i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun j => List.replicate (j + 1) neg ++ [pos, sep]

theorem qp_rws_succ (i k : ℕ) :
    qp_rws i (k + 1) = List.replicate (i + 1) neg ++ [pos, sep] ++ qp_rws (i + 1) k := by
  simp [qp_rws, List.range'_succ]

theorem qp_flat (m : ℕ) (a : SatSym) : (List.replicate m [a]).flatten = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

def qp_body : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 7 11 10) (.seq (qp_emK [neg]) (dp_em [pos, sep])))

def qp_rowsL : Cmd := .loop (.pop 8 .brk qp_body qp_body)

theorem qp_ex_rowsL (Nb : ℕ) : ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ Nb →
    s.Z = List.replicate k true → s.Y = List.replicate i true → s.K = [] → s.T = [] →
    s.R = rv E →
    ExecLe qp_rowsL s.st
      (.norm {s with Z := [], Y := List.replicate (i + k) true, R := rv (E ++ qp_rws i k)}.st)
      (k * (9 * Nb + 23) + 2)
  | 0, i, s, E, _, hZ, hY, _, _, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hZ]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [qp_rws]) (by omega)
  | k + 1, i, s, E, hk, hZ, hY, hK, hT, hR => by
    set s1 : hv_HS := {s with Z := List.replicate k true}
    have h1 := ExecLe.push 7 true s1.st
    rw [hv_u7, hv_st7] at h1
    have h2 := hv_ex_copy (a := 7) (b := 11) (by decide) (by decide) (by decide)
      {s1 with Y := true :: s1.Y}.st (by simpa [s1] using hT)
    simp only [hv_st7, hv_st11, hv_u11] at h2
    have h3 := qp_ex_emK [neg] (i + 1)
      {s1 with Y := true :: s1.Y, K := true :: s1.Y ++ s1.K} E
      (by simp [s1, hY, hK, List.replicate_succ]) (by simpa [s1] using hR)
    have h4 := dp_ex_em [pos, sep] (E ++ (List.replicate (i + 1) [neg]).flatten)
      {s1 with Y := true :: s1.Y, K := [],
               R := rv (E ++ (List.replicate (i + 1) [neg]).flatten)} rfl
    have hp := h1.seq_norm (h2.seq_norm (h3.seq_norm h4))
    have ih := qp_ex_rowsL Nb k (i + 1)
      {s1 with Y := true :: s1.Y, K := [],
               R := rv (E ++ (List.replicate (i + 1) [neg]).flatten ++ [pos, sep])}
      (E ++ (List.replicate (i + 1) [neg]).flatten ++ [pos, sep]) (by omega) rfl
      (by simp [s1, hY, List.replicate_succ]) rfl (by simpa [s1] using hT) rfl
    have hb : ExecLe (.pop 8 .brk qp_body qp_body) s.st (.norm
        {s1 with Y := true :: s1.Y, K := [],
                 R := rv (E ++ (List.replicate (i + 1) [neg]).flatten ++ [pos, sep])}.st)
        (9 * Nb + 22) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by
          rw [hv_u8]
          refine hp.cast rfl ?_
          simp [s1, hY]; omega)
    refine (ExecLe.loop_norm hb ih).cast
      (congrArg (fun t : hv_HS => Res.norm t.st) ?_) (by rw [Nat.add_mul]; omega)
    have e1 : i + 1 + k = i + (k + 1) := by omega
    simp only [s1, qp_rws_succ, qp_flat, e1, List.append_assoc, hK]

/-- The header after the budget row: `zero^n sep`, then the `n` cost rows. -/
def qp_H (n : ℕ) : List SatSym :=
  List.replicate n zero ++ [sep] ++ qp_rws 0 (n - 1) ++ [pos, sep]

def qp_hdr : Cmd :=
  .seq (copyVia 4 8 10) (.seq qp_max (.seq (copyVia 8 11 10) (.seq (qp_emK [zero])
    (.seq (dp_em [sep]) (.seq (.pop 8 .skip .skip .skip) (.seq qp_rowsL
      (.seq (drain 7) (dp_em [pos, sep]))))))))

/-- The cost of the header. -/
def qp_Th (N : ℕ) : ℕ := 21 * N + 100 + (N + 3) * (9 * (N + 3) + 23)

theorem qp_sq {c d : Cmd} {s t t' : hv_HS} {r : Res} {T₁ T₂ : ℕ}
    (h1 : ExecLe c s.st (.norm t.st) T₁) (e : t = t') (h2 : ExecLe d t'.st r T₂) :
    ExecLe (.seq c d) s.st r (T₁ + T₂) := by subst e; exact h1.seq_norm h2

theorem qp_ex_hdr (N : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate N true)
    (hZ : s.Z = []) (hY : s.Y = []) (hK : s.K = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe qp_hdr s.st (.norm {s with R := rv (E ++ qp_H (max N 3))}.st) (qp_Th N) := by
  obtain ⟨n, hn⟩ : ∃ n, n = max N 3 := ⟨_, rfl⟩
  rw [← hn]
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8] at h1
  have h2 := qp_ex_max N {s with Z := s.N} hN
  rw [← hn] at h2
  have h3 := hv_ex_copy (a := 8) (b := 11) (by decide) (by decide) (by decide)
    ({s with Z := List.replicate n true} : hv_HS).st (by simpa)
  simp only [hv_st8, hv_st11, hv_u11] at h3
  have h4 := qp_ex_emK [zero] n {s with Z := List.replicate n true, K := List.replicate n true} E
    rfl hR
  have h5 := dp_ex_em [sep] (E ++ List.replicate n zero)
    {s with Z := List.replicate n true, K := [], R := rv (E ++ List.replicate n zero)} rfl
  have h6 : ExecLe (.pop 8 .skip .skip .skip)
      ({s with Z := List.replicate n true, K := [],
               R := rv (E ++ List.replicate n zero ++ [sep])} : hv_HS).st
      (.norm {s with Z := List.replicate (n - 1) true, K := [],
                     R := rv (E ++ List.replicate n zero ++ [sep])}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    rw [hv_st8, hv_u8]
    congr 2
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm, List.replicate_succ]; simp
  have h7 := qp_ex_rowsL n (n - 1) 0
    {s with Z := List.replicate (n - 1) true, K := [],
            R := rv (E ++ List.replicate n zero ++ [sep])}
    (E ++ List.replicate n zero ++ [sep]) (by omega) rfl (by simpa using hY) rfl
    (by simpa using hT) rfl
  have h8 := hv_ex_drain 7
    ({s with Z := [], K := [], Y := List.replicate (n - 1) true,
             R := rv (E ++ List.replicate n zero ++ [sep] ++ qp_rws 0 (n - 1))} : hv_HS).st
  simp only [hv_st7, hv_u7] at h8
  have h9 := dp_ex_em [pos, sep] (E ++ List.replicate n zero ++ [sep] ++ qp_rws 0 (n - 1))
    ({s with Z := [], K := [], Y := [],
             R := rv (E ++ List.replicate n zero ++ [sep] ++ qp_rws 0 (n - 1))} : hv_HS) rfl
  have hall := qp_sq h1 (by cases s; simp_all) (qp_sq h2 (by cases s; simp_all)
    (qp_sq h3 (by cases s; simp_all) (qp_sq h4 (by cases s; simp_all)
    (qp_sq h5 (by cases s; simp_all) (qp_sq h6 rfl (qp_sq h7 (by cases s; simp_all)
    (qp_sq h8 (by cases s; simp_all) h9)))))))
  refine hall.cast ?_ ?_
  · congr 1; cases s; simp_all [qp_H]
  · have hn3 : n ≤ N + 3 := by omega
    have : (n - 1) * (9 * n + 23) ≤ (N + 3) * (9 * (N + 3) + 23) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [qp_Th, hN, List.length_replicate, List.length_cons, List.length_nil]
    omega

/-! ## The program -/

/-- Everything after parsing: the budget row, the header, then the distance rows. -/
def qp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq (copyVia 4 5 10) (.seq (.push 6 true)
    (.seq (dp_em [sep]) (.seq qp_hdr tp_outL)))))

theorem qp_ex_main (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe qp_main (hv_s0 [] (enc rows)).st (.norm s.st)
      (18 * (enc rows).length + 10 * rows.length + 23 + qp_Th rows.length +
        rows.length * (dp_Pr rows rows.length + 1)) ∧
      s.R = rv ([sep] ++ qp_H (max rows.length 3) ++ tp_rows rows 0 rows.length) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc rows)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 [] (enc rows) with Q := enc rows}
    (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  set s2 : hv_HS := {hv_s0 [] (enc rows) with Q := [], N := List.replicate rows.length true}
  have h3 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s2.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h3
  have h4 := ExecLe.push 6 true {s2 with I := s2.N ++ s2.I}.st
  rw [hv_u6] at h4
  have h4' := dp_ex_em [sep] [] {s2 with I := s2.N ++ s2.I, X := true :: s2.X} (by simp [s2])
  have hh := qp_ex_hdr rows.length
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X, R := rv ([] ++ [sep])} ([] ++ [sep])
    rfl rfl rfl rfl rfl rfl
  have h5 := tp_ex_outL rows hsep rows.length 0
    {s2 with I := s2.N ++ s2.I, X := true :: s2.X,
             R := rv ([] ++ [sep] ++ qp_H (max rows.length 3))}
    ([] ++ [sep] ++ qp_H (max rows.length 3))
    (by omega) (by simp [s2]) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h4'.seq_norm
    (hh.seq_norm h5)))))
  refine ⟨_, hall.cast rfl ?_, by simp⟩
  have hl : (rows.flatMap (· ++ [sep])).length ≤ (enc rows).length := by
    simp only [enc, length_flatMap_ic]; omega
  have hsl := sum_length_le rows
  simp [s2]
  omega

/-- The reduction program. -/
def qp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) qp_main))

/-- The time bound. -/
def qp_Tred (L : ℕ) : ℕ := 2500 * (L + 2) ^ 4

theorem qp_cost_rows (m : ℕ) :
    ((List.range m).map (qcRow (m + 1))).flatMap (· ++ [sep]) = qp_rws 0 m := by
  rw [qp_rws, List.flatMap_map, List.range_eq_range']
  refine List.flatMap_congr fun i hi => ?_
  have : i + 1 < m + 1 := by simp [List.mem_range'] at hi; omega
  simp [qcRow, Nat.mod_eq_of_lt this]

theorem qp_out_eq (w : List SatSym) :
    [sep] ++ qp_H (max (clauses w).length 3) ++ tp_rows (clauses w) 0 (clauses w).length =
      qp_T w := by
  have ht := tp_out_eq w
  rw [tspI, List.flatMap_cons] at ht
  have ht' := List.append_cancel_left ht
  obtain ⟨m, hm⟩ : ∃ m, max (clauses w).length 3 = m + 1 := ⟨max (clauses w).length 3 - 1, by omega⟩
  rw [qp_T, hm, List.append_assoc, ht']
  simp only [List.flatMap_cons, List.flatMap_append, qp_H, show m + 1 - 1 = m by omega,
    List.range_succ, List.map_append, List.map_cons, List.map_nil, qp_cost_rows,
    qcRow, Nat.mod_self, List.replicate_zero]
  simp

theorem qp_exec_redCmd (x : Str) : ∃ σ', ExecLe qp_redCmd (init [x]).stk (.norm σ')
    (qp_Tred x.length) ∧ σ' 0 = ((qp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  obtain ⟨s, p4, hs⟩ := qp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    simp only [dp_Pr, dp_P, hv_Tsc_eq, htl, hen]
    have hb := dp_bound x.length (clauses w).length (trunc w).length
      ((clauses w).map List.length).sum (by omega) (by omega) (by omega)
    simp only [dp_Tred] at hb
    simp only [qp_Tred]
    set A := x.length + 2
    have hA : 2 ≤ A := by omega
    have hN : (clauses w).length ≤ A := by omega
    have h4 : 3 ≤ A ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hA 4)
    have hH : qp_Th (clauses w).length ≤ 400 * A ^ 4 := by
      unfold qp_Th
      have e : A ^ 4 = A * A * (A * A) := by ring
      have hAA : 4 ≤ A * A := by nlinarith
      have h2 : (clauses w).length + 3 ≤ 3 * A := by omega
      have h3 : ((clauses w).length + 3) * (9 * ((clauses w).length + 3) + 23) ≤
          (3 * A) * (27 * A + 23) := Nat.mul_le_mul h2 (by omega)
      rw [e]; nlinarith
    omega
  · rw [hv_st0, hs, qp_out_eq]; rfl

theorem qp_Tred_le (n : ℕ) : qp_Tred n ≤ tb 16 n := by
  unfold qp_Tred tb
  have h12 : 2 ^ 12 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
  have e : (n + 2) ^ 16 = (n + 2) ^ 12 * (n + 2) ^ 4 := by ring
  rw [e]
  have : 2500 ≤ (n + 2) ^ 12 := le_trans (by norm_num) h12
  exact Nat.mul_le_mul_right _ this

/-! ## The reduction -/

/-- **HAMILTONIAN CYCLE ≤ₚ QUADRATIC ASSIGNMENT** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `QAPI`. -/
theorem uham_le_qap_of (h : ∀ w, UHamLang w ↔ QAPLang (QAPI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHamLang QAPLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    qp_redCmd 0 16 (fun x => qp_T (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := qp_exec_redCmd x
      exact ⟨σ', h1.mono (qp_Tred_le _), h2⟩)
    qp_T (fun t => (congrArg qp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨qp_T, hc, fun w => (h w).trans (qp_T_iff w).symm⟩

end Pnp.Karp.QAP
