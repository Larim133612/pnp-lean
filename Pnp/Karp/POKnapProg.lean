import Pnp.Karp.POKnapProgC
import Pnp.Karp.UFVSProg

/-!
# The PARTIALLY ORDERED KNAPSACK reduction program: CLIQUE ≤ₚ PARTIALLY ORDERED KNAPSACK

`pkp_redCmd`, on the bit string `x` on stack `0`, prints `pkp_T w` (`w = dec2 x`) on stack `0`,
in the layout `hv_HS` of the HAMILTONIAN CYCLE verifier (as the UNDIRECTED FVS program
`Pnp/Karp/UFVSProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`, `clauses w = kr :: rows`;
2. `pkp_hdL` prints `zero ^ J sep` (`J = |kr|`, counted into `P`), `pkp_triL` prints
   `zero ^ (J (J + 1) / 2)`, then `sep` (`Pnp/Karp/POKnapProgA.lean`);
3. `hv_cntL` counts the rows (`N`, `n` in unary), `pkp_vL` prints the `n` vertex items;
4. `pkp_toutL` prints the `n²` pair items (`Pnp/Karp/POKnapProgB.lean`, `POKnapProgC.lean`).

For `clauses w = kr :: rows` the printed word is `POKI w` (`pkp_out_eq`); for `clauses w = []` it
is `[sep]`, also a no-instance.  So `clique_le_pok_of` follows from
`FunBridge.computable_of_cmd_code` (time bound `tb 17`).
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Everything after parsing. -/
def pkp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq pkp_hdL (.seq pkp_triL (.seq (dp_em [sep]) (.seq (drain 13)
    (.seq hv_cntL (.seq (copyVia 4 5 10) (.seq pkp_vL (.seq (copyVia 4 5 10)
    (.seq (.push 6 true) (.seq (.push 6 false) pkp_toutL))))))))))

/-- The printed word of the rows. -/
def pkp_out : List (List SatSym) → List SatSym
  | [] => [sep]
  | kr :: rows => (List.replicate kr.length zero ++ [sep]) ++
      ((List.replicate (pkp_tr kr.length - pkp_tr 0) zero ++ [sep]) ++
      ((List.replicate rows.length pkp_vtx).flatten ++ pkp_pRows rows 0 rows.length))

/-- The printed word. -/
def pkp_T (w : List SatSym) : List SatSym := pkp_out (clauses w)

theorem pkp_vtx_eq (n : ℕ) : (List.replicate n pkp_vtx).flatten =
    ((List.range n).flatMap (fun _ => [[zero], [zero], ([] : List SatSym)])).flatMap
      (· ++ [sep]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_append]
    simp [pkp_vtx]

theorem pkp_out_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) : pkp_out (kr :: rows) = POKI w := by
  unfold POKI
  rw [h]
  simp only [pkp_out, pkItems, List.flatMap_cons, List.flatMap_append, pkp_vtx_eq,
    pkp_pRows_eq, List.flatMap_assoc, pkp_tr, Nat.zero_mul, Nat.zero_div, Nat.sub_zero,
    List.append_assoc]

theorem pkp_lang (w : List SatSym) : POKLang (pkp_T w) ↔ POKLang (POKI w) := by
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · have e1 : pkp_T w = [sep] := by simp [pkp_T, hc, pkp_out]
    have e2 : POKI w = [] := by simp [POKI, hc]
    rw [e1, e2]
    simp [POKLang, clauses, clausesAux]
  · rw [pkp_T, hc, pkp_out_eq w kr rows hc]

theorem pkp_ex_I0 (c : Cmd) (s : hv_HS) (hI : s.I = []) :
    ExecLe (.loop (.pop 5 .brk c c)) s.st (.norm s.st) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast rfl le_rfl

theorem pkp_Pt_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    pkp_Pt L (n + 1) ≤ 200 * (((enc L).length + 2) * ((enc L).length + 2)) := by
  have hS : (L.map List.length).sum ≤ (enc L).length := by
    have := sum_length_le L
    simp only [enc, length_flatMap_ic]; omega
  simp only [pkp_Pt, pkp_Pe, UFVS.ufp_P, hv_Tsc_eq, hl]
  generalize (enc L).length = E at hS hn ⊢
  generalize (L.map List.length).sum = S at hS ⊢
  have := Nat.mul_le_mul hn hn
  nlinarith

theorem pkp_Ptr_bd (L : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hn : n + 1 ≤ (enc L).length + 2) :
    pkp_Ptr L n (n + 1) + 1 ≤ 210 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := pkp_Pt_bd L n hl hn
  generalize hA : (enc L).length + 2 = A at h1 hn
  have hA2 : 2 ≤ A := by omega
  have := Nat.mul_le_mul (show n ≤ A by omega)
    (show pkp_Pt L (n + 1) + 1 ≤ 200 * (A * A) + 1 by omega)
  have h3 : 15 * A + 41 ≤ 10 * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2, Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  have e : A * (200 * (A * A) + 1) = 200 * (A * (A * A)) + A := by ring
  simp only [pkp_Ptr]; omega

theorem pkp_bd (E k r n Ptr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPtr : Ptr + 1 ≤ 210 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (7 * k + 6 + (k * (10 * (0 + k) + 20) + 2 + (2 * 1 + 1 + (2 * k + 2 +
      (3 * r + 2 + (5 * n + 4 + (13 * n + 2 + (5 * n + 4 + (1 + (1 + (n * (Ptr + 1) + 2))))))))))) ≤
    UFVS.ufp_B (E + 2) := by
  unfold UFVS.ufp_B
  generalize hA : E + 2 = A at hPtr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPtr
  have m2 := Nat.mul_le_mul (show k ≤ A by omega) (show 10 * (0 + k) + 20 ≤ 20 * A by omega)
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (210 * (A * (A * A))) = 210 * (A * (A * (A * A))) := by ring
  have hm2 : A * (20 * A) = 20 * (A * A) := by ring
  have h2 : A * A ≤ A * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2]
  have h4 : 60 * A ≤ A * (A * (A * A)) + 60 * (A * A) := by nlinarith
  rw [e4]
  omega

theorem pkp_ex_main_nil :
    ∃ s : hv_HS, ExecLe pkp_main (hv_s0 [] (enc [])).st (.norm s.st) (UFVS.ufp_B 2) ∧
      s.R = rv (pkp_out []) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc [])).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := pkp_ex_hdL_nil {hv_s0 [] (enc []) with Q := enc []} rfl
  have h3 := pkp_ex_triL 0 0 {hv_s0 [] (enc []) with Q := enc []} [] rfl rfl rfl rfl rfl
  simp only [List.replicate_zero, Nat.add_zero, Nat.sub_self, List.append_nil] at h3
  have h4 := dp_ex_em [sep] [] {hv_s0 [] (enc []) with Q := enc [], P := [], F := []} rfl
  have h5 := hv_ex_drain 13
    ({hv_s0 [] (enc []) with Q := enc [], P := [], F := [], R := rv ([] ++ [sep])} : hv_HS).st
  rw [hv_u13] at h5
  set s5 : hv_HS := {hv_s0 [] (enc []) with Q := enc [], P := [], F := [], R := rv ([] ++ [sep])}
  have h6 := hv_ex_cntL [] s5 rfl
  simp only [List.count_nil, List.replicate_zero, List.nil_append] at h6
  set s6 : hv_HS := {s5 with Q := [], N := s5.N}
  have h7 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s6.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h7
  have h8 := pkp_ex_I0 (dp_em pkp_vtx) {s6 with I := s6.N ++ s6.I} rfl
  have h9 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {s6 with I := s6.N ++ s6.I}.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h9
  have h10 := ExecLe.push 6 true {s6 with I := s6.N ++ (s6.N ++ s6.I)}.st
  rw [hv_u6] at h10
  have h11 := ExecLe.push 6 false {s6 with I := s6.N ++ (s6.N ++ s6.I), X := true :: s6.X}.st
  rw [hv_u6] at h11
  have h12 := pkp_ex_I0 pkp_trow
    {s6 with I := s6.N ++ (s6.N ++ s6.I), X := false :: true :: s6.X} rfl
  have hall := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · simp [UFVS.ufp_B, s6, s5, enc]
  · simp [s6, s5, pkp_out]

theorem pkp_ex_main (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe pkp_main (hv_s0 [] (enc (kr :: rows))).st (.norm s.st)
      (UFVS.ufp_B ((enc (kr :: rows)).length + 2)) ∧ s.R = rv (pkp_out (kr :: rows)) := by
  set rest := rows.flatMap (· ++ [sep])
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  have hkr : sep ∉ kr := hsep kr List.mem_cons_self
  have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) (hv_s0 [] (enc (kr :: rows))).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := pkp_ex_hdL kr rest {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} []
    hkr hencL rfl
  set H1 := List.replicate kr.length zero ++ [sep]
  set s2 : hv_HS := {hv_s0 [] (enc (kr :: rows)) with
    Q := rest.flatMap ic, P := List.replicate kr.length true, R := rv ([] ++ H1)}
  have h2' : ExecLe pkp_hdL {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)}.st (.norm s2.st)
      (7 * kr.length + 6) := h2.cast (by simp [s2]) le_rfl
  have h3 := pkp_ex_triL kr.length 0 s2 ([] ++ H1) rfl rfl rfl rfl rfl
  set H2 := List.replicate (pkp_tr (0 + kr.length) - pkp_tr 0) zero
  have h4 := dp_ex_em [sep] ([] ++ H1 ++ H2)
    {s2 with P := [], F := List.replicate (0 + kr.length) true, R := rv ([] ++ H1 ++ H2)} rfl
  simp only at h4
  set s4 : hv_HS :=
    {s2 with P := [], F := List.replicate (0 + kr.length) true, R := rv ([] ++ H1 ++ H2 ++ [sep])}
  have h5 := hv_ex_drain 13 s4.st
  rw [hv_u13] at h5
  set s5 : hv_HS := {s2 with P := [], F := [], R := rv ([] ++ H1 ++ H2 ++ [sep])}
  have h5' : ExecLe (drain 13) s4.st (.norm s5.st) (2 * kr.length + 2) :=
    h5.cast (by simp [s5, s4]) (by simp [s4])
  have h6 := hv_ex_cntL rest s5 rfl
  rw [hv_count_sep rows hrs] at h6
  set s6 : hv_HS := {s5 with Q := [], N := List.replicate rows.length true}
  have h6' : ExecLe hv_cntL s5.st (.norm s6.st) (3 * rest.length + 2) :=
    h6.cast (by simp [s6, s5, s2]) le_rfl
  have h7 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s6.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h7
  have h8 := pkp_ex_vL rows.length {s6 with I := s6.N ++ s6.I} ([] ++ H1 ++ H2 ++ [sep])
    (by simp [s6, s5, s2]) rfl
  set V := (List.replicate rows.length pkp_vtx).flatten
  set s8 : hv_HS := {s6 with I := [], R := rv ([] ++ H1 ++ H2 ++ [sep] ++ V)}
  have h9 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s8.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h9
  have h10 := ExecLe.push 6 true {s8 with I := s8.N ++ s8.I}.st
  rw [hv_u6] at h10
  have h11 := ExecLe.push 6 false {s8 with I := s8.N ++ s8.I, X := true :: s8.X}.st
  rw [hv_u6] at h11
  set s11 : hv_HS := {s8 with I := s8.N ++ s8.I, X := false :: true :: s8.X}
  have h12 := pkp_ex_toutL kr rows hsep rows.length 0 s11 ([] ++ H1 ++ H2 ++ [sep] ++ V)
    (by omega) (by simp [s11, s8, s6]) rfl rfl rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hall := h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4.seq_norm (h5'.seq_norm (h6'.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · have hsl := sum_length_le rows
    have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
      rw [hencL, length_flatMap_ic]; simp; omega
    have hrl : rest.length = (rows.map List.length).sum + rows.length := by simp only [rest]; omega
    simp only [s11, s8, s6, s5, s2, List.length_replicate, List.length_singleton]
    have hb := pkp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
      (pkp_Ptr (kr :: rows) rows.length (rows.length + 1)) hE (by omega)
      (pkp_Ptr_bd (kr :: rows) rows.length rfl (by omega))
    omega
  · simp [pkp_out, H1, H2, V, s11, s8, s6, s5, s2, List.append_assoc]

theorem pkp_ex_main_all (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe pkp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧ s.R = rv (pkp_out L) := by
  rcases L with _ | ⟨kr, rows⟩
  · exact pkp_ex_main_nil
  · exact pkp_ex_main kr rows hsep

/-- The reduction program. -/
def pkp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) pkp_main))

theorem pkp_exec_redCmd (x : Str) : ∃ σ', ExecLe pkp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((pkp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := pkp_ex_main_all (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs]; rfl

/-- **CLIQUE ≤ₚ PARTIALLY ORDERED KNAPSACK** (official polynomial-time many-one reducibility),
given the correctness of the reduction instance `POKI`. -/
theorem clique_le_pok_of (h : ∀ x, CliqueLang x ↔ POKLang (POKI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) CliqueLang POKLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    pkp_redCmd 0 17 (fun x => pkp_T (FunBridge.dec2 x))
    (fun x => pkp_exec_redCmd x)
    pkp_T (fun t => (congrArg pkp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨pkp_T, hc, fun x => (h x).trans (pkp_lang x).symm⟩

end Pnp.Karp.POKnap
