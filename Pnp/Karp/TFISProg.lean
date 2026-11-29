import Pnp.Karp.TFISProgB
import Pnp.Karp.UFVSProg

/-!
# The triangle-free INDEPENDENT SET reduction program: IS ≤ₚ triangle-free IS

`tfp_redCmd`, on the bit string `x` on stack `0`, prints `tfp_T w` (`w = dec2 x`) on stack `0`,
in the layout `hv_HS` (as the POKnap program `Pnp/Karp/POKnapProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`, `clauses w = kr :: rows`;
2. `tfp_hdL` prints `zero ^ |kr|` (or `zero` when there is no row at all);
3. `hv_cntL` counts the rows (`N`), `tfp_sqL` prints `zero ^ (n * n)`, then `sep`;
4. `tfp_eL` prints the `n` empty rows `sep ^ n`;
5. `tfp_toutL` prints the `n²` gadgets (`Pnp/Karp/TFISProgA.lean`, `TFISProgB.lean`).

For `clauses w = kr :: rows` the printed word is `TFI w` (`tfp_out_eq`); for `clauses w = []` it
is `[zero, sep]` (bound `1`, no vertex), a no-instance as `TFI w = []`.  So `is_le_tfis_of`
follows from `FunBridge.computable_of_cmd_code` (time bound `tb 17`).
-/

namespace Pnp.Karp.TFIS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap Pnp.Karp.IndSet

/-! ## The header `zero ^ |kr|` -/

def tfp_hdB : Cmd :=
  .pop 3 (.seq (dp_em [zero]) .brk) (.pop 3 (.halt false) .brk (dp_em [zero]))
    (.pop 3 (.halt false) (dp_em [zero]) (dp_em [zero]))

def tfp_hdL : Cmd := .loop tfp_hdB

theorem tfp_ex_hdL_nil (s : hv_HS) (E : List SatSym) (hQ : s.Q = []) (hR : s.R = rv E) :
    ExecLe tfp_hdL s.st (.norm {s with R := rv (E ++ [zero])}.st) 6 := by
  have h1 := (dp_ex_em [zero] E s hR).seq_norm (ExecLe.brk _)
  exact (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hQ) h1)).cast rfl (by simp)

theorem tfp_ex_hdL : ∀ (kr rest : List SatSym) (s : hv_HS) (E : List SatSym), sep ∉ kr →
    s.Q = (kr ++ sep :: rest).flatMap ic → s.R = rv E →
    ExecLe tfp_hdL s.st
      (.norm {s with Q := rest.flatMap ic, R := rv (E ++ List.replicate kr.length zero)}.st)
      (6 * kr.length + 6)
  | [], rest, s, E, _, hQ, hR => by
    have hb : ExecLe tfp_hdB s.st (.brk {s with Q := rest.flatMap ic}.st) 3 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest.flatMap ic)
        (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := rest.flatMap ic) (by simp) ?_)
      simp only [Bool.false_eq_true, if_false, hv_u3]
      exact (ExecLe.brk _).cast (by simp) le_rfl
    exact (ExecLe.loop_brk hb).cast (by congr 1; cases s; simp_all) (by simp)
  | x :: kr, rest, s, E, hk, hQ, hR => by
    have hx : x ≠ sep := fun e => hk (e ▸ List.mem_cons_self ..)
    have hk' : sep ∉ kr := fun e => hk (List.mem_cons_of_mem _ e)
    have h1 := dp_ex_em [zero] E {s with Q := (kr ++ sep :: rest).flatMap ic} hR
    have ih := tfp_ex_hdL kr rest
      {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero])}
      (E ++ [zero]) hk' rfl rfl
    have hb : ExecLe tfp_hdB s.st
        (.norm {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero])}.st) 5 := by
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [List.replicate_succ, List.append_assoc]

/-! ## The bound row `zero ^ (n * n)` and the empty rows -/

def tfp_sqB : Cmd := .seq (copyVia 4 8 10) pkp_zL

def tfp_sqL : Cmd := .loop (.pop 5 .brk tfp_sqB tfp_sqB)

theorem tfp_ex_sqL (n : ℕ) : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym),
    s.I = List.replicate k true → s.N = List.replicate n true → s.Z = [] → s.T = [] →
    s.R = rv E →
    ExecLe tfp_sqL s.st (.norm {s with I := [], R := rv (E ++ List.replicate (k * n) zero)}.st)
      (k * (10 * n + 7) + 2)
  | 0, s, E, hI, _, _, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hI, hN, hZ, hT, hR => by
    have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide)
      {s with I := List.replicate k true}.st (by simpa using hT)
    simp only [hv_st4, hv_st8, hv_u8] at h1
    have h2 := pkp_ex_zL n {s with I := List.replicate k true, Z := s.N ++ s.Z} E
      (by simp [hN, hZ]) hR
    have hb : ExecLe (.pop 5 .brk tfp_sqB tfp_sqB) s.st
        (.norm {s with I := List.replicate k true, R := rv (E ++ List.replicate n zero)}.st)
        (10 * n + 7) := by
      refine (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) ?_).cast rfl le_rfl
      rw [hv_u5]
      refine (h1.seq_norm h2).cast ?_ ?_
      · congr 1; cases s; simp_all
      · simp [hN]; omega
    have ih := tfp_ex_sqL n k {s with I := List.replicate k true, R := rv (E ++ List.replicate n zero)}
      (E ++ List.replicate n zero) rfl hN hZ hT rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by ring_nf; omega)
    simp [List.append_assoc, Nat.succ_mul, Nat.add_comm]

def tfp_eL : Cmd := .loop (.pop 5 .brk (dp_em [sep]) (dp_em [sep]))

theorem tfp_ex_eL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.I = List.replicate k true →
    s.R = rv E →
    ExecLe tfp_eL s.st (.norm {s with I := [], R := rv (E ++ List.replicate k sep)}.st)
      (5 * k + 2)
  | 0, s, E, hI, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hI, hR => by
    have h1 := dp_ex_em [sep] E {s with I := List.replicate k true} hR
    have hb : ExecLe (.pop 5 .brk (dp_em [sep]) (dp_em [sep])) s.st
        (.norm {s with I := List.replicate k true, R := rv (E ++ [sep])}.st) 4 :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp)
    have ih := tfp_ex_eL k {s with I := List.replicate k true, R := rv (E ++ [sep])}
      (E ++ [sep]) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp [List.replicate_succ, List.append_assoc]

/-! ## After the header -/

def tfp_post : Cmd :=
  .seq hv_cntL (.seq (copyVia 4 5 10) (.seq tfp_sqL (.seq (dp_em [sep]) (.seq (copyVia 4 5 10)
    (.seq tfp_eL (.seq (copyVia 4 5 10) (.seq (.push 6 true) (.seq (.push 6 false)
    tfp_toutL))))))))

/-- What is printed after the header. -/
def tfp_body (rows : List (List SatSym)) : List SatSym :=
  List.replicate (rows.length * rows.length) zero ++ ([sep] ++
    (List.replicate rows.length sep ++ tfp_pRows rows 0 rows.length))

/-- The cost after the header. -/
def tfp_Cp (L rows : List (List SatSym)) : ℕ :=
  3 * (rows.flatMap (· ++ [sep])).length + 2 + (5 * rows.length + 4 +
    (rows.length * (10 * rows.length + 7) + 2 + (3 + (5 * rows.length + 4 + (5 * rows.length + 2 +
    (5 * rows.length + 4 + (1 + (1 + (rows.length * (tfp_Ptr L rows + 1) + 2)))))))))

theorem tfp_ex_post (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (Mv : Str) (hM : rows = [] ∨ Mv = enc (kr :: rows))
    (E : List SatSym) :
    ∃ s : hv_HS, ExecLe tfp_post
      {hv_s0 (rv E) Mv with Q := (rows.flatMap (· ++ [sep])).flatMap ic}.st (.norm s.st)
      (tfp_Cp (kr :: rows) rows) ∧ s.R = rv (E ++ tfp_body rows) := by
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  set rest := rows.flatMap (· ++ [sep])
  set n := rows.length
  set s0 : hv_HS := {hv_s0 (rv E) Mv with Q := rest.flatMap ic}
  have h1 := hv_ex_cntL rest s0 rfl
  rw [hv_count_sep rows hrs] at h1
  set s1 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h1' : ExecLe hv_cntL s0.st (.norm s1.st) (3 * rest.length + 2) :=
    h1.cast (by simp [s1, s0, n]) le_rfl
  have h2 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s1.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h2
  have h3 := tfp_ex_sqL n n {s1 with I := s1.N ++ s1.I} E (by simp [s1, s0]) rfl rfl rfl rfl
  have h4 := dp_ex_em [sep] (E ++ List.replicate (n * n) zero)
    {s1 with I := [], R := rv (E ++ List.replicate (n * n) zero)} rfl
  set s4 : hv_HS := {s1 with I := [], R := rv (E ++ List.replicate (n * n) zero ++ [sep])}
  have h5 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s4.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h5
  have h6 := tfp_ex_eL n {s4 with I := s4.N ++ s4.I}
    (E ++ List.replicate (n * n) zero ++ [sep]) (by simp [s4, s1, s0]) rfl
  set E6 := E ++ List.replicate (n * n) zero ++ [sep] ++ List.replicate n sep
  set s6 : hv_HS := {s4 with I := [], R := rv E6}
  have h7 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s6.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h7
  have h8 := ExecLe.push 6 true {s6 with I := s6.N ++ s6.I}.st
  rw [hv_u6] at h8
  have h9 := ExecLe.push 6 false {s6 with I := s6.N ++ s6.I, X := true :: s6.X}.st
  rw [hv_u6] at h9
  set s9 : hv_HS := {s6 with I := s6.N ++ s6.I, X := false :: true :: s6.X}
  have h10 : ∃ s' : hv_HS, ExecLe tfp_toutL s9.st (.norm s'.st)
      (n * (tfp_Ptr (kr :: rows) rows + 1) + 2) ∧ s'.R = rv (E6 ++ tfp_pRows rows 0 n) := by
    by_cases hr : rows = []
    · refine ⟨s9, pkp_ex_I0 tfp_trow s9 (by simp [s9, s6, s4, s1, s0, n, hr]) |>.cast rfl
        (by omega), ?_⟩
      simp [s9, s6, hr, tfp_pRows, n]
    · have hMv : Mv = enc (kr :: rows) := hM.resolve_left hr
      exact ⟨_, tfp_ex_toutL kr rows hsep n 0 s9 E6 (by omega) (by simp [s9, s6, s4, s1, s0])
        rfl rfl rfl ⟨⟨hMv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl
        (by simp [s9, s6, s4, s1, s0]) rfl, rfl⟩
  obtain ⟨s', h10, hs'⟩ := h10
  have hall := h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm h10))))))))
  refine ⟨s', hall.cast rfl ?_, ?_⟩
  · simp only [tfp_Cp, s9, s6, s4, s1, s0, List.length_replicate, List.length_append,
      List.length_nil, Nat.add_zero, List.length_singleton]
    simp only [rest, n]
    omega
  · rw [hs']; simp [E6, tfp_body, List.append_assoc]; rfl

/-! ## The whole program -/

def tfp_main : Cmd := .seq (copyVia 1 3 10) (.seq tfp_hdL tfp_post)

/-- The printed word of the rows. -/
def tfp_out : List (List SatSym) → List SatSym
  | [] => [zero] ++ tfp_body []
  | kr :: rows => List.replicate kr.length zero ++ tfp_body rows

/-- The printed word. -/
def tfp_T (w : List SatSym) : List SatSym := tfp_out (clauses w)

theorem tfp_rep_nil_sep (n : ℕ) :
    (List.replicate n ([] : List SatSym)).flatMap (· ++ [sep]) = List.replicate n sep := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem tfp_out_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) : tfp_out (kr :: rows) = TFI w := by
  unfold TFI
  rw [h]
  simp only [tfp_out, tfp_body, tfp_pRows_eq, List.flatMap_cons, List.flatMap_append,
    tfp_rep_nil_sep, List.flatMap_assoc, List.replicate_add, List.append_assoc]

theorem tfp_lang (w : List SatSym) : TFISLang (tfp_T w) ↔ TFISLang (TFI w) := by
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · have e1 : tfp_T w = [zero, sep] := by
      simp [tfp_T, hc, tfp_out, tfp_body, tfp_pRows]
    have e2 : TFI w = [] := by simp [TFI, hc]
    rw [e1, e2]
    have c1 : clauses [zero, sep] = [[zero]] := rfl
    have c2 : clauses ([] : List SatSym) = [] := rfl
    simp only [TFISLang, ISLang, c1, c2, and_false, iff_false, not_and]
    rintro - ⟨S, hS, hlt, -⟩
    rcases Finset.card_pos.1 (by simpa using hS) with ⟨i, hi⟩
    exact absurd (hlt i hi) (by simp)
  · rw [tfp_T, hc, tfp_out_eq w kr rows hc]

theorem tfp_PT_bd (L rows : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hr : rows.length = n) (hn : n + 1 ≤ (enc L).length + 2) :
    tfp_PT L rows ≤ 230 * (((enc L).length + 2) * ((enc L).length + 2)) := by
  have h1 := pkp_Pt_bd L n hl hn
  simp only [pkp_Pt] at h1
  simp only [tfp_PT, tfp_Pt, hr]
  generalize hA : (enc L).length + 2 = A at h1 hn
  have hA2 : 2 ≤ A := by omega
  have := Nat.mul_le_mul hn hn
  nlinarith [Nat.mul_le_mul hA2 hA2]

theorem tfp_Ptr_bd (L rows : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hr : rows.length = n) (hn : n + 1 ≤ (enc L).length + 2) :
    tfp_Ptr L rows + 1 ≤ 240 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := tfp_PT_bd L rows n hl hr hn
  simp only [tfp_Ptr, hr]
  generalize hA : (enc L).length + 2 = A at h1 hn
  have hA2 : 2 ≤ A := by omega
  have := Nat.mul_le_mul (show n ≤ A by omega)
    (show tfp_PT L rows + 1 ≤ 230 * (A * A) + 1 by omega)
  have h3 : 15 * A + 41 ≤ 10 * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2, Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  have e : A * (230 * (A * A) + 1) = 230 * (A * (A * A)) + A := by ring
  omega

theorem tfp_bd (E k r n Ptr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPtr : Ptr + 1 ≤ 240 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (6 * k + 6 + (3 * r + 2 + (5 * n + 4 + (n * (10 * n + 7) + 2 + (3 +
      (5 * n + 4 + (5 * n + 2 + (5 * n + 4 + (1 + (1 + (n * (Ptr + 1) + 2))))))))))) ≤
    UFVS.ufp_B (E + 2) := by
  unfold UFVS.ufp_B
  generalize hA : E + 2 = A at hPtr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPtr
  have m2 := Nat.mul_le_mul (show n ≤ A by omega) (show 10 * n + 7 ≤ 20 * A by omega)
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (240 * (A * (A * A))) = 240 * (A * (A * (A * A))) := by ring
  have hm2 : A * (20 * A) = 20 * (A * A) := by ring
  have h2 : A * A ≤ A * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2]
  have h4 : 60 * A ≤ A * (A * (A * A)) + 60 * (A * A) := by nlinarith
  rw [e4]
  omega

theorem tfp_ex_main (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe tfp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧ s.R = rv (tfp_out L) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc L)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  rcases L with _ | ⟨kr, rows⟩
  · have h2 := tfp_ex_hdL_nil {hv_s0 [] (enc []) with Q := enc []} [] rfl rfl
    obtain ⟨s, h3, hs⟩ := tfp_ex_post [] [] (by simp) (enc []) (Or.inl rfl) ([] ++ [zero])
    have h3' : ExecLe tfp_post {hv_s0 [] (enc []) with Q := enc [], R := rv ([] ++ [zero])}.st
        (.norm s.st) (tfp_Cp [[]] []) := h3.cast rfl le_rfl
    refine ⟨s, (h1.seq_norm (h2.seq_norm h3')).cast rfl ?_, ?_⟩
    · simp [UFVS.ufp_B, tfp_Cp, tfp_Ptr, enc]
    · rw [hs]; rfl
  · have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
    have hkr : sep ∉ kr := hsep kr List.mem_cons_self
    set rest := rows.flatMap (· ++ [sep])
    have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
    have h2 := tfp_ex_hdL kr rest {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} []
      hkr hencL rfl
    obtain ⟨s, h3, hs⟩ := tfp_ex_post kr rows hsep (enc (kr :: rows)) (Or.inr rfl)
      ([] ++ List.replicate kr.length zero)
    have h3' : ExecLe tfp_post
        {hv_s0 [] (enc (kr :: rows)) with
          Q := rest.flatMap ic, R := rv ([] ++ List.replicate kr.length zero)}.st
        (.norm s.st) (tfp_Cp (kr :: rows) rows) := h3.cast rfl le_rfl
    refine ⟨s, (h1.seq_norm (h2.seq_norm h3')).cast rfl ?_, ?_⟩
    · have hsl := sum_length_le rows
      have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
        rw [hencL, length_flatMap_ic]; simp; omega
      have hrl : rest.length = (rows.map List.length).sum + rows.length := by
        simp only [rest]; omega
      have hb := tfp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
        (tfp_Ptr (kr :: rows) rows) hE (by omega)
        (tfp_Ptr_bd (kr :: rows) rows rows.length rfl rfl (by omega))
      simp only [tfp_Cp]
      omega
    · rw [hs]; simp [tfp_out]

/-- The reduction program. -/
def tfp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) tfp_main))

theorem tfp_exec_redCmd (x : Str) : ∃ σ', ExecLe tfp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((tfp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  obtain ⟨s, p4, hs⟩ := tfp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs]; rfl

/-- **INDEPENDENT SET ≤ₚ triangle-free INDEPENDENT SET** (official polynomial-time many-one
reducibility), given the correctness of the reduction instance `TFI`. -/
theorem is_le_tfis_of (h : ∀ x, ISLang x ↔ TFISLang (TFI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) ISLang TFISLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    tfp_redCmd 0 17 (fun x => tfp_T (FunBridge.dec2 x))
    (fun x => tfp_exec_redCmd x)
    tfp_T (fun t => (congrArg tfp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨tfp_T, hc, fun x => (h x).trans (tfp_lang x).symm⟩

end Pnp.Karp.TFIS
