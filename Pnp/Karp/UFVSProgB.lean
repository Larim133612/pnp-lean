import Pnp.Karp.UFVSProgA

/-!
# UNDIRECTED FEEDBACK VERTEX SET, the program (part B): header and original rows

Layout `hv_HS` (`Pnp/Karp/HamVer.lean`); stack `1` holds `enc (kr :: rows)`.
* `ufp_hdL` reads the header row `kr` from `Q` and prints `zero ^ |kr| sep`;
* `ufp_outL` prints the rows `ufp_oRow rows n u` (`u < n`): row `u` of `rows` is row `u + 1` of
  `kr :: rows`, selected by the one-hot vector `X = dp_oh (u + 1)`; one scan `hv_scanP 6 7`
  per entry.
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The header -/

def ufp_hdB : Cmd :=
  .pop 3 .brk (.pop 3 (.halt false) (.seq (dp_em [sep]) .brk) (dp_em [zero]))
    (.pop 3 (.halt false) (dp_em [zero]) (dp_em [zero]))

/-- Print `zero ^ |kr| sep` for the first row `kr` of `Q`. -/
def ufp_hdL : Cmd := .loop ufp_hdB

theorem ufp_ex_hdL_nil (s : hv_HS) (hQ : s.Q = []) : ExecLe ufp_hdL s.st (.norm s.st) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hQ) (ExecLe.brk _))).cast rfl le_rfl

theorem ufp_ex_hdL : ∀ (kr rest : List SatSym) (s : hv_HS) (E : List SatSym), sep ∉ kr →
    s.Q = (kr ++ sep :: rest).flatMap ic → s.R = rv E →
    ExecLe ufp_hdL s.st
      (.norm {s with Q := rest.flatMap ic,
                     R := rv (E ++ (List.replicate kr.length zero ++ [sep]))}.st)
      (5 * kr.length + 6)
  | [], rest, s, E, _, hQ, hR => by
    have h1 := (dp_ex_em [sep] E {s with Q := rest.flatMap ic} hR).seq_norm
      (ExecLe.brk _)
    have hb : ExecLe ufp_hdB s.st
        (.brk {s with Q := rest.flatMap ic, R := rv (E ++ [sep])}.st) 6 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest.flatMap ic)
        (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := rest.flatMap ic) (by simp) ?_)
      simp only [Bool.false_eq_true, if_false, hv_u3]
      exact h1.cast (by simp) (by simp)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | x :: kr, rest, s, E, hk, hQ, hR => by
    have hx : x ≠ sep := fun e => hk (e ▸ List.mem_cons_self ..)
    have hk' : sep ∉ kr := fun e => hk (List.mem_cons_of_mem _ e)
    have h1 := dp_ex_em [zero] E {s with Q := (kr ++ sep :: rest).flatMap ic} hR
    have ih := ufp_ex_hdL kr rest
      {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero])} (E ++ [zero]) hk' rfl rfl
    have hb : ExecLe ufp_hdB s.st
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

/-! ## The original rows -/

theorem ufp_scan_eq (kr : List SatSym) (rows : List (List SatSym)) (u v : ℕ) :
    hv_goS (dp_oh v) (kr :: rows) (dp_oh (u + 1)) = isPos (ent rows u v) := by
  simp [dp_oh, hv_goS, dp_goS_oh, dp_anyHit_oh, ent]

/-- One entry `(u, v)` of `rows`. -/
def ufp_pair : Cmd := .seq (hv_scanP 6 7) (.seq dp_out (.push 7 false))

/-- The cost of one scan plus printing. -/
def ufp_P (L : List (List SatSym)) (Nb : ℕ) : ℕ :=
  5 * (enc L).length + 26 * Nb + hv_Tsc Nb L + 31

theorem ufp_ex_pair (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (u v : ℕ) (hc : dp_Cl (kr :: rows) s)
    (hX : s.X = dp_oh (u + 1)) (hY : s.Y = dp_oh v) (hu : u + 2 ≤ Nb) (hv : v < Nb)
    (hR : s.R = rv E) :
    ExecLe ufp_pair s.st
      (.norm {s with R := rv (E ++ [dp_sym (isPos (ent rows u v))]), Y := dp_oh (v + 1)}.st)
      (ufp_P (kr :: rows) Nb) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have hXl : s.X.length ≤ Nb := by rw [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by rw [hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 (kr :: rows) Nb s false hsep hM hQ hCC hG hT
    (by simp [hH, CookLevin.fl]) hRF hCT hXl hYl
  have e1 : ({s with H := CookLevin.fl (false || hv_goS s.Y (kr :: rows) s.X)} : hv_HS) =
      {s with H := CookLevin.fl (isPos (ent rows u v))} := by
    rw [hX, hY, ufp_scan_eq]; simp
  have h3 := dp_ex_out (isPos (ent rows u v)) {s with H := CookLevin.fl (isPos (ent rows u v))}
    E hR rfl
  have h4 := ExecLe.push 7 false
    ({s with H := [], R := rv (E ++ [dp_sym (isPos (ent rows u v))])} : hv_HS).st
  rw [hv_u7] at h4
  have h1' := h1.cast (congrArg (fun t : hv_HS => Res.norm t.st) e1) le_rfl
  refine (h1'.seq_norm (h3.seq_norm h4)).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [ufp_P, hM]; omega

/-- The entries `v, …, v + k - 1` of row `u` of `rows`. -/
def ufp_seg (rows : List (List SatSym)) (u v k : ℕ) : List SatSym :=
  (List.range' v k).map fun v => dp_sym (isPos (ent rows u v))

/-- The inner loop over `v`, counter `K`. -/
def ufp_inL : Cmd := .loop (.pop 11 .brk ufp_pair ufp_pair)

theorem ufp_ex_inL (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u + 2 ≤ Nb) :
    ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k ≤ Nb →
    s.K = List.replicate k true → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) →
    s.Y = dp_oh v → s.R = rv E →
    ExecLe ufp_inL s.st
      (.norm {s with R := rv (E ++ ufp_seg rows u v k), Y := dp_oh (v + k), K := []}.st)
      (k * (ufp_P (kr :: rows) Nb + 1) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [ufp_seg]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hR => by
    have hp := ufp_ex_pair kr rows Nb hsep {s with K := List.replicate k true} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hu (by omega) hR
    have ih := ufp_ex_inL kr rows Nb hsep u hu k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ [dp_sym (isPos (ent rows u v))]),
              Y := dp_oh (v + 1)} (E ++ [dp_sym (isPos (ent rows u v))]) (by omega) rfl
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl
    have hb : ExecLe (.pop 11 .brk ufp_pair ufp_pair) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ [dp_sym (isPos (ent rows u v))]),
                Y := dp_oh (v + 1)}.st) (ufp_P (kr :: rows) Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [ufp_seg, List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append,
      show v + 1 + k = v + (k + 1) by omega]

/-- One original row `u`. -/
def ufp_row : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq ufp_inL (.seq (drain 7)
    (.seq (dp_em [sep]) (.push 6 false)))))

/-- The cost of one row. -/
def ufp_Pr (L : List (List SatSym)) (n Nb : ℕ) : ℕ :=
  n * (ufp_P L Nb + 1) + 7 * n + 20

theorem ufp_ex_row (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u < rows.length) (s : hv_HS)
    (E : List SatSym) (hN : s.N = List.replicate rows.length true) (hK : s.K = [])
    (hYe : s.Y = []) (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1)) (hR : s.R = rv E) :
    ExecLe ufp_row s.st
      (.norm {s with R := rv (E ++ ufp_oRow rows rows.length u ++ [sep]),
                     X := dp_oh (u + 2)}.st)
      (ufp_Pr (kr :: rows) rows.length (rows.length + 1)) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := ufp_ex_inL kr rows (rows.length + 1) hsep u (by omega) rows.length 0
    {s with Y := [true], K := s.N ++ s.K} E (by omega)
    (by simp [hK, hN]) ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl hR
  have h4 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [],
            R := rv (E ++ ufp_seg rows u 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h4
  have h5 := dp_ex_em [sep] (E ++ ufp_seg rows u 0 rows.length)
    {s with Y := [], K := [],
            R := rv (E ++ ufp_seg rows u 0 rows.length)} rfl
  have h6 := ExecLe.push 6 false
    ({s with Y := [], K := [],
             R := rv (E ++ ufp_seg rows u 0 rows.length ++ [sep])} : hv_HS).st
  rw [hv_u6] at h6
  refine (h1.seq_norm (h2.seq_norm
    (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 1; cases s; simp_all [ufp_oRow, ufp_seg, dp_oh, List.range_eq_range']
  · simp only [ufp_Pr, hN, List.length_replicate, dp_length_oh]
    simp; omega

/-- The rows `u, …, u + k - 1`, each followed by `sep`. -/
def ufp_oRows (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap fun u => ufp_oRow rows rows.length u ++ [sep]

/-- The outer loop over `u`, counter `I`. -/
def ufp_outL : Cmd := .loop (.pop 5 .brk ufp_row ufp_row)

theorem ufp_ex_outL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) → s.R = rv E →
    ExecLe ufp_outL s.st
      (.norm {s with R := rv (E ++ ufp_oRows rows u k), X := dp_oh (u + k + 1), I := []}.st)
      (k * (ufp_Pr (kr :: rows) rows.length (rows.length + 1) + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [ufp_oRows]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hc, hX, hR => by
    have hp := ufp_ex_row kr rows hsep u (by omega)
      {s with I := List.replicate k true} E hN hK hY
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := ufp_ex_outL kr rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ ufp_oRow rows rows.length u ++ [sep]),
              X := dp_oh (u + 2)} (E ++ ufp_oRow rows rows.length u ++ [sep]) (by omega) rfl hN
      hK hY ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ rfl rfl
    have hb : ExecLe (.pop 5 .brk ufp_row ufp_row) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ ufp_oRow rows rows.length u ++ [sep]),
                X := dp_oh (u + 2)}.st) (ufp_Pr (kr :: rows) rows.length (rows.length + 1) + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [ufp_oRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k + 1 = u + (k + 1) + 1 by omega]

end Pnp.Karp.UFVS
