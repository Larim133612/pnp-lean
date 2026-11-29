import Pnp.Karp.IndMatchRedA
import Pnp.Karp.BipDSProgA

/-!
# INDUCED MATCHING, the reduction program (part A): the rows `u < n`

Layout `hv_HS` (`Pnp/Karp/HamVer.lean`), as the bipartite DOMINATING SET program
(`Pnp/Karp/BipDSProgA.lean`); stack `1` holds `enc (kr :: rows)`, row `u` is selected by
`X = dp_oh (u + 1)`.  Row `u < n` is printed as: for `v < n` the symbol `pos` iff the entry
`(u, v)` of `rows` is `pos` (one scan; else `zero`), then for `v < n` the symbol `pos` iff
`v = u` (the diagonal stack `Z = (dp_oh u).drop v`), then `sep`.
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham
  Pnp.Karp.BipDS
open Pnp.Karp.Clique

/-! ## One entry of each half -/

def imp_p1 : Cmd := .seq (hv_scanP 6 7) (.seq dp_out (.push 7 false))

/-- The printed adjacency bit `(u, v)`. -/
def imp_a (rows : List (List SatSym)) (u v : ℕ) : Bool := isPos ((rows.getD u []).getD v zero)

theorem imp_ex_p1 (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (E : List SatSym) (u v : ℕ)
    (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1)) (hY : s.Y = dp_oh v)
    (hu : u + 2 ≤ Nb) (hv : v + 2 ≤ Nb) (hR : s.R = rv E) :
    ExecLe imp_p1 s.st
      (.norm {s with R := rv (E ++ [dp_sym (imp_a rows u v)]), Y := dp_oh (v + 1)}.st)
      (bdp_P (kr :: rows) Nb) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have hXl : s.X.length ≤ Nb := by simp only [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by simp only [hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 (kr :: rows) Nb s false hsep hM hQ hCC hG hT
    (by simpa [CookLevin.fl] using hH) hRF hCT hXl hYl
  have e1 : hv_goS s.Y (kr :: rows) s.X = imp_a rows u v := by
    rw [hX, hY, bdp_scan_eq]; rfl
  rw [e1, Bool.false_or] at h1
  have h3 := dp_ex_out (imp_a rows u v) {s with H := CookLevin.fl (imp_a rows u v)} E hR rfl
  have h4 := ExecLe.push 7 false
    ({s with H := [], R := rv (E ++ [dp_sym (imp_a rows u v)])} : hv_HS).st
  rw [hv_u7] at h4
  refine (h1.seq_norm (h3.seq_norm h4)).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [bdp_P, hM]; omega

def imp_p2 : Cmd := .seq bdp_dg dp_out

theorem imp_ex_p2 (s : hv_HS) (E : List SatSym) (u v : ℕ) (hZ : s.Z = (dp_oh u).drop v)
    (hH : s.H = []) (hR : s.R = rv E) :
    ExecLe imp_p2 s.st
      (.norm {s with R := rv (E ++ [dp_sym (decide (v = u))]),
                     Z := (dp_oh u).drop (v + 1)}.st) 8 := by
  have h0 := bdp_ex_dg s u v hZ hH
  have h1 := dp_ex_out (decide (v = u))
    {s with Z := (dp_oh u).drop (v + 1), H := CookLevin.fl (decide (v = u))} E hR rfl
  exact (h0.seq_norm h1).cast (by congr 1; cases s; simp_all) (by omega)

/-! ## The inner loops -/

/-- The adjacency bits `v, …, v + k - 1` of row `u`. -/
def imp_seg1 (rows : List (List SatSym)) (u v k : ℕ) : List SatSym :=
  (List.range' v k).map fun v => dp_sym (imp_a rows u v)

/-- The diagonal bits `v, …, v + k - 1` of row `u`. -/
def imp_seg2 (u v k : ℕ) : List SatSym :=
  (List.range' v k).map fun v => dp_sym (decide (v = u))

def imp_inL1 : Cmd := .loop (.pop 11 .brk imp_p1 imp_p1)

theorem imp_ex_inL1 (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u + 2 ≤ Nb) :
    ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k + 1 ≤ Nb →
    s.K = List.replicate k true → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) →
    s.Y = dp_oh v → s.R = rv E →
    ExecLe imp_inL1 s.st
      (.norm {s with R := rv (E ++ imp_seg1 rows u v k), Y := dp_oh (v + k), K := []}.st)
      (k * (bdp_P (kr :: rows) Nb + 1) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [imp_seg1]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hR => by
    have hp := imp_ex_p1 kr rows Nb hsep {s with K := List.replicate k true} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hu (by omega) hR
    have ih := imp_ex_inL1 kr rows Nb hsep u hu k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ [dp_sym (imp_a rows u v)]),
              Y := dp_oh (v + 1)}
      (E ++ [dp_sym (imp_a rows u v)]) (by omega) rfl
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl
    have hb : ExecLe (.pop 11 .brk imp_p1 imp_p1) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ [dp_sym (imp_a rows u v)]),
                Y := dp_oh (v + 1)}.st)
        (bdp_P (kr :: rows) Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [imp_seg1, List.range'_succ, List.map_cons, List.append_assoc,
      List.singleton_append, show v + 1 + k = v + (k + 1) by omega]

def imp_inL2 : Cmd := .loop (.pop 11 .brk imp_p2 imp_p2)

theorem imp_ex_inL2 (u : ℕ) :
    ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym),
    s.K = List.replicate k true → s.H = [] → s.Z = (dp_oh u).drop v → s.R = rv E →
    ExecLe imp_inL2 s.st
      (.norm {s with R := rv (E ++ imp_seg2 u v k), Z := (dp_oh u).drop (v + k), K := []}.st)
      (k * 9 + 2)
  | 0, v, s, E, hK, _, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [imp_seg2]) (by omega)
  | k + 1, v, s, E, hK, hH, hZ, hR => by
    have hp := imp_ex_p2 {s with K := List.replicate k true} E u v hZ hH hR
    have ih := imp_ex_inL2 u k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ [dp_sym (decide (v = u))]),
              Z := (dp_oh u).drop (v + 1)}
      (E ++ [dp_sym (decide (v = u))]) rfl hH rfl rfl
    have hb : ExecLe (.pop 11 .brk imp_p2 imp_p2) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ [dp_sym (decide (v = u))]),
                Z := (dp_oh u).drop (v + 1)}.st) 9 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [imp_seg2, List.range'_succ, List.map_cons, List.append_assoc,
      List.singleton_append, show v + 1 + k = v + (k + 1) by omega]

/-! ## One row -/

def imp_row : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq imp_inL1 (.seq (drain 7)
    (.seq (copyVia 4 11 10) (.seq (copyVia 6 8 10) (.seq (.pop 8 .skip .skip .skip)
    (.seq imp_inL2 (.seq (drain 8) (.seq (dp_em [sep]) (.push 6 false))))))))))

/-- The printed row `u`. -/
def imp_oRow (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  imp_seg1 rows u 0 rows.length ++ imp_seg2 u 0 rows.length ++ [sep]

/-- The cost of one row. -/
def imp_Pr (L : List (List SatSym)) (n : ℕ) : ℕ :=
  n * (bdp_P L (n + 1) + 1) + 60 * n + 60

theorem imp_ex_row (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u < rows.length) (s : hv_HS)
    (E : List SatSym) (hN : s.N = List.replicate rows.length true) (hK : s.K = [])
    (hYe : s.Y = []) (hZe : s.Z = []) (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1))
    (hR : s.R = rv E) :
    ExecLe imp_row s.st
      (.norm {s with R := rv (E ++ imp_oRow rows u), X := dp_oh (u + 2)}.st)
      (imp_Pr (kr :: rows) rows.length) := by
  have hT := hc.hT
  have h1 : ExecLe (.push 7 true) s.st (.norm ({s with Y := [true]} : hv_HS).st) 1 :=
    (ExecLe.push 7 true _).cast (by rw [hv_st7, hv_u7]; simp [hYe]) le_rfl
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    ({s with Y := [true]} : hv_HS).st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := imp_ex_inL1 kr rows (rows.length + 1) hsep u (by omega) rows.length 0
    ({s with Y := [true], K := s.N ++ s.K} : hv_HS) E (by omega) (by simp [hN, hK])
    ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl hR
  set E1 := E ++ imp_seg1 rows u 0 rows.length
  have h4 := hv_ex_drain 7
    ({s with R := rv E1, Y := dp_oh (0 + rows.length), K := []} : hv_HS).st
  simp only [hv_st7, hv_u7] at h4
  have h5 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    ({s with R := rv E1, Y := [], K := []} : hv_HS).st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11, List.append_nil] at h5
  have h6 := hv_ex_copy (a := 6) (b := 8) (by decide) (by decide) (by decide)
    ({s with R := rv E1, Y := [], K := s.N} : hv_HS).st (by simpa)
  simp only [hv_st6, hv_st8, hv_u8] at h6
  have h7 : ExecLe (.pop 8 .skip .skip .skip)
      ({s with R := rv E1, Y := [], K := s.N, Z := s.X ++ s.Z} : hv_HS).st
      (.norm ({s with R := rv E1, Y := [], K := s.N, Z := (dp_oh u).drop 0} : hv_HS).st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    rw [hv_st8, hv_u8]; simp [hX, hZe, dp_oh]
  have h8 := imp_ex_inL2 u rows.length 0
    ({s with R := rv E1, Y := [], K := s.N, Z := (dp_oh u).drop 0} : hv_HS) E1 hN hc.hH rfl rfl
  set E2 := E1 ++ imp_seg2 u 0 rows.length
  have h9 := hv_ex_drain 8
    ({s with R := rv E2, Y := [], K := [], Z := (dp_oh u).drop (0 + rows.length)} : hv_HS).st
  simp only [hv_st8, hv_u8] at h9
  have h10 := dp_ex_em [sep] E2 ({s with R := rv E2, Y := [], K := [], Z := []} : hv_HS) rfl
  have h11 := ExecLe.push 6 false
    ({s with R := rv (E2 ++ [sep]), Y := [], K := [], Z := []} : hv_HS).st
  rw [hv_u6] at h11
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm h11)))))))))).cast ?_ ?_
  · congr 1; cases s; simp_all [E2, E1, imp_oRow, dp_oh, List.append_assoc]
  · simp only [imp_Pr, hN, hK, List.length_replicate, dp_length_oh, List.length_drop, hX,
      List.append_nil]
    simp only [List.length_singleton, Nat.zero_add]
    have : u + 1 - rows.length = 0 := by omega
    rw [this]; omega

/-! ## The outer loop -/

/-- The rows `u, …, u + k - 1`. -/
def imp_oRows (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap (imp_oRow rows)

def imp_outL : Cmd := .loop (.pop 5 .brk imp_row imp_row)

theorem imp_ex_outL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → s.Z = [] → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) → s.R = rv E →
    ExecLe imp_outL s.st
      (.norm {s with R := rv (E ++ imp_oRows rows u k), X := dp_oh (u + k + 1), I := []}.st)
      (k * (imp_Pr (kr :: rows) rows.length + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [imp_oRows]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hZ, hc, hX, hR => by
    have hp := imp_ex_row kr rows hsep u (by omega)
      {s with I := List.replicate k true} E hN hK hY hZ
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := imp_ex_outL kr rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ imp_oRow rows u),
              X := dp_oh (u + 2)} (E ++ imp_oRow rows u) (by omega) rfl hN
      hK hY hZ ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ rfl rfl
    have hb : ExecLe (.pop 5 .brk imp_row imp_row) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ imp_oRow rows u),
                X := dp_oh (u + 2)}.st) (imp_Pr (kr :: rows) rows.length + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [imp_oRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k + 1 = u + (k + 1) + 1 by omega]

end Pnp.Karp.IndMatch
