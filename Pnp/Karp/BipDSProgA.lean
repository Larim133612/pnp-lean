import Pnp.Karp.BipDS
import Pnp.Karp.POKnapProg

/-!
# Bipartite DOMINATING SET, the reduction program (part A): the rows `u < n`

Layout `hv_HS` (`Pnp/Karp/HamVer.lean`); stack `1` holds `enc (kr :: rows)`, so row `u` of
`rows` is selected by `X = dp_oh (u + 1)`.  For `u < n` the program prints `zero ^ n`, then for
`v < n` the symbol `pos` iff `v = u` (the diagonal stack `Z = (dp_oh u).drop v`, popped once per
entry) or the entry `(u, v)` or `(v, u)` of `rows` is `pos` (two scans, the second one
`POKnap.pkp_scan2`), then `sep`.
-/

namespace Pnp.Karp.BipDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- The printed entry `(u, n + v)` of the bipartite graph. -/
def bdp_e (rows : List (List SatSym)) (u v : ℕ) : Bool :=
  (decide (v = u) || isPos ((rows.getD u []).getD v zero)) ||
    isPos ((rows.getD v []).getD u zero)

theorem bdp_scan_eq (kr : List SatSym) (rows : List (List SatSym)) (u v : ℕ) :
    hv_goS (dp_oh v) (kr :: rows) (dp_oh (u + 1)) = isPos ((rows.getD u []).getD v zero) := by
  simp [dp_oh, hv_goS, dp_goS_oh, dp_anyHit_oh]

/-! ## The diagonal stack -/

theorem bdp_drop_lt : ∀ (u v : ℕ), v < u → (dp_oh u).drop v = false :: (dp_oh u).drop (v + 1)
  | 0, v, h => absurd h (by omega)
  | u + 1, 0, _ => rfl
  | u + 1, v + 1, h => by
    simp only [dp_oh, List.drop_succ_cons]; exact bdp_drop_lt u v (by omega)

theorem bdp_drop_self : ∀ u : ℕ, (dp_oh u).drop u = [true]
  | 0 => rfl
  | u + 1 => by simp only [dp_oh, List.drop_succ_cons]; exact bdp_drop_self u

theorem bdp_drop_gt (u v : ℕ) (h : u < v) : (dp_oh u).drop v = [] :=
  List.drop_eq_nil_of_le (by rw [dp_length_oh]; omega)

def bdp_dg : Cmd := .pop 8 .skip .skip (.push 14 true)

theorem bdp_ex_dg (s : hv_HS) (u v : ℕ) (hZ : s.Z = (dp_oh u).drop v) (hH : s.H = []) :
    ExecLe bdp_dg s.st
      (.norm {s with Z := (dp_oh u).drop (v + 1), H := CookLevin.fl (decide (v = u))}.st) 2 := by
  rcases Nat.lt_trichotomy v u with h | h | h
  · refine (ExecLe.pop_cons (b := false) (s := (dp_oh u).drop (v + 1))
      (by simp [hZ, bdp_drop_lt u v h]) (ExecLe.skip _)).cast ?_ (by omega)
    simp only [Bool.false_eq_true, if_false, hv_u8]
    congr 1; cases s; simp_all [CookLevin.fl, show v ≠ u by omega]
  · subst h
    refine (ExecLe.pop_cons (b := true) (s := [])
      (by simp [hZ, bdp_drop_self]) (ExecLe.push 14 true _)).cast ?_ (by omega)
    simp only [if_true, hv_u8, hv_st14, hv_u14]
    rw [bdp_drop_gt v (v + 1) (by omega)]
    congr 1; cases s; simp_all [CookLevin.fl]
  · refine (ExecLe.pop_nil (by simp [hZ, bdp_drop_gt u v h]) (ExecLe.skip _)).cast ?_
      (by omega)
    rw [bdp_drop_gt u (v + 1) (by omega)]
    congr 1; cases s; simp_all [CookLevin.fl, show v ≠ u by omega, bdp_drop_gt u v h]

/-! ## The second scan with an arbitrary flag -/

theorem bdp_ex_scan2 (L : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ L, sep ∉ r) (s : hv_HS)
    (h : Bool) (i j : ℕ) (hM : s.M = enc L) (hQ : s.Q = []) (hCC : s.CC = []) (hG : s.G = [])
    (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = []) (hCT : s.CT = [])
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hi : i + 1 ≤ Nb) :
    ExecLe POKnap.pkp_scan2 s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS (dp_oh i) L (dp_oh (j + 1)))}.st)
      (5 * (enc L).length + 9 * Nb + hv_Tsc Nb L + 7 * j + 5 * i + 50) := by
  have h1 := hv_ex_copy (a := 7) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 := ExecLe.push 15 false {s with RF := s.Y}.st
  rw [hv_u15, hv_st15] at h2
  simp only at h2
  have h3 := hv_ex_copy (a := 6) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := false :: s.Y}.st (by simpa)
  simp only [hv_st6, hv_st16, hv_u16] at h3
  have h4 : ExecLe (.pop 16 .skip .skip .skip) {s with RF := false :: s.Y, CT := s.X ++ s.CT}.st
      (.norm {s with RF := dp_oh (j + 1), CT := dp_oh i}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [hX, hY, hCT, dp_oh]
  have h5 := hv_ex_scanCore L Nb {s with RF := dp_oh (j + 1), CT := dp_oh i} h
    hsep hM hQ hCC hG hT hH (by simp [dp_length_oh]; omega)
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [hX, hY, hM, dp_length_oh]; omega

/-! ## One entry -/

def bdp_pair : Cmd :=
  .seq bdp_dg (.seq (hv_scanP 6 7) (.seq POKnap.pkp_scan2 (.seq dp_out (.push 7 false))))

/-- The cost of one entry. -/
def bdp_P (L : List (List SatSym)) (Nb : ℕ) : ℕ :=
  10 * (enc L).length + 60 * Nb + 2 * hv_Tsc Nb L + 100

theorem bdp_ex_pair (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (E : List SatSym) (u v : ℕ)
    (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1)) (hY : s.Y = dp_oh v)
    (hZ : s.Z = (dp_oh u).drop v) (hu : u + 2 ≤ Nb) (hv : v + 2 ≤ Nb) (hR : s.R = rv E) :
    ExecLe bdp_pair s.st
      (.norm {s with R := rv (E ++ [dp_sym (bdp_e rows u v)]), Y := dp_oh (v + 1),
                     Z := (dp_oh u).drop (v + 1)}.st) (bdp_P (kr :: rows) Nb) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have h0 := bdp_ex_dg s u v hZ hH
  set d := decide (v = u)
  set s0 : hv_HS := {s with Z := (dp_oh u).drop (v + 1), H := CookLevin.fl d}
  have hXl : s0.X.length ≤ Nb := by simp only [s0, hX, dp_length_oh]; omega
  have hYl : s0.Y.length ≤ Nb := by simp only [s0, hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 (kr :: rows) Nb s0 d hsep hM hQ hCC hG hT rfl hRF hCT hXl hYl
  have e1 : hv_goS s0.Y (kr :: rows) s0.X = isPos ((rows.getD u []).getD v zero) := by
    simp only [s0, hX, hY, bdp_scan_eq]
  rw [e1] at h1
  set a := isPos ((rows.getD u []).getD v zero)
  have h2 := bdp_ex_scan2 (kr :: rows) Nb hsep {s0 with H := CookLevin.fl (d || a)} (d || a)
    u v hM hQ hCC hG hT rfl hRF hCT hX hY (by omega)
  have e2 : hv_goS (dp_oh u) (kr :: rows) (dp_oh (v + 1)) =
      isPos ((rows.getD v []).getD u zero) := bdp_scan_eq kr rows v u
  rw [e2] at h2
  simp only at h2
  have h3 := dp_ex_out (bdp_e rows u v) {s0 with H := CookLevin.fl (bdp_e rows u v)} E hR rfl
  have h4 := ExecLe.push 7 false
    ({s0 with H := [], R := rv (E ++ [dp_sym (bdp_e rows u v)])} : hv_HS).st
  rw [hv_u7] at h4
  refine (h0.seq_norm (h1.seq_norm (h2.seq_norm (h3.seq_norm h4)))).cast ?_ ?_
  · congr 1; cases s; simp_all [s0, dp_oh]
  · have hM0 : s0.M.length = (enc (kr :: rows)).length := by simp [s0, hM]
    simp only [bdp_P]; omega

/-! ## The inner loop -/

/-- The entries `v, …, v + k - 1` of row `u`. -/
def bdp_seg (rows : List (List SatSym)) (u v k : ℕ) : List SatSym :=
  (List.range' v k).map fun v => dp_sym (bdp_e rows u v)

def bdp_inL : Cmd := .loop (.pop 11 .brk bdp_pair bdp_pair)

theorem bdp_ex_inL (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u + 2 ≤ Nb) :
    ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k + 1 ≤ Nb →
    s.K = List.replicate k true → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) →
    s.Y = dp_oh v → s.Z = (dp_oh u).drop v → s.R = rv E →
    ExecLe bdp_inL s.st
      (.norm {s with R := rv (E ++ bdp_seg rows u v k), Y := dp_oh (v + k),
                     Z := (dp_oh u).drop (v + k), K := []}.st)
      (k * (bdp_P (kr :: rows) Nb + 1) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [bdp_seg]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hZ, hR => by
    have hp := bdp_ex_pair kr rows Nb hsep {s with K := List.replicate k true} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hZ hu (by omega) hR
    have ih := bdp_ex_inL kr rows Nb hsep u hu k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ [dp_sym (bdp_e rows u v)]),
              Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)}
      (E ++ [dp_sym (bdp_e rows u v)]) (by omega) rfl
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk bdp_pair bdp_pair) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ [dp_sym (bdp_e rows u v)]),
                Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)}.st)
        (bdp_P (kr :: rows) Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [bdp_seg, List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append,
      show v + 1 + k = v + (k + 1) by omega]

/-! ## One row -/

def bdp_row : Cmd :=
  .seq (copyVia 4 8 10) (.seq POKnap.pkp_zL (.seq (.push 7 true) (.seq (copyVia 4 11 10)
    (.seq (copyVia 6 8 10) (.seq (.pop 8 .skip .skip .skip) (.seq bdp_inL (.seq (drain 7)
    (.seq (drain 8) (.seq (dp_em [sep]) (.push 6 false))))))))))

/-- The printed row `u`. -/
def bdp_oRow (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  List.replicate rows.length zero ++ bdp_seg rows u 0 rows.length ++ [sep]

/-- The cost of one row. -/
def bdp_Pr (L : List (List SatSym)) (n : ℕ) : ℕ :=
  n * (bdp_P L (n + 1) + 1) + 40 * n + 60

theorem bdp_ex_row (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u < rows.length) (s : hv_HS)
    (E : List SatSym) (hN : s.N = List.replicate rows.length true) (hK : s.K = [])
    (hYe : s.Y = []) (hZe : s.Z = []) (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1))
    (hR : s.R = rv E) :
    ExecLe bdp_row s.st
      (.norm {s with R := rv (E ++ bdp_oRow rows u), X := dp_oh (u + 2)}.st)
      (bdp_Pr (kr :: rows) rows.length) := by
  have hT := hc.hT
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZe, List.append_nil] at h1
  have h2 := POKnap.pkp_ex_zL rows.length {s with Z := s.N} E hN hR
  set E1 := E ++ List.replicate rows.length zero
  have h3 : ExecLe (.push 7 true) ({s with Z := [], R := rv E1} : hv_HS).st
      (.norm ({s with Z := [], R := rv E1, Y := [true]} : hv_HS).st) 1 :=
    (ExecLe.push 7 true _).cast (by rw [hv_st7, hv_u7]; simp [hYe]) le_rfl
  have h4 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    ({s with Z := [], R := rv E1, Y := [true]} : hv_HS).st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h4
  have h5 := hv_ex_copy (a := 6) (b := 8) (by decide) (by decide) (by decide)
    ({s with Z := [], R := rv E1, Y := [true], K := s.N ++ s.K} : hv_HS).st (by simpa)
  simp only [hv_st6, hv_st8, hv_u8, List.append_nil] at h5
  have h6 : ExecLe (.pop 8 .skip .skip .skip)
      ({s with Z := s.X, R := rv E1, Y := [true], K := s.N ++ s.K} : hv_HS).st
      (.norm ({s with Z := (dp_oh u).drop 0, R := rv E1, Y := [true],
                      K := s.N ++ s.K} : hv_HS).st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    rw [hv_st8, hv_u8]; simp [hX, dp_oh]
  have h7 := bdp_ex_inL kr rows (rows.length + 1) hsep u (by omega) rows.length 0
    ({s with Z := (dp_oh u).drop 0, R := rv E1, Y := [true],
             K := s.N ++ s.K} : hv_HS) E1 (by omega) (by simp [hN, hK])
    ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl rfl
  set E2 := E1 ++ bdp_seg rows u 0 rows.length
  have h8 := hv_ex_drain 7
    ({s with Z := (dp_oh u).drop (0 + rows.length), R := rv E2, Y := dp_oh (0 + rows.length),
             K := []} : hv_HS).st
  simp only [hv_st7, hv_u7] at h8
  have h9 := hv_ex_drain 8
    ({s with Z := (dp_oh u).drop (0 + rows.length), R := rv E2, Y := [], K := []} : hv_HS).st
  simp only [hv_st8, hv_u8] at h9
  have h10 := dp_ex_em [sep] E2 ({s with Z := [], R := rv E2, Y := [], K := []} : hv_HS) rfl
  have h11 := ExecLe.push 6 false
    ({s with Z := [], R := rv (E2 ++ [sep]), Y := [], K := []} : hv_HS).st
  rw [hv_u6] at h11
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm h11)))))))))).cast ?_ ?_
  · congr 1; cases s; simp_all [E2, E1, bdp_oRow, dp_oh, List.append_assoc]
  · simp only [bdp_Pr, hN, List.length_replicate, dp_length_oh, List.length_drop, hX]
    simp only [List.length_singleton, Nat.zero_add]
    have : u + 1 - rows.length = 0 := by omega
    rw [this]; omega

/-! ## The outer loop -/

/-- The rows `u, …, u + k - 1`. -/
def bdp_oRows (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap (bdp_oRow rows)

def bdp_outL : Cmd := .loop (.pop 5 .brk bdp_row bdp_row)

theorem bdp_ex_outL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → s.Z = [] → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) → s.R = rv E →
    ExecLe bdp_outL s.st
      (.norm {s with R := rv (E ++ bdp_oRows rows u k), X := dp_oh (u + k + 1), I := []}.st)
      (k * (bdp_Pr (kr :: rows) rows.length + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [bdp_oRows]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hZ, hc, hX, hR => by
    have hp := bdp_ex_row kr rows hsep u (by omega)
      {s with I := List.replicate k true} E hN hK hY hZ
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := bdp_ex_outL kr rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ bdp_oRow rows u),
              X := dp_oh (u + 2)} (E ++ bdp_oRow rows u) (by omega) rfl hN
      hK hY hZ ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ rfl rfl
    have hb : ExecLe (.pop 5 .brk bdp_row bdp_row) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ bdp_oRow rows u),
                X := dp_oh (u + 2)}.st) (bdp_Pr (kr :: rows) rows.length + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [bdp_oRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k + 1 = u + (k + 1) + 1 by omega]

end Pnp.Karp.BipDS
