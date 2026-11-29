import Pnp.Karp.ConnDS
import Pnp.Karp.TotDSProgA

/-!
# The CONNECTED DOMINATING SET reduction program (part A): the rows `u < n`

As `BipDS.bdp_row`, but the first `n` entries are `pos ^ n` (the clique on `[0, n)`, with a
harmless loop at `u`): `cdp_oRow rows u = pos ^ n ++ bdp_seg rows u 0 n ++ [sep]`.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.DomSet Pnp.Karp.BipDS

def cdp_pL : Cmd := .loop (.pop 8 .brk (dp_em [pos]) (dp_em [pos]))

theorem cdp_ex_pL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.Z = List.replicate k true →
    s.R = rv E →
    ExecLe cdp_pL s.st (.norm {s with Z := [], R := rv (E ++ List.replicate k pos)}.st)
      (5 * k + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hZ, hR => by
    have h1 := dp_ex_em [pos] E {s with Z := List.replicate k true} hR
    have hb : ExecLe (.pop 8 .brk (dp_em [pos]) (dp_em [pos])) s.st
        (.norm {s with Z := List.replicate k true, R := rv (E ++ [pos])}.st) 4 :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp)
    have ih := cdp_ex_pL k {s with Z := List.replicate k true, R := rv (E ++ [pos])}
      (E ++ [pos]) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp [List.replicate_succ, List.append_assoc]

def cdp_row : Cmd :=
  .seq (copyVia 4 8 10) (.seq cdp_pL (.seq (.push 7 true) (.seq (copyVia 4 11 10)
    (.seq (copyVia 6 8 10) (.seq (.pop 8 .skip .skip .skip) (.seq bdp_inL (.seq (drain 7)
    (.seq (drain 8) (.seq (dp_em [sep]) (.push 6 false))))))))))

/-- The printed row `u`. -/
def cdp_oRow (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  List.replicate rows.length pos ++ bdp_seg rows u 0 rows.length ++ [sep]

theorem cdp_ex_row (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u < rows.length) (s : hv_HS)
    (E : List SatSym) (hN : s.N = List.replicate rows.length true) (hK : s.K = [])
    (hYe : s.Y = []) (hZe : s.Z = []) (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1))
    (hR : s.R = rv E) :
    ExecLe cdp_row s.st
      (.norm {s with R := rv (E ++ cdp_oRow rows u), X := dp_oh (u + 2)}.st)
      (bdp_Pr (kr :: rows) rows.length) := by
  have hT := hc.hT
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZe, List.append_nil] at h1
  have h2 := cdp_ex_pL rows.length {s with Z := s.N} E hN hR
  set E1 := E ++ List.replicate rows.length pos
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
  · congr 1; cases s; simp_all [E2, E1, cdp_oRow, dp_oh, List.append_assoc]
  · simp only [bdp_Pr, hN, List.length_replicate, dp_length_oh, List.length_drop, hX]
    simp only [List.length_singleton, Nat.zero_add]
    have : u + 1 - rows.length = 0 := by omega
    rw [this]; omega

/-- The rows `u, …, u + k - 1`. -/
def cdp_oRows (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap (cdp_oRow rows)

def cdp_outL : Cmd := .loop (.pop 5 .brk cdp_row cdp_row)

theorem cdp_ex_outL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → s.Z = [] → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) → s.R = rv E →
    ExecLe cdp_outL s.st
      (.norm {s with R := rv (E ++ cdp_oRows rows u k), X := dp_oh (u + k + 1), I := []}.st)
      (k * (bdp_Pr (kr :: rows) rows.length + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [cdp_oRows]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hZ, hc, hX, hR => by
    have hp := cdp_ex_row kr rows hsep u (by omega)
      {s with I := List.replicate k true} E hN hK hY hZ
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := cdp_ex_outL kr rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ cdp_oRow rows u),
              X := dp_oh (u + 2)} (E ++ cdp_oRow rows u) (by omega) rfl hN
      hK hY hZ ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ rfl rfl
    have hb : ExecLe (.pop 5 .brk cdp_row cdp_row) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ cdp_oRow rows u),
                X := dp_oh (u + 2)}.st) (bdp_Pr (kr :: rows) rows.length + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [cdp_oRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k + 1 = u + (k + 1) + 1 by omega]

end Pnp.Karp.ConnDS
