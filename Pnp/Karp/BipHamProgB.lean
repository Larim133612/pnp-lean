import Pnp.Karp.BipHamProgA

/-!
# The bipartite HAMILTONIAN CYCLE reduction program, part B: blocks, loops, main

For the vertex `u` the four rows `4u, …, 4u + 3` are printed by `bhp_row` with the column
blocks `[0,0,0,0]` (off the diagonal) / `[0,1,0,0]`, `[0,0,1,0]`, `[0,0,0,1]` (diagonal) for
the rows `4u, 4u + 1, 4u + 2`, and `[e, 0, 0, 0]` (`e` the entry `(u, v)`, by the scan
`hv_scanP 6 7`) / `[0,0,0,0]` for the row `4u + 3`.  If there are fewer than `3` rows, nothing
is printed.
-/

namespace Pnp.Karp.BipHam

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

def bhp_Z4 : List SatSym := [zero, zero, zero, zero]
def bhp_B0 : List SatSym := [zero, pos, zero, zero]
def bhp_B1 : List SatSym := [zero, zero, pos, zero]
def bhp_B2 : List SatSym := [zero, zero, zero, pos]

/-- The entry `(u, v)` (as a block of the row `4u + 3`). -/
def bhp_f3 (rows : List (List SatSym)) (u v : ℕ) : List SatSym :=
  [dp_sym (hv_goS (dp_oh v) rows (dp_oh u)), zero, zero, zero]

def bhp_A3 : Cmd := .seq (hv_scanP 6 7) (.seq dp_out (dp_em [zero, zero, zero]))

theorem bhp_dpP_ge (rows : List (List SatSym)) (Nb : ℕ) : 9 ≤ dp_P rows Nb := by
  simp only [dp_P]; omega

theorem bhp_spec_em' (rows : List (List SatSym)) (Nb u : ℕ) (L : List SatSym)
    (hL : L.length = 4) : bhp_Spec rows Nb u (dp_em L) (fun _ => L) (dp_P rows Nb) :=
  fun s E v hc hX hY hv hR =>
    (bhp_spec_em rows Nb u L s E v hc hX hY hv hR).mono (by rw [hL]; exact bhp_dpP_ge rows Nb)

theorem bhp_spec_A3 (rows : List (List SatSym)) (Nb u : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (hu : u < Nb) : bhp_Spec rows Nb u bhp_A3 (bhp_f3 rows u) (dp_P rows Nb) := by
  intro s E v hc hX hY hv hR
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have hXl : s.X.length ≤ Nb := by rw [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by rw [hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 rows Nb s false hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl])
    hRF hCT hXl hYl
  have e : hv_goS s.Y rows s.X = hv_goS (dp_oh v) rows (dp_oh u) := by rw [hX, hY]
  rw [Bool.false_or, e] at h1
  have h2 := dp_ex_out (hv_goS (dp_oh v) rows (dp_oh u))
    {s with H := CookLevin.fl (hv_goS (dp_oh v) rows (dp_oh u))} E hR rfl
  have h3 := dp_ex_em [zero, zero, zero] (E ++ [dp_sym (hv_goS (dp_oh v) rows (dp_oh u))])
    {s with H := [], R := rv (E ++ [dp_sym (hv_goS (dp_oh v) rows (dp_oh u))])} rfl
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 1; cases s; simp_all [bhp_f3]
  · simp only [dp_P, hM]; simp; omega

/-- The four rows of the vertex `u`. -/
def bhp_ublk : Cmd :=
  .seq (bhp_row (dp_em bhp_Z4) (dp_em bhp_B0)) (.seq (bhp_row (dp_em bhp_Z4) (dp_em bhp_B1))
    (.seq (bhp_row (dp_em bhp_Z4) (dp_em bhp_B2)) (.seq (bhp_row bhp_A3 (dp_em bhp_Z4))
      (.push 6 false))))

/-- What `bhp_ublk` prints. -/
def bhp_U (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B0) 0 rows.length ++ [sep] ++
  (bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B1) 0 rows.length ++ [sep]) ++
  (bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B2) 0 rows.length ++ [sep]) ++
  (bhp_seg u (bhp_f3 rows u) (fun _ => bhp_Z4) 0 rows.length ++ [sep])

/-- The cost of `bhp_ublk`. -/
def bhp_Pu (rows : List (List SatSym)) : ℕ :=
  4 * (rows.length * (dp_P rows rows.length + 3) + 15 * rows.length + 30) + 1

theorem bhp_ex_ublk (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) (u : ℕ)
    (hu : u < rows.length) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate rows.length true) (hK : s.K = []) (hYe : s.Y = [])
    (hZe : s.Z = []) (hc : dp_Cl rows s) (hX : s.X = dp_oh u) (hR : s.R = rv E) :
    ExecLe bhp_ublk s.st
      (.norm {s with R := rv (E ++ bhp_U rows u), X := dp_oh (u + 1)}.st) (bhp_Pu rows) := by
  have sZ := bhp_spec_em' rows rows.length u bhp_Z4 rfl
  have h1 := bhp_ex_row rows rows.length u sZ (bhp_spec_em' rows rows.length u bhp_B0 rfl)
    hu le_rfl s E hN hK hYe hZe hc hX hR
  set E1 := E ++ bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B0) 0 rows.length ++ [sep]
  have h2 := bhp_ex_row rows rows.length u sZ (bhp_spec_em' rows rows.length u bhp_B1 rfl)
    hu le_rfl {s with R := rv E1} E1 hN hK hYe hZe
    ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl
  set E2 := E1 ++ bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B1) 0 rows.length ++ [sep]
  have h3 := bhp_ex_row rows rows.length u sZ (bhp_spec_em' rows rows.length u bhp_B2 rfl)
    hu le_rfl {s with R := rv E2} E2 hN hK hYe hZe
    ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl
  set E3 := E2 ++ bhp_seg u (fun _ => bhp_Z4) (fun _ => bhp_B2) 0 rows.length ++ [sep]
  have h4 := bhp_ex_row rows rows.length u (bhp_spec_A3 rows rows.length u hsep hu) sZ
    hu le_rfl {s with R := rv E3} E3 hN hK hYe hZe
    ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl
  set E4 := E3 ++ bhp_seg u (bhp_f3 rows u) (fun _ => bhp_Z4) 0 rows.length ++ [sep]
  have h5 := ExecLe.push 6 false ({s with R := rv E4} : hv_HS).st
  rw [hv_u6] at h5
  simp only at h2 h3 h4
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · have e : E4 = E ++ bhp_U rows u := by
      simp only [E4, E3, E2, E1, bhp_U, List.append_assoc]
    congr 1; cases s; simp_all [dp_oh]
  · simp only [bhp_Pu]; omega

/-- The outer loop over `u`, counter `I`. -/
def bhp_outL : Cmd := .loop (.pop 5 .brk bhp_ublk bhp_ublk)

/-- The vertices `u, …, u + k - 1`. -/
def bhp_us (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap (bhp_U rows)

theorem bhp_ex_outL (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → s.Z = [] → dp_Cl rows s → s.X = dp_oh u → s.R = rv E →
    ExecLe bhp_outL s.st
      (.norm {s with R := rv (E ++ bhp_us rows u k), X := dp_oh (u + k), I := []}.st)
      (k * (bhp_Pu rows + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, _, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [bhp_us]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hZ, hc, hX, hR => by
    have hp := bhp_ex_ublk rows hsep u (by omega)
      {s with I := List.replicate k true} E hN hK hY hZ
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := bhp_ex_outL rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ bhp_U rows u),
              X := dp_oh (u + 1)} (E ++ bhp_U rows u) (by omega) rfl hN hK hY hZ
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ rfl rfl
    have hb : ExecLe (.pop 5 .brk bhp_ublk bhp_ublk) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ bhp_U rows u),
                X := dp_oh (u + 1)}.st) (bhp_Pu rows + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [bhp_us, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k = u + (k + 1) by omega]

/-! ## The test `n ≥ 3` -/

def bhp_chk (C : Cmd) : Cmd := .pop 2 .skip .skip (.pop 2 .skip .skip (.pop 2 .skip .skip C))

theorem bhp_ex_chk_lt (C : Cmd) (s : hv_HS) (n : ℕ) (hn : n < 3)
    (hP : s.P = List.replicate n true) :
    ExecLe (bhp_chk C) s.st (.norm {s with P := []}.st) 4 := by
  interval_cases n
  · exact (ExecLe.pop_nil (by simpa using hP) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := []) (by simpa using hP) ?_
    rw [if_pos rfl, hv_u2]
    exact (ExecLe.pop_nil (by simp) (ExecLe.skip _)).cast rfl (by omega)
  · refine ExecLe.pop_cons (b := true) (s := [true]) (by simpa using hP) ?_
    rw [if_pos rfl, hv_u2]
    refine ExecLe.pop_cons (b := true) (s := []) (by simp) ?_
    rw [if_pos rfl, hv_u2]
    exact (ExecLe.pop_nil (by simp) (ExecLe.skip _)).cast (by simp) (by omega)

theorem bhp_ex_chk_ge (C : Cmd) (s : hv_HS) (m : ℕ) (hP : s.P = List.replicate (m + 3) true)
    {r : Res} {T : ℕ} (h : ExecLe C {s with P := List.replicate m true}.st r T) :
    ExecLe (bhp_chk C) s.st r (T + 3) := by
  refine ExecLe.pop_cons (b := true) (s := List.replicate (m + 2) true)
    (by simp [hP, List.replicate_succ]) ?_
  rw [if_pos rfl, hv_u2]
  refine ExecLe.pop_cons (b := true) (s := List.replicate (m + 1) true)
    (by simp [List.replicate_succ]) ?_
  rw [if_pos rfl, hv_u2]
  refine ExecLe.pop_cons (b := true) (s := List.replicate m true)
    (by simp [List.replicate_succ]) ?_
  rw [if_pos rfl, hv_u2]
  simpa using h

/-! ## Main -/

def bhp_go : Cmd := .seq (copyVia 4 5 10) (.seq (.push 6 true) bhp_outL)

def bhp_main : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq (copyVia 4 2 10) (bhp_chk bhp_go)))

/-- What the program prints. -/
def bhp_out (rows : List (List SatSym)) : List SatSym :=
  if rows.length < 3 then [] else bhp_us rows 0 rows.length

theorem bhp_ex_main (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∃ s : hv_HS, ExecLe bhp_main (hv_s0 [] (enc rows)).st (.norm s.st)
      (18 * (enc rows).length + 20 * rows.length + 30 +
        rows.length * (bhp_Pu rows + 1)) ∧
      s.R = rv (bhp_out rows) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc rows)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  have h2 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 [] (enc rows) with Q := enc rows}
    (by simp [enc])
  rw [hv_count_sep rows hsep] at h2
  simp only [List.append_nil] at h2
  set s2 : hv_HS := {hv_s0 [] (enc rows) with Q := [], N := List.replicate rows.length true}
  have h3 := hv_ex_copy (a := 4) (b := 2) (by decide) (by decide) (by decide) s2.st rfl
  simp only [hv_st4, hv_st2, hv_u2] at h3
  have hl : (rows.flatMap (· ++ [sep])).length ≤ (enc rows).length := by
    simp only [enc, length_flatMap_ic]; omega
  have hsl := sum_length_le rows
  by_cases hn : rows.length < 3
  · have h4 := bhp_ex_chk_lt bhp_go {s2 with P := s2.N ++ s2.P} rows.length hn (by simp [s2])
    refine ⟨_, (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_, ?_⟩
    · simp [s2]; omega
    · simp [s2, bhp_out, hn, rv]
  · obtain ⟨m, hm⟩ : ∃ m, rows.length = m + 3 := ⟨rows.length - 3, by omega⟩
    set s3 : hv_HS := {s2 with P := List.replicate m true}
    have h5 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s3.st rfl
    simp only [hv_st4, hv_st5, hv_u5] at h5
    have h6 := ExecLe.push 6 true {s3 with I := s3.N ++ s3.I}.st
    rw [hv_u6] at h6
    have h7 := bhp_ex_outL rows hsep rows.length 0
      {s3 with I := s3.N ++ s3.I, X := true :: s3.X} [] (by omega)
      (by simp [s3, s2]) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    have h4 := bhp_ex_chk_ge bhp_go {s2 with P := s2.N ++ s2.P} m (by simp [s2, hm])
      (h5.seq_norm (h6.seq_norm h7))
    refine ⟨_, (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_, ?_⟩
    · simp [s3, s2]; omega
    · simp [bhp_out, hn]

end Pnp.Karp.BipHam
