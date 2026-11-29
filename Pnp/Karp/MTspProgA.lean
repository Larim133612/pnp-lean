import Pnp.Karp.MTsp
import Pnp.Karp.TspProg

/-!
# The metric TSP reduction program, part A: the distance rows

The loops of the TSP program `tp_redCmd` (`Pnp/Karp/TspProg.lean`) with the entry chunks
`[pos]` (edge, distance `1`) and `[pos, pos]` (non-edge, distance `2`) instead of `[]` / `[pos]`.
-/

namespace Pnp.Karp.MTsp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Tsp

/-- The cost of one entry. -/
def mtp_P (rows : List (List SatSym)) (Nb : ℕ) : ℕ := dp_P rows Nb + 2

/-- The cost of one row. -/
def mtp_Pr (rows : List (List SatSym)) (Nb : ℕ) : ℕ :=
  rows.length * (mtp_P rows Nb + 1) + 7 * rows.length + 20

/-! ## The printed entries -/

/-- The chunk of an entry followed by `neg`: distance `1` on an edge, `2` otherwise. -/
def mtp_sym (b : Bool) : List SatSym := if b then [pos, neg] else [pos, pos, neg]

theorem mtp_sym_e (w : List SatSym) (u v : ℕ) :
    mtp_sym (dp_e (clauses w) u v) = mEnt w u v ++ [neg] := by
  have h := dp_sym_e w u v
  unfold mtp_sym mEnt
  cases hb : dp_e (clauses w) u v <;> simp only [dp_sym, hb] at h <;>
    split_ifs at h ⊢ <;> simp_all

/-- The row `u` printed by the program. -/
def mtp_rowL (rows : List (List SatSym)) (n u : ℕ) : List SatSym :=
  (List.range n).flatMap fun v => mtp_sym (dp_e rows u v)

/-- The entries `v, …, v + k - 1` of row `u`. -/
def mtp_seg (rows : List (List SatSym)) (u v k : ℕ) : List SatSym :=
  (List.range' v k).flatMap fun v => mtp_sym (dp_e rows u v)

/-- The rows `u, …, u + k - 1`, each followed by `sep`. -/
def mtp_rows (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap fun u => mtp_rowL rows rows.length u ++ [sep]

/-! ## The program -/

/-- Print the entry for the flag `H`. -/
def mtp_out : Cmd := .pop 14 (dp_em [pos, pos, neg]) (dp_em [pos, pos, neg]) (dp_em [pos, neg])

theorem mtp_ex_out (b : Bool) (s : hv_HS) (E : List SatSym) (hR : s.R = rv E)
    (hH : s.H = CookLevin.fl b) :
    ExecLe mtp_out s.st (.norm {s with H := [], R := rv (E ++ mtp_sym b)}.st) 8 := by
  cases b
  · exact (ExecLe.pop_nil (by simp [hH, CookLevin.fl]) (dp_ex_em [pos, pos, neg] E s hR)).cast
      (by congr 1; cases s; simp_all [mtp_sym, CookLevin.fl]) (by simp)
  · refine (ExecLe.pop_cons (b := true) (s := [])
      (r := .norm ({s with H := [], R := rv (E ++ [pos, neg])} : hv_HS).st) (T := 5)
      (by simp [hH, CookLevin.fl]) ?_).cast (by simp [mtp_sym]) (by omega)
    rw [hv_u14, if_pos rfl]; exact dp_ex_em [pos, neg] E {s with H := []} hR

/-- One entry `(u, v)`. -/
def mtp_pair : Cmd :=
  .seq (hv_scanP 6 7) (.seq (hv_scanP 7 6) (.seq mtp_out (.push 7 false)))

theorem mtp_ex_pair (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (u v : ℕ) (hc : dp_Cl rows s)
    (hX : s.X = dp_oh u) (hY : s.Y = dp_oh v) (hu : u < Nb) (hv : v < Nb) (hR : s.R = rv E) :
    ExecLe mtp_pair s.st
      (.norm {s with R := rv (E ++ mtp_sym (dp_e rows u v)), Y := dp_oh (v + 1)}.st)
      (mtp_P rows Nb) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have hXl : s.X.length ≤ Nb := by rw [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by rw [hY, dp_length_oh]; omega
  have hMl : s.M.length = (enc rows).length := by rw [hM]
  have h1 := hv_ex_scan67 rows Nb s false hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl])
    hRF hCT hXl hYl
  have h2 := hv_ex_scan76 rows Nb {s with H := CookLevin.fl (false || hv_goS s.Y rows s.X)}
    (false || hv_goS s.Y rows s.X) hsep hM hQ hCC hG hT rfl hRF hCT hXl hYl
  simp only at h2
  have e2 : ({s with H := CookLevin.fl ((false || hv_goS s.Y rows s.X) ||
      hv_goS s.X rows s.Y)} : hv_HS) = {s with H := CookLevin.fl (dp_e rows u v)} := by
    rw [hX, hY]; simp [dp_e]
  have h3 := mtp_ex_out (dp_e rows u v) {s with H := CookLevin.fl (dp_e rows u v)} E hR rfl
  have h4 := ExecLe.push 7 false
    ({s with H := [], R := rv (E ++ mtp_sym (dp_e rows u v))} : hv_HS).st
  rw [hv_u7] at h4
  have h2' := h2.cast (congrArg (fun t : hv_HS => Res.norm t.st) e2) le_rfl
  refine (h1.seq_norm (h2'.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [mtp_P, dp_P]; omega

/-- The inner loop over `v`, counter `K`. -/
def mtp_inL : Cmd := .loop (.pop 11 .brk mtp_pair mtp_pair)

theorem mtp_ex_inL (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) (u : ℕ)
    (hu : u < Nb) : ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k ≤ Nb →
    s.K = List.replicate k true → dp_Cl rows s → s.X = dp_oh u → s.Y = dp_oh v →
    s.R = rv E →
    ExecLe mtp_inL s.st
      (.norm {s with R := rv (E ++ mtp_seg rows u v k), Y := dp_oh (v + k), K := []}.st)
      (k * (mtp_P rows Nb + 1) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [mtp_seg]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hR => by
    have hp := mtp_ex_pair rows Nb hsep {s with K := List.replicate k true} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hu (by omega) hR
    have ih := mtp_ex_inL rows Nb hsep u hu k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ mtp_sym (dp_e rows u v)),
              Y := dp_oh (v + 1)} (E ++ mtp_sym (dp_e rows u v)) (by omega) rfl
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl
    have hb : ExecLe (.pop 11 .brk mtp_pair mtp_pair) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ mtp_sym (dp_e rows u v)),
                Y := dp_oh (v + 1)}.st) (mtp_P rows Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [mtp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show v + 1 + k = v + (k + 1) by omega]

/-- One row `u`. -/
def mtp_row : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq mtp_inL (.seq (drain 7)
    (.seq (dp_em [sep]) (.push 6 false)))))

theorem mtp_ex_row (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) (u : ℕ)
    (hu : u < Nb) (hn : rows.length ≤ Nb) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate rows.length true) (hK : s.K = []) (hYe : s.Y = [])
    (hc : dp_Cl rows s) (hX : s.X = dp_oh u) (hR : s.R = rv E) :
    ExecLe mtp_row s.st
      (.norm {s with R := rv (E ++ mtp_rowL rows rows.length u ++ [sep]), X := dp_oh (u + 1)}.st)
      (mtp_Pr rows Nb) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := mtp_ex_inL rows Nb hsep u hu rows.length 0 {s with Y := [true], K := s.N ++ s.K} E
    (by omega) (by simp [hK, hN]) ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩
    hX rfl hR
  have h4 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [],
            R := rv (E ++ mtp_seg rows u 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h4
  have h5 := dp_ex_em [sep] (E ++ mtp_seg rows u 0 rows.length)
    {s with Y := [], K := [],
            R := rv (E ++ mtp_seg rows u 0 rows.length)} rfl
  have h6 := ExecLe.push 6 false
    ({s with Y := [], K := [],
             R := rv (E ++ mtp_seg rows u 0 rows.length ++ [sep])} : hv_HS).st
  rw [hv_u6] at h6
  refine (h1.seq_norm (h2.seq_norm
    (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 1; cases s; simp_all [mtp_rowL, mtp_seg, dp_oh, List.range_eq_range']
  · simp only [mtp_Pr, hN, List.length_replicate, dp_length_oh]
    simp; omega

/-- The outer loop over `u`, counter `I`. -/
def mtp_outL : Cmd := .loop (.pop 5 .brk mtp_row mtp_row)

theorem mtp_ex_outL (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → dp_Cl rows s → s.X = dp_oh u → s.R = rv E →
    ExecLe mtp_outL s.st
      (.norm {s with R := rv (E ++ mtp_rows rows u k), X := dp_oh (u + k), I := []}.st)
      (k * (mtp_Pr rows rows.length + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [mtp_rows]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hc, hX, hR => by
    have hp := mtp_ex_row rows rows.length hsep u (by omega) le_rfl
      {s with I := List.replicate k true} E hN hK hY
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := mtp_ex_outL rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ mtp_rowL rows rows.length u ++ [sep]),
              X := dp_oh (u + 1)} (E ++ mtp_rowL rows rows.length u ++ [sep]) (by omega) rfl hN
      hK hY ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ rfl rfl
    have hb : ExecLe (.pop 5 .brk mtp_row mtp_row) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ mtp_rowL rows rows.length u ++ [sep]),
                X := dp_oh (u + 1)}.st) (mtp_Pr rows rows.length + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [mtp_rows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k = u + (k + 1) by omega]

end Pnp.Karp.MTsp
