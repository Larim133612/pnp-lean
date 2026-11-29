import Pnp.Karp.RPPProgA

/-!
# The RURAL POSTMAN reduction program: entries, rows and the budget row

The program uses the layout `hv_HS` and the scans of `Pnp/Karp/DHamProg.lean` /
`Pnp/Karp/TspProg.lean`.  For the gadget row `u` (`X = dp_oh u`) and the column gadget `v`
(`Y = dp_oh v`) it pops the stack `Z`, which holds `(dp_oh u).drop v`: a popped `true` means
`v = u` (print `pos pos`); otherwise the two scans compute the flag `dp_e rows u v` and the
program prints `neg neg` or `zero zero`.  Every row is printed twice (`rp_half`).  The budget row
(`rp_budC`) pops a copy of `N` three times and then prints two `zero`s per remaining bit.
-/

namespace Pnp.Karp.RPP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The stack `Z` -/

theorem rp_drop_lt : ∀ u v : ℕ, v < u → (dp_oh u).drop v = false :: (dp_oh u).drop (v + 1)
  | u + 1, 0, _ => by simp [dp_oh]
  | u + 1, v + 1, h => by
    simp only [dp_oh, List.drop_succ_cons]; exact rp_drop_lt u v (by omega)

theorem rp_drop_self : ∀ u : ℕ, (dp_oh u).drop u = [true]
  | 0 => rfl
  | u + 1 => by simp [dp_oh, rp_drop_self u]

theorem rp_drop_gt (u v : ℕ) (h : u < v) : (dp_oh u).drop v = [] :=
  List.drop_eq_nil_of_le (by rw [dp_length_oh]; omega)

/-! ## One entry -/

/-- The symbol of an off-diagonal entry with flag `b`. -/
def rp_n (b : Bool) : SatSym := if b then neg else zero

def rp_out : Cmd := .pop 14 (dp_em [zero, zero]) (dp_em [zero, zero]) (dp_em [neg, neg])

theorem rp_ex_out (b : Bool) (s : hv_HS) (E : List SatSym) (hR : s.R = rv E)
    (hH : s.H = CookLevin.fl b) :
    ExecLe rp_out s.st (.norm {s with H := [], R := rv (E ++ [rp_n b, rp_n b])}.st) 6 := by
  cases b
  · exact (ExecLe.pop_nil (by simp [hH, CookLevin.fl]) (dp_ex_em [zero, zero] E s hR)).cast
      (by congr 1; cases s; simp_all [rp_n, CookLevin.fl]) (by simp)
  · refine (ExecLe.pop_cons (b := true) (s := [])
      (r := .norm ({s with H := [], R := rv (E ++ [neg, neg])} : hv_HS).st) (T := 5)
      (by simp [hH, CookLevin.fl]) ?_).cast (by simp [rp_n]) (by omega)
    rw [hv_u14, if_pos rfl]; exact dp_ex_em [neg, neg] E {s with H := []} hR

/-- An off-diagonal entry. -/
def rp_pairN : Cmd :=
  .seq (hv_scanP 6 7) (.seq (hv_scanP 7 6) (.seq rp_out (.push 7 false)))

theorem rp_ex_pairN (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (u v : ℕ) (hc : dp_Cl rows s)
    (hX : s.X = dp_oh u) (hY : s.Y = dp_oh v) (hu : u < Nb) (hv : v < Nb) (hR : s.R = rv E) :
    ExecLe rp_pairN s.st
      (.norm {s with R := rv (E ++ [rp_n (dp_e rows u v), rp_n (dp_e rows u v)]), Y := dp_oh (v + 1)}.st)
      (dp_P rows Nb) := by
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
  have h3 := rp_ex_out (dp_e rows u v) {s with H := CookLevin.fl (dp_e rows u v)} E hR rfl
  have h4 := ExecLe.push 7 false
    ({s with H := [], R := rv (E ++ [rp_n (dp_e rows u v), rp_n (dp_e rows u v)])} : hv_HS).st
  rw [hv_u7] at h4
  have h2' := h2.cast (congrArg (fun t : hv_HS => Res.norm t.st) e2) le_rfl
  refine (h1.seq_norm (h2'.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [dp_P]; omega

/-- A diagonal entry. -/
def rp_pairD : Cmd := .seq (dp_em [pos, pos]) (.push 7 false)

/-- One entry `(u, v)`. -/
def rp_pair : Cmd := .pop 8 rp_pairN rp_pairN rp_pairD

theorem rp_ex_pair (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (u v : ℕ) (hc : dp_Cl rows s)
    (hX : s.X = dp_oh u) (hY : s.Y = dp_oh v) (hZ : s.Z = (dp_oh u).drop v)
    (hu : u < Nb) (hv : v < Nb) (hR : s.R = rv E) :
    ExecLe rp_pair s.st
      (.norm {s with R := rv (E ++ [rp_s rows u v, rp_s rows u v]), Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)}.st)
      (dp_P rows Nb + 1) := by
  rcases lt_trichotomy v u with h | rfl | h
  · rw [rp_drop_lt u v h] at hZ
    have hp := rp_ex_pairN rows Nb hsep {s with Z := (dp_oh u).drop (v + 1)} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hu hv hR
    refine ExecLe.pop_cons (b := false) (by simpa using hZ) ?_
    rw [hv_u8]
    refine hp.cast ?_ le_rfl
    have : rp_s rows u v = rp_n (dp_e rows u v) := by
      simp only [rp_s, rp_n, if_neg (by omega : v ≠ u)]
    rw [this]
  · rw [rp_drop_self] at hZ
    refine ExecLe.pop_cons (b := true) (s := []) (by simpa using hZ) ?_
    rw [hv_u8, if_pos rfl]
    have h1 := dp_ex_em [pos, pos] E {s with Z := []} hR
    have h2 := ExecLe.push 7 false
      ({s with Z := [], R := rv (E ++ [pos, pos])} : hv_HS).st
    rw [hv_u7] at h2
    refine (h1.seq_norm h2).cast ?_ ?_
    · congr 1; cases s
      simp_all [dp_oh, rp_s, List.drop_eq_nil_of_le, dp_length_oh]
    · simp only [dp_P, List.length_cons, List.length_nil]; omega
  · rw [rp_drop_gt u v h] at hZ
    have hp := rp_ex_pairN rows Nb hsep s E u v hc hX hY hu hv hR
    refine (ExecLe.pop_nil (by simpa using hZ) hp).cast ?_ le_rfl
    have e1 : rp_s rows u v = rp_n (dp_e rows u v) := by
      simp only [rp_s, rp_n, if_neg (by omega : v ≠ u)]
    rw [e1, rp_drop_gt u (v + 1) (by omega)]
    congr 1; cases s; simp_all

/-! ## Rows -/

/-- The entries `v, …, v + k - 1` of a row of gadget `u`. -/
def rp_seg (rows : List (List SatSym)) (u v k : ℕ) : List SatSym :=
  (List.range' v k).flatMap fun v => [rp_s rows u v, rp_s rows u v]

/-- The inner loop over `v`, counter `K`. -/
def rp_inL : Cmd := .loop (.pop 11 .brk rp_pair rp_pair)

theorem rp_ex_inL (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) (u : ℕ)
    (hu : u < Nb) : ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k ≤ Nb →
    s.K = List.replicate k true → dp_Cl rows s → s.X = dp_oh u → s.Y = dp_oh v →
    s.Z = (dp_oh u).drop v → s.R = rv E →
    ExecLe rp_inL s.st
      (.norm {s with R := rv (E ++ rp_seg rows u v k), Y := dp_oh (v + k), K := [], Z := (dp_oh u).drop (v + k)}.st)
      (k * (dp_P rows Nb + 2) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [rp_seg]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hZ, hR => by
    have hp := rp_ex_pair rows Nb hsep {s with K := List.replicate k true} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hZ hu (by omega) hR
    have ih := rp_ex_inL rows Nb hsep u hu k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ [rp_s rows u v, rp_s rows u v]),
              Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)}
      (E ++ [rp_s rows u v, rp_s rows u v]) (by omega) rfl
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk rp_pair rp_pair) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ [rp_s rows u v, rp_s rows u v]),
                Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)}.st) (dp_P rows Nb + 2) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [rp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show v + 1 + k = v + (k + 1) by omega]

/-- One printed row of gadget `u` (without advancing `X`). -/
def rp_half : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq (copyVia 6 8 10) (.seq rp_inL
    (.seq (drain 7) (dp_em [sep])))))

/-- The cost of `rp_half`. -/
def rp_Ph (rows : List (List SatSym)) (Nb : ℕ) : ℕ :=
  rows.length * (dp_P rows Nb + 2) + 12 * Nb + 25

theorem rp_ex_half (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) (u : ℕ)
    (hu : u < rows.length) (hn : rows.length ≤ Nb) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate rows.length true) (hK : s.K = []) (hYe : s.Y = [])
    (hZe : s.Z = []) (hc : dp_Cl rows s) (hX : s.X = dp_oh u) (hR : s.R = rv E) :
    ExecLe rp_half s.st
      (.norm {s with R := rv (E ++ rp_rowL rows rows.length u ++ [sep])}.st)
      (rp_Ph rows Nb) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h2b := hv_ex_copy (a := 6) (b := 8) (by decide) (by decide) (by decide)
    {s with Y := [true], K := s.N ++ s.K}.st (by simpa using hc.hT)
  simp only [hv_st6, hv_st8, hv_u8] at h2b
  have h3 := rp_ex_inL rows Nb hsep u (by omega) rows.length 0
    {s with Y := [true], K := s.N ++ s.K, Z := s.X ++ s.Z} E
    (by omega) (by simp [hK, hN]) ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩
    hX rfl (by simp [hX, hZe]) hR
  have hz : (dp_oh u).drop (0 + rows.length) = [] := rp_drop_gt u _ (by omega)
  rw [hz] at h3
  have h4 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [], Z := [],
            R := rv (E ++ rp_seg rows u 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h4
  have h5 := dp_ex_em [sep] (E ++ rp_seg rows u 0 rows.length)
    {s with Y := [], K := [], Z := [],
            R := rv (E ++ rp_seg rows u 0 rows.length)} rfl
  refine (h1.seq_norm (h2.seq_norm (h2b.seq_norm
    (h3.seq_norm (h4.seq_norm h5))))).cast ?_ ?_
  · congr 1; cases s; simp_all [rp_rowL, rp_seg, List.range_eq_range']
  · simp only [rp_Ph, hX, hN, dp_length_oh, List.length_singleton, List.length_replicate]
    simp; omega

/-- One gadget `u`: its row twice, then advance `X`. -/
def rp_row : Cmd := .seq rp_half (.seq rp_half (.push 6 false))

/-- The cost of `rp_row`. -/
def rp_Pr (rows : List (List SatSym)) (Nb : ℕ) : ℕ := 2 * rp_Ph rows Nb + 1

theorem rp_ex_row (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) (u : ℕ)
    (hu : u < rows.length) (hn : rows.length ≤ Nb) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate rows.length true) (hK : s.K = []) (hYe : s.Y = [])
    (hZe : s.Z = []) (hc : dp_Cl rows s) (hX : s.X = dp_oh u) (hR : s.R = rv E) :
    ExecLe rp_row s.st
      (.norm {s with R := rv (E ++ (rp_rowL rows rows.length u ++ [sep] ++
        (rp_rowL rows rows.length u ++ [sep]))), X := dp_oh (u + 1)}.st)
      (rp_Pr rows Nb) := by
  have h1 := rp_ex_half rows Nb hsep u hu hn s E hN hK hYe hZe hc hX hR
  have h2 := rp_ex_half rows Nb hsep u hu hn
    {s with R := rv (E ++ rp_rowL rows rows.length u ++ [sep])}
    (E ++ rp_rowL rows rows.length u ++ [sep]) hN hK hYe hZe
    ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl
  have h3 := ExecLe.push 6 false
    ({s with R := rv (E ++ rp_rowL rows rows.length u ++ [sep] ++
      rp_rowL rows rows.length u ++ [sep])} : hv_HS).st
  rw [hv_u6] at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by simp only [rp_Pr]; omega)
  congr 1; cases s; simp_all [dp_oh]

/-- The rows of the gadgets `u, …, u + k - 1`. -/
def rp_rows (rows : List (List SatSym)) (u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap fun u => rp_rowL rows rows.length u ++ [sep] ++
    (rp_rowL rows rows.length u ++ [sep])

/-- The outer loop over `u`, counter `I`. -/
def rp_outL : Cmd := .loop (.pop 5 .brk rp_row rp_row)

theorem rp_ex_outL (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.I = List.replicate k true → s.N = List.replicate rows.length true → s.K = [] →
    s.Y = [] → s.Z = [] → dp_Cl rows s → s.X = dp_oh u → s.R = rv E →
    ExecLe rp_outL s.st
      (.norm {s with R := rv (E ++ rp_rows rows u k), X := dp_oh (u + k), I := []}.st)
      (k * (rp_Pr rows rows.length + 1) + 2)
  | 0, u, s, E, _, hI, _, _, _, _, _, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [rp_rows]) (by omega)
  | k + 1, u, s, E, hk, hI, hN, hK, hY, hZ, hc, hX, hR => by
    have hp := rp_ex_row rows rows.length hsep u (by omega) le_rfl
      {s with I := List.replicate k true} E hN hK hY hZ
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hR
    have ih := rp_ex_outL rows hsep k (u + 1)
      {s with I := List.replicate k true, R := rv (E ++ (rp_rowL rows rows.length u ++ [sep] ++
        (rp_rowL rows rows.length u ++ [sep]))), X := dp_oh (u + 1)}
      (E ++ (rp_rowL rows rows.length u ++ [sep] ++ (rp_rowL rows rows.length u ++ [sep])))
      (by omega) rfl hN hK hY hZ ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩
      rfl rfl
    have hb : ExecLe (.pop 5 .brk rp_row rp_row) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ (rp_rowL rows rows.length u ++ [sep] ++
          (rp_rowL rows rows.length u ++ [sep]))), X := dp_oh (u + 1)}.st)
        (rp_Pr rows rows.length + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [rp_rows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show u + 1 + k = u + (k + 1) by omega]

/-! ## The budget row -/

/-- Print two `zero`s per bit of `S`. -/
def rp_budL : Cmd := .loop (.pop 9 .brk (dp_em [zero, zero]) (dp_em [zero, zero]))

theorem rp_ex_budL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.S = List.replicate k true →
    s.R = rv E → ExecLe rp_budL s.st
      (.norm {s with S := [], R := rv (E ++ List.replicate (2 * k) zero)}.st) (6 * k + 2)
  | 0, s, E, hS, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hS]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hS, hR => by
    have hp := dp_ex_em [zero, zero] E {s with S := List.replicate k true} hR
    have hb : ExecLe (.pop 9 .brk (dp_em [zero, zero]) (dp_em [zero, zero])) s.st (.norm
        {s with S := List.replicate k true, R := rv (E ++ [zero, zero])}.st) 6 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hS, List.replicate_succ]) (by rw [hv_u9]; simpa using hp)
    have ih := rp_ex_budL k {s with S := List.replicate k true, R := rv (E ++ [zero, zero])}
      (E ++ [zero, zero]) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp [List.replicate_succ]

/-- Print the budget row `rp_bud n` (`n` the length of `N`). -/
def rp_budC : Cmd :=
  .seq (copyVia 4 9 10) (.pop 9 .skip .skip (.pop 9 .skip .skip (.pop 9 .skip .skip
    (.seq (dp_em (List.replicate 6 zero)) rp_budL))))

theorem rp_ex_budC (n : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hS : s.S = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe rp_budC s.st (.norm {s with R := rv (E ++ rp_bud n)}.st) (11 * n + 30) := by
  have h1 := hv_ex_copy (a := 4) (b := 9) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st9, hv_u9] at h1
  rw [show s.N ++ s.S = List.replicate n true by simp [hN, hS]] at h1
  refine (h1.seq_norm (T₂ := 6 * n + 21) ?_).cast rfl (by rw [hN, List.length_replicate]; omega)
  match n with
  | 0 =>
    exact (ExecLe.pop_nil (T := 1) (by simp) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all [rp_bud]) (by omega)
  | 1 =>
    refine ExecLe.pop_cons (b := true) (s := []) (T := 26) (by simp) ?_
    rw [hv_u9, if_pos rfl]
    exact (ExecLe.pop_nil (by simp) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all [rp_bud]) (by omega)
  | 2 =>
    refine ExecLe.pop_cons (b := true) (s := [true]) (T := 32) (by simp) ?_
    rw [hv_u9, if_pos rfl]
    refine ExecLe.pop_cons (b := true) (s := []) (T := 31) (by simp) ?_
    rw [hv_u9, if_pos rfl]
    exact (ExecLe.pop_nil (by simp) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all [rp_bud]) (by omega)
  | k + 3 =>
    refine ExecLe.pop_cons (b := true) (s := List.replicate (k + 2) true) (T := 6 * k + 38)
      (by simp [List.replicate_succ]) ?_
    rw [hv_u9, if_pos rfl]
    refine ExecLe.pop_cons (b := true) (s := List.replicate (k + 1) true) (T := 6 * k + 37)
      (by simp [List.replicate_succ]) ?_
    rw [hv_u9, if_pos rfl]
    refine ExecLe.pop_cons (b := true) (s := List.replicate k true) (T := 6 * k + 36)
      (by simp [List.replicate_succ]) ?_
    rw [hv_u9, if_pos rfl]
    have h2 := dp_ex_em (List.replicate 6 zero) E {s with S := List.replicate k true} hR
    have h3 := rp_ex_budL k
      {s with S := List.replicate k true, R := rv (E ++ List.replicate 6 zero)}
      (E ++ List.replicate 6 zero) rfl rfl
    refine ExecLe.cast (T := 2 * (List.replicate 6 zero).length + 1 + (6 * k + 2))
      (h2.seq_norm h3) ?_ (by simp; omega)
    have e : List.replicate 6 zero ++ List.replicate (2 * k) zero =
        List.replicate (2 * (k + 3)) zero := by
      rw [← List.replicate_add]; congr 1; omega
    congr 1; cases s; simp_all [rp_bud]

end Pnp.Karp.RPP
