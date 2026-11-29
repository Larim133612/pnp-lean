import Pnp.Karp.POKnapProgB

/-!
# PARTIALLY ORDERED KNAPSACK, the reduction program (part C): the loops over the pair items

`pkp_toutL` (counter `I`, `X = dp_oh (i + 1)`) and `pkp_tinL` (counter `K`, `Y = dp_oh j`,
`P = (dp_oh i).drop j`) print `pkp_item rows n i j` for all `i, j < n`, row-major
(`pkp_pRows`); `pkp_pRows_eq` turns this into the pair items of `pkItems`.
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- The pair items `(i, j), …, (i, j + k - 1)`. -/
def pkp_seg (rows : List (List SatSym)) (i j k : ℕ) : List SatSym :=
  (List.range' j k).flatMap fun j => pkp_item rows rows.length i j

/-- The inner loop over `j`, counter `K`. -/
def pkp_tinL : Cmd := .loop (.pop 11 .brk pkp_tp pkp_tp)

theorem pkp_ex_tinL (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i + 2 ≤ Nb) (hn : rows.length ≤ Nb) :
    ∀ (k j : ℕ) (s : hv_HS) (E : List SatSym), j + k ≤ Nb →
    s.K = List.replicate k true → UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.Y = dp_oh j → s.P = (dp_oh i).drop j → s.R = rv E →
    ExecLe pkp_tinL s.st
      (.norm {s with R := rv (E ++ pkp_seg rows i j k), Y := dp_oh (j + k), K := [],
                     P := (dp_oh i).drop (j + k)}.st)
      (k * (pkp_Pt (kr :: rows) Nb + 1) + 2)
  | 0, j, s, E, _, hK, _, _, hY, hP, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [pkp_seg]) (by omega)
  | k + 1, j, s, E, hk, hK, hc, hX, hY, hP, hR => by
    have hc' : UFVS.ufp_Ct (kr :: rows) rows.length {s with K := List.replicate k true} :=
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := pkp_ex_tp kr rows Nb hsep {s with K := List.replicate k true} E i j hc' hX hY hP
      hi (by omega) hn hR
    have ih := pkp_ex_tinL kr rows Nb hsep i hi hn k (j + 1)
      {s with K := List.replicate k true, R := rv (E ++ pkp_item rows rows.length i j),
              Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}
      (E ++ pkp_item rows rows.length i j) (by omega) rfl
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk pkp_tp pkp_tp) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ pkp_item rows rows.length i j),
                Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}.st) (pkp_Pt (kr :: rows) Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [pkp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show j + 1 + k = j + (k + 1) by omega]

/-- One block of pair items `i`. -/
def pkp_trow : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq (copyVia 6 2 10)
    (.seq (.pop 2 .skip .skip .skip) (.seq pkp_tinL (.seq (drain 7) (.seq (drain 2)
    (.push 6 false)))))))

/-- The cost of one block. -/
def pkp_Ptr (L : List (List SatSym)) (n Nb : ℕ) : ℕ :=
  n * (pkp_Pt L Nb + 1) + 14 * n + 40

theorem pkp_ex_trow (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) (s : hv_HS)
    (E : List SatSym) (hK : s.K = []) (hYe : s.Y = []) (hPe : s.P = [])
    (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hR : s.R = rv E) :
    ExecLe pkp_trow s.st
      (.norm {s with R := rv (E ++ pkp_seg rows i 0 rows.length), X := dp_oh (i + 2)}.st)
      (pkp_Ptr (kr :: rows) rows.length (rows.length + 1)) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := hv_ex_copy (a := 6) (b := 2) (by decide) (by decide) (by decide)
    {s with Y := [true], K := s.N ++ s.K}.st (by simpa using hc.hc.hT)
  simp only [hv_st6, hv_st2, hv_u2] at h3
  have h4 : ExecLe (.pop 2 .skip .skip .skip)
      {s with Y := [true], K := s.N ++ s.K, P := s.X ++ s.P}.st (.norm {s with Y := [true], K := s.N ++ s.K, P := dp_oh i}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [hX, hPe, dp_oh]
  have h5 := pkp_ex_tinL kr rows (rows.length + 1) hsep i (by omega) (by omega) rows.length 0
    {s with Y := [true], K := s.N ++ s.K, P := dp_oh i} E (by omega)
    (by simp [hK, hc.hN])
    ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
      hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl hR
  have h6 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ pkp_seg rows i 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h6
  have h7 := hv_ex_drain 2
    {s with Y := [], K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ pkp_seg rows i 0 rows.length)}.st
  simp only [hv_st2, hv_u2] at h7
  have h8 := ExecLe.push 6 false
    ({s with Y := [], K := [], P := [], R := rv (E ++ pkp_seg rows i 0 rows.length)} : hv_HS).st
  rw [hv_u6] at h8
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm h8))))))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [pkp_Ptr, hc.hN, hX, hPe, List.length_replicate, dp_length_oh, List.length_drop]
    simp; omega

/-- The pair blocks `i, …, i + k - 1`. -/
def pkp_pRows (rows : List (List SatSym)) (i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun i => pkp_seg rows i 0 rows.length

/-- The outer loop over `i`, counter `I`. -/
def pkp_toutL : Cmd := .loop (.pop 5 .brk pkp_trow pkp_trow)

theorem pkp_ex_toutL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ rows.length →
    s.I = List.replicate k true → s.K = [] → s.Y = [] → s.P = [] →
    UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.R = rv E →
    ExecLe pkp_toutL s.st
      (.norm {s with R := rv (E ++ pkp_pRows rows i k), X := dp_oh (i + k + 1), I := []}.st)
      (k * (pkp_Ptr (kr :: rows) rows.length (rows.length + 1) + 1) + 2)
  | 0, i, s, E, _, hI, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [pkp_pRows]) (by omega)
  | k + 1, i, s, E, hk, hI, hK, hY, hP, hc, hX, hR => by
    have hc' : ∀ (I X : Str) (R : Str),
        UFVS.ufp_Ct (kr :: rows) rows.length {s with I := I, X := X, R := R} :=
      fun _ _ _ => ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF,
        hc.hc.hCT⟩, hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := pkp_ex_trow kr rows hsep i (by omega)
      {s with I := List.replicate k true} E hK hY hP (hc' _ s.X s.R) hX hR
    have ih := pkp_ex_toutL kr rows hsep k (i + 1)
      {s with I := List.replicate k true, R := rv (E ++ pkp_seg rows i 0 rows.length),
              X := dp_oh (i + 2)} (E ++ pkp_seg rows i 0 rows.length) (by omega) rfl
      hK hY hP (hc' _ _ _) rfl rfl
    have hb : ExecLe (.pop 5 .brk pkp_trow pkp_trow) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ pkp_seg rows i 0 rows.length),
                X := dp_oh (i + 2)}.st)
        (pkp_Ptr (kr :: rows) rows.length (rows.length + 1) + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [pkp_pRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show i + 1 + k + 1 = i + (k + 1) + 1 by omega]

/-! ## The printed pair items are those of `pkItems` -/

theorem pkp_item_eq (rows : List (List SatSym)) (p : ℕ) :
    pkp_item rows rows.length (p / rows.length) (p % rows.length) =
      (pairItem rows p).flatMap (· ++ [sep]) := by
  simp only [pkp_item, pairItem, pkp_val, isE, pkp_orow_eq, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc]
  split_ifs <;> simp

theorem pkp_pRows_eq (rows : List (List SatSym)) :
    pkp_pRows rows 0 rows.length =
      (List.range (rows.length * rows.length)).flatMap
        (fun p => (pairItem rows p).flatMap (· ++ [sep])) := by
  rw [← List.flatMap_congr (fun p _ => pkp_item_eq rows p),
    ← UFVS.ufp_flat2 (fun i j => pkp_item rows rows.length i j)]
  simp only [pkp_pRows, pkp_seg, ← List.range_eq_range']

end Pnp.Karp.POKnap
