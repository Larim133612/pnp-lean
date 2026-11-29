import Pnp.Karp.UFVSProgC

/-!
# UNDIRECTED FEEDBACK VERTEX SET, the program (part D): the loops over the triangle rows

`ufp_toutL` (counter `I`, `X = dp_oh (i + 1)`) and `ufp_tinL` (counter `K`, `Y = dp_oh j`) print
`ufp_tRow rows n i j ++ [sep]` for all `i, j < n`, row-major (`ufp_tRows`); `ufp_flat2` turns
the double loop into the single index `p = i n + j`.
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- The triangle rows `(i, j), …, (i, j + k - 1)`. -/
def ufp_tseg (rows : List (List SatSym)) (i j k : ℕ) : List SatSym :=
  (List.range' j k).flatMap fun j => ufp_tRow rows rows.length i j ++ [sep]

/-- The inner loop over `j`, counter `K`. -/
def ufp_tinL : Cmd := .loop (.pop 11 .brk ufp_tp ufp_tp)

theorem ufp_ex_tinL (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i + 2 ≤ Nb) (hn : rows.length ≤ Nb) :
    ∀ (k j : ℕ) (s : hv_HS) (E : List SatSym), j + k ≤ Nb →
    s.K = List.replicate k true → ufp_Ct (kr :: rows) rows.length s → s.X = dp_oh (i + 1) →
    s.Y = dp_oh j → s.R = rv E →
    ExecLe ufp_tinL s.st
      (.norm {s with R := rv (E ++ ufp_tseg rows i j k), Y := dp_oh (j + k), K := []}.st)
      (k * (ufp_Pt (kr :: rows) Nb + 1) + 2)
  | 0, j, s, E, _, hK, _, _, hY, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [ufp_tseg]) (by omega)
  | k + 1, j, s, E, hk, hK, hc, hX, hY, hR => by
    have hc' : ufp_Ct (kr :: rows) rows.length {s with K := List.replicate k true} :=
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := ufp_ex_tp kr rows Nb hsep {s with K := List.replicate k true} E i j hc' hX hY hi
      (by omega) hn hR
    have ih := ufp_ex_tinL kr rows Nb hsep i hi hn k (j + 1)
      {s with K := List.replicate k true, R := rv (E ++ (ufp_tRow rows rows.length i j ++ [sep])),
              Y := dp_oh (j + 1)} (E ++ (ufp_tRow rows rows.length i j ++ [sep])) (by omega) rfl
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl
    have hb : ExecLe (.pop 11 .brk ufp_tp ufp_tp) s.st (.norm
        {s with K := List.replicate k true,
                R := rv (E ++ (ufp_tRow rows rows.length i j ++ [sep])),
                Y := dp_oh (j + 1)}.st) (ufp_Pt (kr :: rows) Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [ufp_tseg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show j + 1 + k = j + (k + 1) by omega]

/-- One block of triangle rows `i`. -/
def ufp_trow : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq ufp_tinL (.seq (drain 7) (.push 6 false))))

/-- The cost of one block. -/
def ufp_Ptr (L : List (List SatSym)) (n Nb : ℕ) : ℕ :=
  n * (ufp_Pt L Nb + 1) + 7 * n + 20

theorem ufp_ex_trow (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) (s : hv_HS)
    (E : List SatSym) (hK : s.K = []) (hYe : s.Y = []) (hc : ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hR : s.R = rv E) :
    ExecLe ufp_trow s.st
      (.norm {s with R := rv (E ++ ufp_tseg rows i 0 rows.length), X := dp_oh (i + 2)}.st)
      (ufp_Ptr (kr :: rows) rows.length (rows.length + 1)) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := ufp_ex_tinL kr rows (rows.length + 1) hsep i (by omega) (by omega) rows.length 0
    {s with Y := [true], K := s.N ++ s.K} E (by omega)
    (by simp [hK, hc.hN])
    ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
      hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl hR
  have h4 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [],
            R := rv (E ++ ufp_tseg rows i 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h4
  have h6 := ExecLe.push 6 false
    ({s with Y := [], K := [], R := rv (E ++ ufp_tseg rows i 0 rows.length)} : hv_HS).st
  rw [hv_u6] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h6)))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [ufp_Ptr, hc.hN, List.length_replicate, dp_length_oh]
    simp; omega

/-- The triangle blocks `i, …, i + k - 1`. -/
def ufp_tRows (rows : List (List SatSym)) (i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun i => ufp_tseg rows i 0 rows.length

/-- The outer loop over `i`, counter `I`. -/
def ufp_toutL : Cmd := .loop (.pop 5 .brk ufp_trow ufp_trow)

theorem ufp_ex_toutL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ rows.length →
    s.I = List.replicate k true → s.K = [] → s.Y = [] → ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.R = rv E →
    ExecLe ufp_toutL s.st
      (.norm {s with R := rv (E ++ ufp_tRows rows i k), X := dp_oh (i + k + 1), I := []}.st)
      (k * (ufp_Ptr (kr :: rows) rows.length (rows.length + 1) + 1) + 2)
  | 0, i, s, E, _, hI, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [ufp_tRows]) (by omega)
  | k + 1, i, s, E, hk, hI, hK, hY, hc, hX, hR => by
    have hc' : ∀ (I X : Str) (R : Str), ufp_Ct (kr :: rows) rows.length {s with I := I, X := X, R := R} :=
      fun _ _ _ => ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF,
        hc.hc.hCT⟩, hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := ufp_ex_trow kr rows hsep i (by omega)
      {s with I := List.replicate k true} E hK hY (hc' _ s.X s.R) hX hR
    have ih := ufp_ex_toutL kr rows hsep k (i + 1)
      {s with I := List.replicate k true, R := rv (E ++ ufp_tseg rows i 0 rows.length),
              X := dp_oh (i + 2)} (E ++ ufp_tseg rows i 0 rows.length) (by omega) rfl
      hK hY (hc' _ _ _) rfl rfl
    have hb : ExecLe (.pop 5 .brk ufp_trow ufp_trow) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ ufp_tseg rows i 0 rows.length),
                X := dp_oh (i + 2)}.st)
        (ufp_Ptr (kr :: rows) rows.length (rows.length + 1) + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [ufp_tRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show i + 1 + k + 1 = i + (k + 1) + 1 by omega]

/-! ## Flattening the double index -/

theorem ufp_flat2 {α : Type} (g : ℕ → ℕ → List α) (m : ℕ) : ∀ n : ℕ,
    (List.range n).flatMap (fun i => (List.range m).flatMap (g i)) =
      (List.range (n * m)).flatMap (fun p => g (p / m) (p % m))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, ufp_flat2 g m n, Nat.succ_mul, List.range_add,
      List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    refine List.flatMap_congr fun p hp => ?_
    have hp' : p < m := List.mem_range.1 hp
    have e1 : (n * m + p) / m = n := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp']; simp
    have e2 : (n * m + p) % m = p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp']
    rw [e1, e2]

theorem ufp_tRows_eq (rows : List (List SatSym)) :
    ufp_tRows rows 0 rows.length =
      ((List.range (rows.length * rows.length)).map
        (fun p => ufp_tRow rows rows.length (p / rows.length) (p % rows.length))).flatMap
          (· ++ [sep]) := by
  rw [List.flatMap_map, ← ufp_flat2 (fun i j => ufp_tRow rows rows.length i j ++ [sep])]
  simp only [ufp_tRows, ufp_tseg, ← List.range_eq_range']

theorem ufp_M_eq (rows : List (List SatSym)) :
    (ufp_M rows).flatMap (· ++ [sep]) = ufp_oRows rows 0 rows.length ++ ufp_tRows rows 0 rows.length := by
  rw [ufp_tRows_eq, ufp_M, List.flatMap_append]
  congr 1
  simp only [ufp_oRows, List.flatMap_map, ← List.range_eq_range']

end Pnp.Karp.UFVS
