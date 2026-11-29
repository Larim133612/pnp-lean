import Pnp.Karp.TFISProgA

/-!
# Triangle-free INDEPENDENT SET, the reduction program (part B): the loops over the gadgets

`tfp_toutL` (counter `I`, `X = dp_oh (i + 1)`) and `tfp_tinL` (counter `K`, `Y = dp_oh j`,
`P = (dp_oh i).drop j`) print `tfp_item rows n i j (2 (i n + j))` for all `i, j < n`, row-major
(`tfp_pRows`), with the padding counter `F` (two bits per gadget); `tfp_pRows_eq` turns this
into the gadget rows `tfRows` of `TFI`.
-/

namespace Pnp.Karp.TFIS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

/-- The per-gadget cost used in the loops. -/
def tfp_PT (L rows : List (List SatSym)) : ℕ :=
  tfp_Pt L (rows.length + 1) (2 * rows.length * rows.length)

theorem tfp_m_lt (n i j : ℕ) (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this; omega

/-- The gadgets `(i, j), …, (i, j + k - 1)`. -/
def tfp_seg (rows : List (List SatSym)) (i j k : ℕ) : List SatSym :=
  (List.range' j k).flatMap fun j =>
    tfp_item rows rows.length i j (2 * (i * rows.length + j))

/-- The inner loop over `j`, counter `K`. -/
def tfp_tinL : Cmd := .loop (.pop 11 .brk tfp_tp tfp_tp)

theorem tfp_ex_tinL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) :
    ∀ (k j : ℕ) (s : hv_HS) (E : List SatSym), j + k ≤ rows.length →
    s.K = List.replicate k true → UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.Y = dp_oh j → s.P = (dp_oh i).drop j →
    s.F = List.replicate (2 * (i * rows.length + j)) true → s.R = rv E →
    ExecLe tfp_tinL s.st
      (.norm {s with R := rv (E ++ tfp_seg rows i j k), Y := dp_oh (j + k), K := [],
                     P := (dp_oh i).drop (j + k),
                     F := List.replicate (2 * (i * rows.length + (j + k))) true}.st)
      (k * (tfp_PT (kr :: rows) rows + 1) + 2)
  | 0, j, s, E, _, hK, _, _, hY, hP, hF, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [tfp_seg]) (by omega)
  | k + 1, j, s, E, hk, hK, hc, hX, hY, hP, hF, hR => by
    have hc' : UFVS.ufp_Ct (kr :: rows) rows.length {s with K := List.replicate k true} :=
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hm := tfp_m_lt rows.length i j hi (by omega)
    have hp := tfp_ex_tp kr rows (rows.length + 1) (2 * rows.length * rows.length) hsep
      {s with K := List.replicate k true} E i j _ hc' hX hY hP hF
      (by rw [Nat.mul_assoc]; omega) (by omega) (by omega) hi (by omega) (by omega) hR
    have ih := tfp_ex_tinL kr rows hsep i hi k (j + 1)
      {s with K := List.replicate k true,
              R := rv (E ++ tfp_item rows rows.length i j (2 * (i * rows.length + j))),
              Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1),
              F := List.replicate (2 * (i * rows.length + j) + 2) true}
      (E ++ tfp_item rows rows.length i j (2 * (i * rows.length + j))) (by omega) rfl
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl
        (by rw [show 2 * (i * rows.length + (j + 1)) = 2 * (i * rows.length + j) + 2 by ring]) rfl
    have hb : ExecLe (.pop 11 .brk tfp_tp tfp_tp) s.st (.norm
        {s with K := List.replicate k true,
                R := rv (E ++ tfp_item rows rows.length i j (2 * (i * rows.length + j))),
                Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1),
                F := List.replicate (2 * (i * rows.length + j) + 2) true}.st)
        (tfp_PT (kr :: rows) rows + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa [tfp_PT] using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [tfp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show j + 1 + k = j + (k + 1) by omega]

/-- One block of gadgets `i`. -/
def tfp_trow : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq (copyVia 6 2 10)
    (.seq (.pop 2 .skip .skip .skip) (.seq tfp_tinL (.seq (drain 7) (.seq (drain 2)
    (.push 6 false)))))))

/-- The cost of one block. -/
def tfp_Ptr (L rows : List (List SatSym)) : ℕ :=
  rows.length * (tfp_PT L rows + 1) + 14 * rows.length + 40

theorem tfp_ex_trow (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) (s : hv_HS)
    (E : List SatSym) (hK : s.K = []) (hYe : s.Y = []) (hPe : s.P = [])
    (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hF : s.F = List.replicate (2 * (i * rows.length)) true)
    (hR : s.R = rv E) :
    ExecLe tfp_trow s.st
      (.norm {s with R := rv (E ++ tfp_seg rows i 0 rows.length), X := dp_oh (i + 2),
                     F := List.replicate (2 * ((i + 1) * rows.length)) true}.st)
      (tfp_Ptr (kr :: rows) rows) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := hv_ex_copy (a := 6) (b := 2) (by decide) (by decide) (by decide)
    {s with Y := [true], K := s.N ++ s.K}.st (by simpa using hc.hc.hT)
  simp only [hv_st6, hv_st2, hv_u2] at h3
  have h4 : ExecLe (.pop 2 .skip .skip .skip)
      {s with Y := [true], K := s.N ++ s.K, P := s.X ++ s.P}.st
      (.norm {s with Y := [true], K := s.N ++ s.K, P := dp_oh i}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [hX, hPe, dp_oh]
  have h5 := tfp_ex_tinL kr rows hsep i hi rows.length 0
    {s with Y := [true], K := s.N ++ s.K, P := dp_oh i} E (by omega)
    (by simp [hK, hc.hN])
    ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
      hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl (by simpa using hF) hR
  have h6 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ tfp_seg rows i 0 rows.length),
            F := List.replicate (2 * (i * rows.length + (0 + rows.length))) true}.st
  simp only [hv_st7, hv_u7] at h6
  have h7 := hv_ex_drain 2
    {s with Y := [], K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ tfp_seg rows i 0 rows.length),
            F := List.replicate (2 * (i * rows.length + (0 + rows.length))) true}.st
  simp only [hv_st2, hv_u2] at h7
  have h8 := ExecLe.push 6 false
    ({s with Y := [], K := [], P := [], R := rv (E ++ tfp_seg rows i 0 rows.length),
             F := List.replicate (2 * (i * rows.length + (0 + rows.length))) true} : hv_HS).st
  rw [hv_u6] at h8
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm h8))))))).cast ?_ ?_
  · have e : i * rows.length + (0 + rows.length) = (i + 1) * rows.length := by ring
    rw [e]
    congr 1; cases s; simp_all [dp_oh]
  · simp only [tfp_Ptr, hc.hN, hX, hPe, List.length_replicate, dp_length_oh, List.length_drop]
    simp; omega

/-- The gadget blocks `i, …, i + k - 1`. -/
def tfp_pRows (rows : List (List SatSym)) (i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun i => tfp_seg rows i 0 rows.length

/-- The outer loop over `i`, counter `I`. -/
def tfp_toutL : Cmd := .loop (.pop 5 .brk tfp_trow tfp_trow)

theorem tfp_ex_toutL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ rows.length →
    s.I = List.replicate k true → s.K = [] → s.Y = [] → s.P = [] →
    UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.F = List.replicate (2 * (i * rows.length)) true → s.R = rv E →
    ExecLe tfp_toutL s.st
      (.norm {s with R := rv (E ++ tfp_pRows rows i k), X := dp_oh (i + k + 1), I := [],
                     F := List.replicate (2 * ((i + k) * rows.length)) true}.st)
      (k * (tfp_Ptr (kr :: rows) rows + 1) + 2)
  | 0, i, s, E, _, hI, _, _, _, _, hX, hF, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [tfp_pRows]) (by omega)
  | k + 1, i, s, E, hk, hI, hK, hY, hP, hc, hX, hF, hR => by
    have hc' : ∀ (I X F : Str) (R : Str),
        UFVS.ufp_Ct (kr :: rows) rows.length {s with I := I, X := X, F := F, R := R} :=
      fun _ _ _ _ => ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF,
        hc.hc.hCT⟩, hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := tfp_ex_trow kr rows hsep i (by omega)
      {s with I := List.replicate k true} E hK hY hP (hc' _ s.X s.F s.R) hX hF hR
    have ih := tfp_ex_toutL kr rows hsep k (i + 1)
      {s with I := List.replicate k true, R := rv (E ++ tfp_seg rows i 0 rows.length),
              X := dp_oh (i + 2), F := List.replicate (2 * ((i + 1) * rows.length)) true}
      (E ++ tfp_seg rows i 0 rows.length) (by omega) rfl
      hK hY hP (hc' _ _ _ _) rfl rfl rfl
    have hb : ExecLe (.pop 5 .brk tfp_trow tfp_trow) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ tfp_seg rows i 0 rows.length),
                X := dp_oh (i + 2), F := List.replicate (2 * ((i + 1) * rows.length)) true}.st)
        (tfp_Ptr (kr :: rows) rows + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [tfp_pRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show i + 1 + k + 1 = i + (k + 1) + 1 by omega, show i + 1 + k = i + (k + 1) by omega]

/-! ## The printed gadgets are those of `TFI` -/

theorem tfp_rowA (n i m : ℕ) (b : Bool) (hi : i < n) :
    pkp_xr n (if b then dp_oh i else []) [] ++ (List.replicate m zero ++ [zero, pos]) =
      (List.range (n + m + 2)).map
        (fun c => if c = n + m + 1 ∨ (b = true ∧ c = i) then pos else zero) := by
  rw [pkp_xr_eq, show n + m + 2 = n + (m + 2) by omega, List.range_add, List.map_append,
    List.map_map]
  congr 1
  · refine List.map_congr_left (fun c hc => ?_)
    have hc' : c < n := List.mem_range.1 hc
    have hne : c ≠ n + m + 1 := by omega
    cases b <;> simp [UFVS.ufp_oh_get, dp_sym, hne]
  · rw [List.range_succ, List.range_succ, List.map_append, List.map_append]
    have h1 : List.map ((fun c => if c = n + m + 1 ∨ (b = true ∧ c = i) then pos else zero) ∘
        (fun x => n + x)) (List.range m) = List.replicate m zero := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hc
      simp only [Function.comp]; rw [if_neg (by omega)]
    rw [h1]
    simp only [List.map_cons, List.map_nil, Function.comp, List.append_assoc]
    rw [if_neg (by omega), if_pos (by omega)]
    rfl

theorem tfp_rowB (n j : ℕ) (b : Bool) :
    pkp_xr n [] (if b then dp_oh j else []) =
      (List.range n).map (fun c => if b = true ∧ c = j then pos else zero) := by
  rw [pkp_xr_eq]
  refine List.map_congr_left (fun c _ => ?_)
  cases b <;> simp [UFVS.ufp_oh_get, dp_sym]

theorem tfp_e_iff (rows : List (List SatSym)) (p : ℕ) :
    tfp_e rows (p / rows.length) (p % rows.length) = true ↔ tE rows p := by
  simp only [tfp_e, tE, tAdj, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    UFVS.ufp_isPos]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

theorem tfp_item_eq (rows : List (List SatSym)) (p : ℕ) (hp : p < rows.length * rows.length) :
    tfp_item rows rows.length (p / rows.length) (p % rows.length) (2 * p) =
      (tfRows rows p).flatMap (· ++ [sep]) := by
  have hn : 0 < rows.length := by
    rcases Nat.eq_zero_or_pos rows.length with h | h
    · rw [h] at hp; omega
    · exact h
  have hi : p / rows.length < rows.length := (Nat.div_lt_iff_lt_mul hn).2 hp
  have hA := tfp_rowA rows.length (p / rows.length) (2 * p) (tfp_e rows (p / rows.length)
    (p % rows.length)) hi
  have hB := tfp_rowB rows.length (p % rows.length)
    (tfp_e rows (p / rows.length) (p % rows.length))
  simp only [tfp_item, tfRows, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  simp only [tfp_e_iff] at hA hB ⊢
  rw [← hA, ← hB]
  simp

theorem tfp_pRows_eq (rows : List (List SatSym)) :
    tfp_pRows rows 0 rows.length =
      (List.range (rows.length * rows.length)).flatMap
        (fun p => (tfRows rows p).flatMap (· ++ [sep])) := by
  have key := UFVS.ufp_flat2
    (fun i j => tfp_item rows rows.length i j (2 * (i * rows.length + j))) rows.length
    rows.length
  have e2 : ∀ p ∈ List.range (rows.length * rows.length),
      tfp_item rows rows.length (p / rows.length) (p % rows.length)
        (2 * (p / rows.length * rows.length + p % rows.length)) =
      (tfRows rows p).flatMap (· ++ [sep]) := by
    intro p hp
    rw [Nat.div_add_mod']
    exact tfp_item_eq rows p (List.mem_range.1 hp)
  rw [← List.flatMap_congr e2, ← key]
  simp only [tfp_pRows, tfp_seg, ← List.range_eq_range']

end Pnp.Karp.TFIS
