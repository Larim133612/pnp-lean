import Pnp.Karp.PCSProgA

/-!
# PRECEDENCE CONSTRAINED SCHEDULING, the reduction program (part B): the pair rows

As the pair items of the POKNAP program (`Pnp/Karp/POKnapProgB.lean`, `POKnapProgC.lean`), in
the layout `hv_HS`, with `F = true ^ f` (`f = n + n² + (M - J)`): for `i, j < n`, `pp_tp`
prints the row `tRow n i j` if `i < j` and both entries `(i, j)`, `(j, i)` are `pos` (an edge),
otherwise `zero ^ f pos`; then `sep`.  `pp_toutL` / `pp_tinL` loop over all pairs, row-major.
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

/-! ## The non-edge row -/

def pp_ne : Cmd := .seq (copyVia 13 8 10) (.seq pkp_zL (dp_em [pos]))

theorem pp_ex_ne (f : ℕ) (s : hv_HS) (E : List SatSym) (hF : s.F = List.replicate f true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe pp_ne s.st (.norm {s with R := rv (E ++ (List.replicate f zero ++ [pos]))}.st)
      (10 * f + 10) := by
  have h1 := hv_ex_copy (a := 13) (b := 8) (by decide) (by decide) (by decide) s.st
    (by simpa using hT)
  simp only [hv_st13, hv_st8, hv_u8] at h1
  have h2 := pkp_ex_zL f {s with Z := s.F ++ s.Z} E (by simp [hF, hZ]) hR
  have h3 := dp_ex_em [pos] (E ++ List.replicate f zero)
    {s with Z := [], R := rv (E ++ List.replicate f zero)} rfl
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 1; cases s; simp_all [List.append_assoc]
  · simp [hF]; omega

/-! ## The edge test with two continuations -/

def pp_edge (A B : Cmd) : Cmd :=
  .seq (hv_scanP 6 7) (.pop 14 B B (.seq pkp_scan2 (.pop 14 B B A)))

theorem pp_ex_edge (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (E : List SatSym) (i j : ℕ)
    (hc : dp_Cl (kr :: rows) s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hi : i + 2 ≤ Nb) (hj : j < Nb)
    (A B : Cmd) (wA wB : List SatSym) (TA TB : ℕ)
    (hA : ExecLe A s.st (.norm {s with R := rv (E ++ wA)}.st) TA)
    (hB : ExecLe B s.st (.norm {s with R := rv (E ++ wB)}.st) TB) :
    ExecLe (pp_edge A B) s.st
      (.norm {s with R := rv (E ++ if ent rows i j = pos ∧ ent rows j i = pos then wA
        else wB)}.st) (pkp_Pe (kr :: rows) Nb + TA + TB) := by
  have hc0 := hc
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have hXl : s.X.length ≤ Nb := by rw [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by rw [hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 (kr :: rows) Nb s false hsep hM hQ hCC hG hT
    (by simp [hH, CookLevin.fl]) hRF hCT hXl hYl
  have e1 : ({s with H := CookLevin.fl (false || hv_goS s.Y (kr :: rows) s.X)} : hv_HS) =
      {s with H := CookLevin.fl (isPos (ent rows i j))} := by
    rw [hX, hY, pkp_scan_eq]; simp
  have h1' := h1.cast (congrArg (fun t : hv_HS => Res.norm t.st) e1) le_rfl
  have hs : ({s with H := []} : hv_HS) = s := by cases s; simp_all
  have hs0 : ({s with H := CookLevin.fl false} : hv_HS) = s := by
    cases s; simp_all [CookLevin.fl]
  refine (h1'.seq_norm (T₂ := UFVS.ufp_P (kr :: rows) Nb + 20 * Nb + TA + TB + 25) ?_).cast rfl ?_
  · cases hb : isPos (ent rows i j)
    · have hne : ¬ ent rows i j = pos := fun h => by rw [h] at hb; simp [isPos] at hb
      rw [hs0]
      refine (ExecLe.pop_nil (by simpa [CookLevin.fl] using hH) hB).cast ?_ (by omega)
      rw [if_neg (fun h => hne h.1)]
    · have hp : ent rows i j = pos := (UFVS.ufp_isPos _).1 hb
      refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      rw [if_pos rfl, hv_u14, hs]
      have h2 := pkp_ex_scan2 kr rows Nb hsep s i j hc0 hX hY hi hj
      refine h2.seq_norm (T₂ := TA + TB + 1) ?_ |>.cast rfl (by omega)
      cases hb2 : isPos (ent rows j i)
      · have hne : ¬ ent rows j i = pos := fun h => by rw [h] at hb2; simp [isPos] at hb2
        rw [hs0]
        refine (ExecLe.pop_nil (by simpa [CookLevin.fl] using hH) hB).cast ?_ (by omega)
        rw [if_neg (fun h => hne h.2)]
      · have hp2 : ent rows j i = pos := (UFVS.ufp_isPos _).1 hb2
        refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
        rw [if_pos rfl, hv_u14, hs]
        refine hA.cast ?_ (by omega)
        rw [if_pos ⟨hp, hp2⟩]
  · simp only [pkp_Pe, UFVS.ufp_P, hM]; omega

/-! ## One pair row -/

/-- The printed row of the pair `(i, j)`. -/
def pp_prow (rows : List (List SatSym)) (n f i j : ℕ) : List SatSym :=
  (if i < j ∧ ent rows i j = pos ∧ ent rows j i = pos then pkp_orow n i j
    else List.replicate f zero ++ [pos]) ++ [sep]

def pp_tp : Cmd :=
  .seq (.pop 2 (pp_edge pkp_tri pp_ne) pp_ne pp_ne) (.seq (dp_em [sep]) (.push 7 false))

/-- The cost of one pair row. -/
def pp_Pt (L : List (List SatSym)) (Nb f : ℕ) : ℕ := pkp_Pe L Nb + 40 * Nb + 10 * f + 60

theorem pp_ex_tp (kr : List SatSym) (rows : List (List SatSym)) (Nb f : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (i j : ℕ) (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hF : s.F = List.replicate f true)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hP : s.P = (dp_oh i).drop j)
    (hi : i + 2 ≤ Nb) (hj : j < Nb) (hn : rows.length ≤ Nb) (hR : s.R = rv E) :
    ExecLe pp_tp s.st
      (.norm {s with R := rv (E ++ pp_prow rows rows.length f i j),
                     Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}.st)
      (pp_Pt (kr :: rows) Nb f) := by
  obtain ⟨hcl, hN, hXC, hS, hZ⟩ := hc
  set w := if i < j ∧ ent rows i j = pos ∧ ent rows j i = pos then pkp_orow rows.length i j
    else List.replicate f zero ++ [pos]
  have h2 : ExecLe (.pop 2 (pp_edge pkp_tri pp_ne) pp_ne pp_ne) s.st
      (.norm {s with R := rv (E ++ w), P := (dp_oh i).drop (j + 1)}.st)
      (pkp_Pe (kr :: rows) Nb + 40 * Nb + 10 * f + 51) := by
    rcases hW : (dp_oh i).drop j with _ | ⟨b, W⟩
    · have hij : i < j := by
        have := congrArg List.length hW; simp [dp_length_oh] at this; omega
      have hd : (dp_oh i).drop (j + 1) = [] := by
        rw [← List.drop_drop, hW]; rfl
      have hP' : s.P = [] := by rw [hP, hW]
      have hA := pkp_ex_tri rows.length Nb i j s E hN hX hY hXC hS hZ hcl.hT hR hi hj hn
      have hB := pp_ex_ne f s E hF hZ hcl.hT hR
      have he := pp_ex_edge kr rows Nb hsep s E i j
        ⟨hcl.hM, hcl.hQ, hcl.hCC, hcl.hG, hcl.hT, hcl.hH, hcl.hRF, hcl.hCT⟩ hX hY hi hj
        pkp_tri pp_ne _ _ _ _ hA hB
      have hw : w = if ent rows i j = pos ∧ ent rows j i = pos then pkp_orow rows.length i j
          else List.replicate f zero ++ [pos] := by
        simp only [w, hij, true_and]
      refine (ExecLe.pop_nil (by simp [hP']) he).cast ?_ (by omega)
      rw [hd, hw]
      cases s; simp only at hP'; subst hP'; rfl
    · have hij : ¬ i < j := by
        have := congrArg List.length hW; simp [dp_length_oh] at this; omega
      have hd : (dp_oh i).drop (j + 1) = W := by
        rw [← List.drop_drop, hW]; rfl
      have hw : w = List.replicate f zero ++ [pos] := by simp [w, hij]
      have hP' : s.P = b :: W := by rw [hP, hW]
      have hB := pp_ex_ne f {s with P := W} E hF hZ hcl.hT hR
      have hB' : ExecLe pp_ne (update s.st 2 W)
          (.norm {s with R := rv (E ++ w), P := (dp_oh i).drop (j + 1)}.st) (10 * f + 10) := by
        rw [hv_u2, hd, hw]; exact hB
      exact (ExecLe.pop_same (b := b) (s := W) (by simp [hP']) hB').cast rfl (by omega)
  set s2 : hv_HS := {s with R := rv (E ++ w), P := (dp_oh i).drop (j + 1)}
  have h3 := dp_ex_em [sep] (E ++ w) s2 rfl
  have h4 := ExecLe.push 7 false ({s2 with R := rv (E ++ w ++ [sep])} : hv_HS).st
  rw [hv_u7] at h4
  refine (h2.seq_norm (h3.seq_norm h4)).cast ?_ ?_
  · congr 1; cases s; simp_all [s2, dp_oh, pp_prow, w, List.append_assoc]
  · simp only [pp_Pt]; simp

/-! ## The loops -/

/-- The pair rows `(i, j), …, (i, j + k - 1)`. -/
def pp_seg (rows : List (List SatSym)) (f i j k : ℕ) : List SatSym :=
  (List.range' j k).flatMap fun j => pp_prow rows rows.length f i j

def pp_tinL : Cmd := .loop (.pop 11 .brk pp_tp pp_tp)

theorem pp_ex_tinL (kr : List SatSym) (rows : List (List SatSym)) (Nb f : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i + 2 ≤ Nb) (hn : rows.length ≤ Nb) :
    ∀ (k j : ℕ) (s : hv_HS) (E : List SatSym), j + k ≤ Nb →
    s.K = List.replicate k true → UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.F = List.replicate f true →
    s.X = dp_oh (i + 1) → s.Y = dp_oh j → s.P = (dp_oh i).drop j → s.R = rv E →
    ExecLe pp_tinL s.st
      (.norm {s with R := rv (E ++ pp_seg rows f i j k), Y := dp_oh (j + k), K := [],
                     P := (dp_oh i).drop (j + k)}.st)
      (k * (pp_Pt (kr :: rows) Nb f + 1) + 2)
  | 0, j, s, E, _, hK, _, _, _, hY, hP, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [pp_seg]) (by omega)
  | k + 1, j, s, E, hk, hK, hc, hF, hX, hY, hP, hR => by
    have hc' : UFVS.ufp_Ct (kr :: rows) rows.length {s with K := List.replicate k true} :=
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := pp_ex_tp kr rows Nb f hsep {s with K := List.replicate k true} E i j hc' hF hX hY
      hP hi (by omega) hn hR
    have ih := pp_ex_tinL kr rows Nb f hsep i hi hn k (j + 1)
      {s with K := List.replicate k true, R := rv (E ++ pp_prow rows rows.length f i j),
              Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}
      (E ++ pp_prow rows rows.length f i j) (by omega) rfl
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hF hX rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk pp_tp pp_tp) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ pp_prow rows rows.length f i j),
                Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}.st)
        (pp_Pt (kr :: rows) Nb f + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [pp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show j + 1 + k = j + (k + 1) by omega]

def pp_trow : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq (copyVia 6 2 10)
    (.seq (.pop 2 .skip .skip .skip) (.seq pp_tinL (.seq (drain 7) (.seq (drain 2)
    (.push 6 false)))))))

def pp_Ptr (L : List (List SatSym)) (n Nb f : ℕ) : ℕ :=
  n * (pp_Pt L Nb f + 1) + 14 * n + 40

theorem pp_ex_trow (kr : List SatSym) (rows : List (List SatSym)) (f : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) (s : hv_HS)
    (E : List SatSym) (hK : s.K = []) (hYe : s.Y = []) (hPe : s.P = [])
    (hc : UFVS.ufp_Ct (kr :: rows) rows.length s) (hF : s.F = List.replicate f true)
    (hX : s.X = dp_oh (i + 1)) (hR : s.R = rv E) :
    ExecLe pp_trow s.st
      (.norm {s with R := rv (E ++ pp_seg rows f i 0 rows.length), X := dp_oh (i + 2)}.st)
      (pp_Ptr (kr :: rows) rows.length (rows.length + 1) f) := by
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
  have h5 := pp_ex_tinL kr rows (rows.length + 1) f hsep i (by omega) (by omega) rows.length 0
    {s with Y := [true], K := s.N ++ s.K, P := dp_oh i} E (by omega)
    (by simp [hK, hc.hN])
    ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
      hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hF hX rfl rfl hR
  have h6 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ pp_seg rows f i 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h6
  have h7 := hv_ex_drain 2
    {s with Y := [], K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ pp_seg rows f i 0 rows.length)}.st
  simp only [hv_st2, hv_u2] at h7
  have h8 := ExecLe.push 6 false
    ({s with Y := [], K := [], P := [], R := rv (E ++ pp_seg rows f i 0 rows.length)} :
      hv_HS).st
  rw [hv_u6] at h8
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm h8))))))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [pp_Ptr, hc.hN, hX, List.length_replicate, dp_length_oh, List.length_drop]
    simp; omega

def pp_pRows (rows : List (List SatSym)) (f i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun i => pp_seg rows f i 0 rows.length

def pp_toutL : Cmd := .loop (.pop 5 .brk pp_trow pp_trow)

theorem pp_ex_toutL (kr : List SatSym) (rows : List (List SatSym)) (f : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ rows.length →
    s.I = List.replicate k true → s.K = [] → s.Y = [] → s.P = [] →
    UFVS.ufp_Ct (kr :: rows) rows.length s → s.F = List.replicate f true →
    s.X = dp_oh (i + 1) → s.R = rv E →
    ExecLe pp_toutL s.st
      (.norm {s with R := rv (E ++ pp_pRows rows f i k), X := dp_oh (i + k + 1), I := []}.st)
      (k * (pp_Ptr (kr :: rows) rows.length (rows.length + 1) f + 1) + 2)
  | 0, i, s, E, _, hI, _, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [pp_pRows]) (by omega)
  | k + 1, i, s, E, hk, hI, hK, hY, hP, hc, hF, hX, hR => by
    have hc' : ∀ (I X : Str) (R : Str),
        UFVS.ufp_Ct (kr :: rows) rows.length {s with I := I, X := X, R := R} :=
      fun _ _ _ => ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF,
        hc.hc.hCT⟩, hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := pp_ex_trow kr rows f hsep i (by omega)
      {s with I := List.replicate k true} E hK hY hP (hc' _ s.X s.R) hF hX hR
    have ih := pp_ex_toutL kr rows f hsep k (i + 1)
      {s with I := List.replicate k true, R := rv (E ++ pp_seg rows f i 0 rows.length),
              X := dp_oh (i + 2)} (E ++ pp_seg rows f i 0 rows.length) (by omega) rfl
      hK hY hP (hc' _ _ _) hF rfl rfl
    have hb : ExecLe (.pop 5 .brk pp_trow pp_trow) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ pp_seg rows f i 0 rows.length),
                X := dp_oh (i + 2)}.st)
        (pp_Ptr (kr :: rows) rows.length (rows.length + 1) f + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [pp_pRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show i + 1 + k + 1 = i + (k + 1) + 1 by omega]

/-! ## The printed pair rows are those of `pcsTasks` -/

theorem pp_prow_eq (rows : List (List SatSym)) (J p : ℕ) :
    pp_prow rows rows.length
      (rows.length + rows.length * rows.length + (pM rows.length - J))
      (p / rows.length) (p % rows.length) = pairRow rows J p ++ [sep] := by
  unfold pp_prow pairRow isE
  rw [pkp_orow_eq]
  split_ifs <;> rfl

theorem pp_pRows_eq (rows : List (List SatSym)) (J : ℕ) :
    pp_pRows rows (rows.length + rows.length * rows.length + (pM rows.length - J)) 0
      rows.length =
      (List.range (rows.length * rows.length)).flatMap (fun p => pairRow rows J p ++ [sep]) := by
  rw [← List.flatMap_congr (fun p _ => pp_prow_eq rows J p),
    ← UFVS.ufp_flat2 (fun i j => pp_prow rows rows.length
      (rows.length + rows.length * rows.length + (pM rows.length - J)) i j)]
  simp only [pp_pRows, pp_seg, ← List.range_eq_range']

end Pnp.Karp.PCS
