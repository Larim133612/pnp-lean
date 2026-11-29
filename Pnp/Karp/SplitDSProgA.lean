import Pnp.Karp.SplitDS
import Pnp.Karp.TFISProg

/-!
# Split DOMINATING SET, the reduction program (part A): the pair rows

Layout `hv_HS`, as in the triangle-free IS program (`Pnp/Karp/TFISProgA.lean`, `TFISProgB.lean`).
For `i, j < n` (`X = dp_oh (i + 1)`, `Y = dp_oh j`, `P = (dp_oh i).drop j`), `sdp_tp` prints the
row of the pair vertex `(i, j)`: `pos` at `i` and `j` iff `e = tfp_e rows i j` (an `or` row of
`XC = dp_oh i` and `S = dp_oh j`, or `[]`), then `pos` at `n` (the vertex `z`) iff `¬ e`.
`sdp_toutL` prints these rows for all `i, j < n`, row-major.
-/

namespace Pnp.Karp.SplitDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap Pnp.Karp.TFIS

/-! ## One pair row -/

def sdp_setY : Cmd := .pop 14 .skip .skip (.seq (.push 14 true) (copyVia 7 9 10))

theorem sdp_ex_setY (s : hv_HS) (e : Bool) (j Nb : ℕ) (hH : s.H = CookLevin.fl e)
    (hY : s.Y = dp_oh j) (hS : s.S = []) (hT : s.T = []) (hj : j < Nb) :
    ExecLe sdp_setY s.st (.norm {s with S := if e then dp_oh j else []}.st) (5 * Nb + 10) := by
  cases e
  · exact (ExecLe.pop_nil (by simpa [CookLevin.fl] using hH) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all [CookLevin.fl]) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using hH) ?_
    rw [if_pos rfl, hv_u14]
    have h1 := ExecLe.push 14 true {s with H := []}.st
    rw [hv_u14] at h1
    have h2 := hv_ex_copy (a := 7) (b := 9) (by decide) (by decide) (by decide)
      {s with H := [true]}.st (by simpa)
    simp only [hv_st7, hv_st9, hv_u9] at h2
    refine (h1.seq_norm h2).cast ?_ ?_
    · congr 1; cases s; simp_all [CookLevin.fl]
    · simp only [hY, dp_length_oh]; omega

def sdp_zs : Cmd := .pop 14 (dp_em [pos, sep]) (dp_em [pos, sep]) (dp_em [zero, sep])

theorem sdp_ex_zs (s : hv_HS) (e : Bool) (E : List SatSym) (hH : s.H = CookLevin.fl e)
    (hR : s.R = rv E) :
    ExecLe sdp_zs s.st
      (.norm {s with H := [], R := rv (E ++ [if e then zero else pos, sep])}.st) 6 := by
  cases e
  · exact (ExecLe.pop_nil (by simpa [CookLevin.fl] using hH) (dp_ex_em _ E s hR)).cast
      (by congr 1; cases s; simp_all [CookLevin.fl]) (by simp)
  · refine ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using hH) ?_
    rw [if_pos rfl, hv_u14]
    exact (dp_ex_em _ E {s with H := []} hR).cast (by simp) (by simp)

/-- The printed pair row `(i, j)`. -/
def sdp_item (rows : List (List SatSym)) (n i j : ℕ) : List SatSym :=
  pkp_xr n (if tfp_e rows i j then dp_oh i else []) (if tfp_e rows i j then dp_oh j else []) ++
    [if tfp_e rows i j then zero else pos, sep]

def sdp_tp : Cmd :=
  .seq (.pop 2 tfp_edge .skip .skip) (.seq tfp_setX (.seq sdp_setY (.seq tfp_row
    (.seq sdp_zs (.push 7 false)))))

/-- The cost of one pair row. -/
def sdp_Pt (L : List (List SatSym)) (Nb : ℕ) : ℕ := pkp_Pe L Nb + 25 * Nb + 40

theorem sdp_ex_tp (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (i j : ℕ) (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hP : s.P = (dp_oh i).drop j)
    (hi : i + 2 ≤ Nb) (hj : j < Nb) (hin : i < rows.length) (hjn : j < rows.length)
    (hn : rows.length ≤ Nb) (hR : s.R = rv E) :
    ExecLe sdp_tp s.st
      (.norm {s with R := rv (E ++ sdp_item rows rows.length i j),
                     Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}.st)
      (sdp_Pt (kr :: rows) Nb) := by
  obtain ⟨hcl, hN, hXC, hS, hZ⟩ := hc
  have hH0 := hcl.hH
  set n := rows.length
  set e := tfp_e rows i j with he
  -- the edge bit
  have h1 : ExecLe (.pop 2 tfp_edge .skip .skip) s.st
      (.norm {s with H := CookLevin.fl e, P := (dp_oh i).drop (j + 1)}.st)
      (pkp_Pe (kr :: rows) Nb + 1) := by
    rcases hW : (dp_oh i).drop j with _ | ⟨b, W⟩
    · have hij : i < j := by
        have := congrArg List.length hW; simp [dp_length_oh] at this; omega
      have hd : (dp_oh i).drop (j + 1) = [] := by
        rw [← List.drop_drop, hW]; rfl
      have he := tfp_ex_edge kr rows Nb hsep s i j
        ⟨hcl.hM, hcl.hQ, hcl.hCC, hcl.hG, hcl.hT, hcl.hH, hcl.hRF, hcl.hCT⟩ hX hY hi hj
      have hv : e = (isPos (ent rows i j) || isPos (ent rows j i)) := by
        simp [e, tfp_e, hij]
      have hP' : s.P = [] := by rw [hP, hW]
      refine (ExecLe.pop_nil (by simp [hP']) he).cast ?_ le_rfl
      rw [hd, hv]; clear hd hW hP hv he
      congr 1; cases s; simp_all
    · have hij : ¬ i < j := by
        have := congrArg List.length hW; simp [dp_length_oh] at this; omega
      have hd : (dp_oh i).drop (j + 1) = W := by
        rw [← List.drop_drop, hW]; rfl
      have hv : e = false := by simp [e, tfp_e, hij]
      have hP' : s.P = b :: W := by rw [hP, hW]
      refine (ExecLe.pop_same (b := b) (s := W) (by simp [hP']) (ExecLe.skip _)).cast ?_
        (by unfold pkp_Pe; omega)
      rw [hv_u2, hd, hv]; clear hd hW hP hv
      congr 1; cases s; simp_all [CookLevin.fl]
  set s1 : hv_HS := {s with H := CookLevin.fl e, P := (dp_oh i).drop (j + 1)}
  have h2 := tfp_ex_setX s1 e i Nb rfl (by simpa [s1] using hX) (by simpa [s1] using hXC)
    (by simpa [s1] using hcl.hT) hi
  set A : Str := if e then dp_oh i else []
  set s2 : hv_HS := {s1 with XC := A}
  have h3 := sdp_ex_setY s2 e j Nb rfl (by simpa [s2, s1] using hY) (by simpa [s2, s1] using hS)
    (by simpa [s2, s1] using hcl.hT) hj
  set B : Str := if e then dp_oh j else []
  set s3 : hv_HS := {s2 with S := B}
  have h4 := tfp_ex_row n s3 E (by simpa [s3, s2, s1] using hN) (by simpa [s3, s2, s1] using hZ)
    (by simpa [s3, s2, s1] using hcl.hT) (by simpa [s3, s2, s1] using hR)
  have hAd : A.drop n = [] := by
    simp only [A]; split_ifs
    · exact List.drop_eq_nil_of_le (by rw [dp_length_oh]; omega)
    · simp
  have hBd : B.drop n = [] := by
    simp only [B]; split_ifs
    · exact List.drop_eq_nil_of_le (by rw [dp_length_oh]; omega)
    · simp
  have hXC3 : s3.XC = A := rfl
  have hS3 : s3.S = B := rfl
  rw [hXC3, hS3, hAd, hBd] at h4
  set E1 := E ++ pkp_xr n A B
  set s4 : hv_HS := {s3 with XC := [], S := [], R := rv E1}
  have h5 := sdp_ex_zs s4 e E1 rfl rfl
  have h6 := ExecLe.push 7 false
    {s4 with H := [], R := rv (E1 ++ [if e then zero else pos, sep])}.st
  rw [hv_u7] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 1
    simp only [s4, s3, s2, s1, E1, A, B, sdp_item]
    cases s
    simp_all [dp_oh, List.append_assoc]
  · simp only [sdp_Pt]; omega

/-! ## The loops -/

/-- The per-row cost used in the loops. -/
def sdp_PT (L rows : List (List SatSym)) : ℕ := sdp_Pt L (rows.length + 1)

/-- The pair rows `(i, j), …, (i, j + k - 1)`. -/
def sdp_seg (rows : List (List SatSym)) (i j k : ℕ) : List SatSym :=
  (List.range' j k).flatMap fun j => sdp_item rows rows.length i j

/-- The inner loop over `j`, counter `K`. -/
def sdp_tinL : Cmd := .loop (.pop 11 .brk sdp_tp sdp_tp)

theorem sdp_ex_tinL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) :
    ∀ (k j : ℕ) (s : hv_HS) (E : List SatSym), j + k ≤ rows.length →
    s.K = List.replicate k true → UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.Y = dp_oh j → s.P = (dp_oh i).drop j → s.R = rv E →
    ExecLe sdp_tinL s.st
      (.norm {s with R := rv (E ++ sdp_seg rows i j k), Y := dp_oh (j + k), K := [],
                     P := (dp_oh i).drop (j + k)}.st)
      (k * (sdp_PT (kr :: rows) rows + 1) + 2)
  | 0, j, s, E, _, hK, _, _, hY, hP, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [sdp_seg]) (by omega)
  | k + 1, j, s, E, hk, hK, hc, hX, hY, hP, hR => by
    have hc' : UFVS.ufp_Ct (kr :: rows) rows.length {s with K := List.replicate k true} :=
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := sdp_ex_tp kr rows (rows.length + 1) hsep
      {s with K := List.replicate k true} E i j hc' hX hY hP
      (by omega) (by omega) hi (by omega) (by omega) hR
    have ih := sdp_ex_tinL kr rows hsep i hi k (j + 1)
      {s with K := List.replicate k true,
              R := rv (E ++ sdp_item rows rows.length i j),
              Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}
      (E ++ sdp_item rows rows.length i j) (by omega) rfl
      ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
        hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk sdp_tp sdp_tp) s.st (.norm
        {s with K := List.replicate k true,
                R := rv (E ++ sdp_item rows rows.length i j),
                Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}.st)
        (sdp_PT (kr :: rows) rows + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa [sdp_PT] using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [sdp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show j + 1 + k = j + (k + 1) by omega]

/-- One block of pair rows `i`. -/
def sdp_trow : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq (copyVia 6 2 10)
    (.seq (.pop 2 .skip .skip .skip) (.seq sdp_tinL (.seq (drain 7) (.seq (drain 2)
    (.push 6 false)))))))

/-- The cost of one block. -/
def sdp_Ptr (L rows : List (List SatSym)) : ℕ :=
  rows.length * (sdp_PT L rows + 1) + 14 * rows.length + 40

theorem sdp_ex_trow (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i < rows.length) (s : hv_HS)
    (E : List SatSym) (hK : s.K = []) (hYe : s.Y = []) (hPe : s.P = [])
    (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hR : s.R = rv E) :
    ExecLe sdp_trow s.st
      (.norm {s with R := rv (E ++ sdp_seg rows i 0 rows.length), X := dp_oh (i + 2)}.st)
      (sdp_Ptr (kr :: rows) rows) := by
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
  have h5 := sdp_ex_tinL kr rows hsep i hi rows.length 0
    {s with Y := [true], K := s.N ++ s.K, P := dp_oh i} E (by omega)
    (by simp [hK, hc.hN])
    ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF, hc.hc.hCT⟩,
      hc.hN, hc.hXC, hc.hS, hc.hZ⟩ hX rfl rfl hR
  have h6 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ sdp_seg rows i 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h6
  have h7 := hv_ex_drain 2
    {s with Y := [], K := [], P := (dp_oh i).drop (0 + rows.length),
            R := rv (E ++ sdp_seg rows i 0 rows.length)}.st
  simp only [hv_st2, hv_u2] at h7
  have h8 := ExecLe.push 6 false
    ({s with Y := [], K := [], P := [], R := rv (E ++ sdp_seg rows i 0 rows.length)} : hv_HS).st
  rw [hv_u6] at h8
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm h8))))))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [sdp_Ptr, hc.hN, hX, hPe, List.length_replicate, dp_length_oh, List.length_drop]
    simp; omega

/-- The blocks `i, …, i + k - 1`. -/
def sdp_pRows (rows : List (List SatSym)) (i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun i => sdp_seg rows i 0 rows.length

/-- The outer loop over `i`, counter `I`. -/
def sdp_toutL : Cmd := .loop (.pop 5 .brk sdp_trow sdp_trow)

theorem sdp_ex_toutL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ rows.length →
    s.I = List.replicate k true → s.K = [] → s.Y = [] → s.P = [] →
    UFVS.ufp_Ct (kr :: rows) rows.length s →
    s.X = dp_oh (i + 1) → s.R = rv E →
    ExecLe sdp_toutL s.st
      (.norm {s with R := rv (E ++ sdp_pRows rows i k), X := dp_oh (i + k + 1), I := []}.st)
      (k * (sdp_Ptr (kr :: rows) rows + 1) + 2)
  | 0, i, s, E, _, hI, _, _, _, _, hX, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [sdp_pRows]) (by omega)
  | k + 1, i, s, E, hk, hI, hK, hY, hP, hc, hX, hR => by
    have hc' : ∀ (I X : Str) (R : Str),
        UFVS.ufp_Ct (kr :: rows) rows.length {s with I := I, X := X, R := R} :=
      fun _ _ _ => ⟨⟨hc.hc.hM, hc.hc.hQ, hc.hc.hCC, hc.hc.hG, hc.hc.hT, hc.hc.hH, hc.hc.hRF,
        hc.hc.hCT⟩, hc.hN, hc.hXC, hc.hS, hc.hZ⟩
    have hp := sdp_ex_trow kr rows hsep i (by omega)
      {s with I := List.replicate k true} E hK hY hP (hc' _ s.X s.R) hX hR
    have ih := sdp_ex_toutL kr rows hsep k (i + 1)
      {s with I := List.replicate k true, R := rv (E ++ sdp_seg rows i 0 rows.length),
              X := dp_oh (i + 2)}
      (E ++ sdp_seg rows i 0 rows.length) (by omega) rfl
      hK hY hP (hc' _ _ _) rfl rfl
    have hb : ExecLe (.pop 5 .brk sdp_trow sdp_trow) s.st (.norm
        {s with I := List.replicate k true, R := rv (E ++ sdp_seg rows i 0 rows.length),
                X := dp_oh (i + 2)}.st)
        (sdp_Ptr (kr :: rows) rows + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [sdp_pRows, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show i + 1 + k + 1 = i + (k + 1) + 1 by omega]

theorem sdp_pRows_eq (rows : List (List SatSym)) :
    sdp_pRows rows 0 rows.length =
      (List.range (rows.length * rows.length)).flatMap
        (fun p => sdp_item rows rows.length (p / rows.length) (p % rows.length)) := by
  have key := UFVS.ufp_flat2 (fun i j => sdp_item rows rows.length i j) rows.length rows.length
  rw [← key]
  simp only [sdp_pRows, sdp_seg, ← List.range_eq_range']

end Pnp.Karp.SplitDS
