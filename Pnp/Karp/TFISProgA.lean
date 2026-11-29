import Pnp.Karp.TFIS
import Pnp.Karp.POKnapProg

/-!
# Triangle-free INDEPENDENT SET, the reduction program (part A): one gadget

Layout `hv_HS` (`Pnp/Karp/HamVer.lean`), as in the POKnap program (`Pnp/Karp/POKnapProg*.lean`).
For `i, j < n` (`X = dp_oh (i + 1)`, `Y = dp_oh j`, `P = (dp_oh i).drop j`, empty iff `i < j`,
`F` a unary counter `m = 2p`), `tfp_tp` prints the two rows of the gadget `(i, j)`:
* the edge bit `e` (`i < j` and one of the entries `(i, j)`, `(j, i)` is `pos`) into `H`;
* the row `a_p`: `pos` at `i` iff `e` (an `or` row, `XC = dp_oh i` or `[]`), `zero ^ (m + 1)`,
  `pos`;
* the row `b_p`: `pos` at `j` iff `e` (`S = dp_oh j` or `[]`).
-/

namespace Pnp.Karp.TFIS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

/-! ## The edge bit -/

def tfp_edge : Cmd := .seq (hv_scanP 6 7) (.pop 14 pkp_scan2 .skip (.push 14 true))

theorem tfp_ex_edge (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (i j : ℕ)
    (hc : dp_Cl (kr :: rows) s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hi : i + 2 ≤ Nb) (hj : j < Nb) :
    ExecLe tfp_edge s.st
      (.norm {s with H := CookLevin.fl (isPos (ent rows i j) || isPos (ent rows j i))}.st)
      (pkp_Pe (kr :: rows) Nb) := by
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
  refine (h1'.seq_norm (T₂ := UFVS.ufp_P (kr :: rows) Nb + 20 * Nb + 25) ?_).cast rfl ?_
  · cases hb : isPos (ent rows i j)
    · have e : ({s with H := CookLevin.fl false} : hv_HS) = s := by
        cases s; simp_all [CookLevin.fl]
      rw [e]
      have h2 := pkp_ex_scan2 kr rows Nb hsep s i j hc0 hX hY hi hj
      exact (ExecLe.pop_nil (by simpa using hH) h2).cast (by simp) (by omega)
    · refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      rw [if_pos rfl, hv_u14]
      exact (ExecLe.push 14 true _).cast (by rw [hv_u14]; simp [CookLevin.fl]) (by omega)
  · simp only [pkp_Pe, UFVS.ufp_P, hM]; omega

/-! ## Setting the `or` operands -/

def tfp_setX : Cmd :=
  .pop 14 .skip .skip (.seq (.push 14 true) (.seq (copyVia 6 12 10) (.pop 12 .skip .skip .skip)))

theorem tfp_ex_setX (s : hv_HS) (e : Bool) (i Nb : ℕ) (hH : s.H = CookLevin.fl e)
    (hX : s.X = dp_oh (i + 1)) (hXC : s.XC = []) (hT : s.T = []) (hi : i + 2 ≤ Nb) :
    ExecLe tfp_setX s.st (.norm {s with XC := if e then dp_oh i else []}.st) (5 * Nb + 10) := by
  cases e
  · exact (ExecLe.pop_nil (by simpa [CookLevin.fl] using hH) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using hH) ?_
    rw [if_pos rfl, hv_u14]
    have h1 := ExecLe.push 14 true {s with H := []}.st
    rw [hv_u14] at h1
    have h2 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide)
      {s with H := [true]}.st (by simpa)
    simp only [hv_st6, hv_st12, hv_u12] at h2
    refine (h1.seq_norm (h2.seq_norm (hv_pop3 (ExecLe.skip _)))).cast ?_ ?_
    · congr 1; cases s; simp_all [CookLevin.fl, dp_oh]
    · simp only [hX, dp_length_oh]; omega

def tfp_setY : Cmd := .pop 14 .skip .skip (copyVia 7 9 10)

theorem tfp_ex_setY (s : hv_HS) (e : Bool) (j Nb : ℕ) (hH : s.H = CookLevin.fl e)
    (hY : s.Y = dp_oh j) (hS : s.S = []) (hT : s.T = []) (hj : j < Nb) :
    ExecLe tfp_setY s.st (.norm {s with H := [], S := if e then dp_oh j else []}.st)
      (5 * Nb + 10) := by
  cases e
  · exact (ExecLe.pop_nil (by simpa [CookLevin.fl] using hH) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all [CookLevin.fl]) (by omega)
  · refine ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using hH) ?_
    rw [if_pos rfl, hv_u14]
    have h2 := hv_ex_copy (a := 7) (b := 9) (by decide) (by decide) (by decide)
      {s with H := []}.st (by simpa)
    simp only [hv_st7, hv_st9, hv_u9] at h2
    refine h2.cast ?_ ?_
    · congr 1; cases s; simp_all
    · simp only [hY, dp_length_oh]; omega

/-! ## Printing rows -/

/-- Print the `or` row of `XC` and `S` (length `n = |N|`). -/
def tfp_row : Cmd := .seq (copyVia 4 8 10) pkp_kL

theorem tfp_ex_row (n : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe tfp_row s.st
      (.norm {s with XC := s.XC.drop n, S := s.S.drop n,
                     R := rv (E ++ pkp_xr n s.XC s.S)}.st) (11 * n + 6) := by
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := pkp_ex_kL n {s with Z := s.N} E (by simp [hN]) hR
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hN]; omega

/-- Print `zero ^ |F|`. -/
def tfp_zrow : Cmd := .seq (copyVia 13 8 10) pkp_zL

theorem tfp_ex_zrow (m : ℕ) (s : hv_HS) (E : List SatSym) (hF : s.F = List.replicate m true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe tfp_zrow s.st (.norm {s with R := rv (E ++ List.replicate m zero)}.st)
      (10 * m + 6) := by
  have h1 := hv_ex_copy (a := 13) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st13, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := pkp_ex_zL m {s with Z := s.F} E (by simp [hF]) hR
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hF]; omega

/-! ## One gadget -/

/-- The edge bit of the pair `(i, j)`. -/
def tfp_e (rows : List (List SatSym)) (i j : ℕ) : Bool :=
  decide (i < j) && (isPos (ent rows i j) || isPos (ent rows j i))

/-- The printed gadget `(i, j)` with the padding `m`. -/
def tfp_item (rows : List (List SatSym)) (n i j m : ℕ) : List SatSym :=
  pkp_xr n (if tfp_e rows i j then dp_oh i else []) [] ++ List.replicate m zero ++
    [zero, pos, sep] ++ pkp_xr n [] (if tfp_e rows i j then dp_oh j else []) ++ [sep]

def tfp_tp : Cmd :=
  .seq (.pop 2 tfp_edge .skip .skip) (.seq tfp_setX (.seq tfp_row (.seq tfp_zrow
    (.seq (dp_em [zero, pos, sep]) (.seq tfp_setY (.seq tfp_row (.seq (dp_em [sep])
    (.seq (.push 13 true) (.seq (.push 13 true) (.push 7 false))))))))))

/-- The cost of one gadget. -/
def tfp_Pt (L : List (List SatSym)) (Nb Mb : ℕ) : ℕ := pkp_Pe L Nb + 40 * Nb + 10 * Mb + 80

theorem tfp_ex_tp (kr : List SatSym) (rows : List (List SatSym)) (Nb Mb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (i j m : ℕ) (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hP : s.P = (dp_oh i).drop j)
    (hF : s.F = List.replicate m true) (hm : m ≤ Mb)
    (hi : i + 2 ≤ Nb) (hj : j < Nb) (hin : i < rows.length) (hjn : j < rows.length)
    (hn : rows.length ≤ Nb) (hR : s.R = rv E) :
    ExecLe tfp_tp s.st
      (.norm {s with R := rv (E ++ tfp_item rows rows.length i j m),
                     Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1),
                     F := List.replicate (m + 2) true}.st)
      (tfp_Pt (kr :: rows) Nb Mb) := by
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
  have h3 := tfp_ex_row n s2 E (by simpa [s2, s1] using hN) (by simpa [s2, s1] using hZ)
    (by simpa [s2, s1] using hcl.hT) (by simpa [s2, s1] using hR)
  have hAd : A.drop n = [] := by
    simp only [A]; split_ifs
    · exact List.drop_eq_nil_of_le (by rw [dp_length_oh]; omega)
    · simp
  have hS2 : s2.S = [] := by simpa [s2, s1] using hS
  rw [hS2, hAd, List.drop_nil] at h3
  set E1 := E ++ pkp_xr n A []
  set s3 : hv_HS := {s2 with XC := [], S := [], R := rv E1}
  have h4 := tfp_ex_zrow m s3 E1 (by simpa [s3, s2, s1] using hF)
    (by simpa [s3, s2, s1] using hZ) (by simpa [s3, s2, s1] using hcl.hT) rfl
  set E2 := E1 ++ List.replicate m zero
  have h5 := dp_ex_em [zero, pos, sep] E2 {s3 with R := rv E2} rfl
  set E3 := E2 ++ [zero, pos, sep]
  set s5 : hv_HS := {s3 with R := rv E3}
  have h6 := tfp_ex_setY s5 e j Nb rfl (by simpa [s5, s3, s2, s1] using hY) rfl
    (by simpa [s5, s3, s2, s1] using hcl.hT) hj
  set B : Str := if e then dp_oh j else []
  set s6 : hv_HS := {s5 with H := [], S := B}
  have h7 := tfp_ex_row n s6 E3 (by simpa [s6, s5, s3, s2, s1] using hN)
    (by simpa [s6, s5, s3, s2, s1] using hZ) (by simpa [s6, s5, s3, s2, s1] using hcl.hT) rfl
  have hBd : B.drop n = [] := by
    simp only [B]; split_ifs
    · exact List.drop_eq_nil_of_le (by rw [dp_length_oh]; omega)
    · simp
  have hXC6 : s6.XC = [] := rfl
  rw [hXC6, hBd, List.drop_nil] at h7
  set E4 := E3 ++ pkp_xr n [] B
  set s7 : hv_HS := {s6 with XC := [], S := [], R := rv E4}
  have h8 := dp_ex_em [sep] E4 s7 rfl
  have h9 := ExecLe.push 13 true {s7 with R := rv (E4 ++ [sep])}.st
  rw [hv_u13] at h9
  have h10 := ExecLe.push 13 true {s7 with R := rv (E4 ++ [sep]), F := true :: s7.F}.st
  rw [hv_u13] at h10
  have h11 := ExecLe.push 7 false
    {s7 with R := rv (E4 ++ [sep]), F := true :: true :: s7.F}.st
  rw [hv_u7] at h11
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm h11)))))))))).cast ?_ ?_
  · congr 1
    simp only [s7, s6, s5, s3, s2, s1, E4, E3, E2, E1, A, B, tfp_item]
    cases s
    simp_all [dp_oh, List.replicate_succ, List.append_assoc]
  · simp only [tfp_Pt]; simp; omega

end Pnp.Karp.TFIS
