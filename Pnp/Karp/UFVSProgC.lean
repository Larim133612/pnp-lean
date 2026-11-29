import Pnp.Karp.UFVSProgB

/-!
# UNDIRECTED FEEDBACK VERTEX SET, the program (part C): the triangle rows

For `i, j < n` (`X = dp_oh (i + 1)`, `Y = dp_oh j`): one scan sets `H` to the entry `(i, j)`;
if it is `pos`, `ufp_tri` prints the row whose entry `k < n` is `pos` iff `(k = i) xor (k = j)`,
popping the copies `XC = dp_oh i` and `S = dp_oh j` bit by bit (counter `Z`); then `sep`.
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The xor row -/

/-- The symbols printed by `k` steps of the xor loop. -/
def ufp_xr : ℕ → Str → Str → List SatSym
  | 0, _, _ => []
  | k + 1, A, B => dp_sym (xor (A.headD false) (B.headD false)) :: ufp_xr k A.tail B.tail

theorem ufp_xr_eq : ∀ (k : ℕ) (A B : Str),
    ufp_xr k A B = (List.range k).map fun t => dp_sym (xor (A.getD t false) (B.getD t false))
  | 0, _, _ => rfl
  | k + 1, A, B => by
    rw [ufp_xr, ufp_xr_eq k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · cases A <;> cases B <;> rfl
    · congr 1; funext t
      cases A <;> cases B <;> simp

theorem ufp_oh_getD : ∀ (i t : ℕ), (dp_oh i).getD t false = decide (t = i)
  | 0, 0 => rfl
  | 0, t + 1 => by simp [dp_oh]
  | i + 1, 0 => by simp [dp_oh]
  | i + 1, t + 1 => by have := ufp_oh_getD i t; simp only [List.getD_eq_getElem?_getD] at this; simp [dp_oh, this]

theorem ufp_oh_get (i t : ℕ) : ((dp_oh i)[t]?).getD false = decide (t = i) := by
  have := ufp_oh_getD i t; simpa only [List.getD_eq_getElem?_getD] using this

def ufp_kb (a : Bool) : Cmd :=
  .pop 9 (dp_em [dp_sym a]) (dp_em [dp_sym a]) (dp_em [dp_sym (!a)])

def ufp_kB : Cmd := .pop 12 (ufp_kb false) (ufp_kb false) (ufp_kb true)

def ufp_kL : Cmd := .loop (.pop 8 .brk ufp_kB ufp_kB)

theorem ufp_ex_kb (a : Bool) (s : hv_HS) (E : List SatSym) (hR : s.R = rv E) :
    ExecLe (ufp_kb a) s.st
      (.norm {s with S := s.S.tail, R := rv (E ++ [dp_sym (xor a (s.S.headD false))])}.st) 4 := by
  rcases hB : s.S with _ | ⟨b, B⟩
  · exact (ExecLe.pop_nil (by simpa using hB) (dp_ex_em _ E s hR)).cast
      (by congr 1; cases s; simp_all) (by simp)
  · refine ExecLe.pop_cons (b := b) (s := B) (by simpa using hB) ?_
    rw [hv_u9]
    cases b
    · exact (dp_ex_em _ E {s with S := B} hR).cast (by simp) (by simp)
    · exact (dp_ex_em _ E {s with S := B} hR).cast (by cases a <;> simp) (by simp)

theorem ufp_ex_kB (s : hv_HS) (E : List SatSym) (hR : s.R = rv E) :
    ExecLe ufp_kB s.st
      (.norm {s with XC := s.XC.tail, S := s.S.tail,
                     R := rv (E ++ [dp_sym (xor (s.XC.headD false) (s.S.headD false))])}.st) 5 := by
  rcases hA : s.XC with _ | ⟨a, A⟩
  · exact (ExecLe.pop_nil (by simpa using hA) (ufp_ex_kb false s E hR)).cast
      (by congr 1; cases s; simp_all) (by simp)
  · refine ExecLe.pop_cons (b := a) (s := A) (by simpa using hA) ?_
    rw [hv_u12]
    cases a
    · exact (ufp_ex_kb false {s with XC := A} E hR).cast (by simp) le_rfl
    · exact (ufp_ex_kb true {s with XC := A} E hR).cast (by simp) le_rfl

theorem ufp_ex_kL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.Z = List.replicate k true →
    s.R = rv E →
    ExecLe ufp_kL s.st
      (.norm {s with Z := [], XC := s.XC.drop k, S := s.S.drop k,
                     R := rv (E ++ ufp_xr k s.XC s.S)}.st) (6 * k + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [ufp_xr]) (by omega)
  | k + 1, s, E, hZ, hR => by
    have hb := ufp_ex_kB {s with Z := List.replicate k true} E hR
    have ih := ufp_ex_kL k
      {s with Z := List.replicate k true, XC := s.XC.tail, S := s.S.tail,
              R := rv (E ++ [dp_sym (xor (s.XC.headD false) (s.S.headD false))])}
      (E ++ [dp_sym (xor (s.XC.headD false) (s.S.headD false))]) rfl rfl
    have hb' : ExecLe (.pop 8 .brk ufp_kB ufp_kB) s.st (.norm
        {s with Z := List.replicate k true, XC := s.XC.tail, S := s.S.tail,
                R := rv (E ++ [dp_sym (xor (s.XC.headD false) (s.S.headD false))])}.st) 6 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using hb)
    refine (ExecLe.loop_norm hb' ih).cast ?_ (by omega)
    simp [ufp_xr, List.drop_tail, List.append_assoc]

/-- Print the xor row of `X` (shifted by one) and `Y`. -/
def ufp_tri : Cmd :=
  .seq (copyVia 6 12 10) (.seq (.pop 12 .skip .skip .skip) (.seq (copyVia 7 9 10)
    (.seq (copyVia 4 8 10) (.seq ufp_kL (.seq (drain 12) (drain 9))))))

/-- The xor row. -/
def ufp_xrow (n i j : ℕ) : List SatSym :=
  (List.range n).map fun k => dp_sym (xor (decide (k = i)) (decide (k = j)))

theorem ufp_ex_tri (n Nb i j : ℕ) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate n true) (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j)
    (hXC : s.XC = []) (hS : s.S = []) (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E)
    (hi : i + 2 ≤ Nb) (hj : j < Nb) (hn : n ≤ Nb) :
    ExecLe ufp_tri s.st (.norm {s with R := rv (E ++ ufp_xrow n i j)}.st) (40 * Nb + 40) := by
  have h1 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st6, hv_st12, hv_u12, hXC, List.append_nil] at h1
  have h2 : ExecLe (.pop 12 .skip .skip .skip) {s with XC := s.X}.st
      (.norm {s with XC := dp_oh i}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [hX, dp_oh]
  have h3 := hv_ex_copy (a := 7) (b := 9) (by decide) (by decide) (by decide)
    {s with XC := dp_oh i}.st (by simpa)
  simp only [hv_st7, hv_st9, hv_u9] at h3
  have h4 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide)
    {s with XC := dp_oh i, S := s.Y ++ s.S}.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8] at h4
  have h5 := ufp_ex_kL n {s with XC := dp_oh i, S := s.Y ++ s.S, Z := s.N ++ s.Z} E
    (by simp [hN, hZ]) hR
  simp only at h5
  have h6 := hv_ex_drain 12
    {s with XC := (dp_oh i).drop n, S := (s.Y ++ s.S).drop n, Z := [],
            R := rv (E ++ ufp_xr n (dp_oh i) (s.Y ++ s.S))}.st
  simp only [hv_st12, hv_u12] at h6
  have h7 := hv_ex_drain 9
    {s with XC := [], S := (s.Y ++ s.S).drop n, Z := [],
            R := rv (E ++ ufp_xr n (dp_oh i) (s.Y ++ s.S))}.st
  simp only [hv_st9, hv_u9] at h7
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm h7)))))).cast ?_ ?_
  · congr 1; cases s
    simp_all [ufp_xrow, ufp_xr_eq, ufp_oh_get]
  · simp only [hX, hY, hN, hS, List.length_replicate, List.length_drop, dp_length_oh,
      List.append_nil]
    omega

/-! ## One triangle row -/

/-- One pair `(i, j)`: the triangle row and `sep`. -/
def ufp_tp : Cmd :=
  .seq (hv_scanP 6 7) (.seq (.pop 14 .skip .skip ufp_tri) (.seq (dp_em [sep]) (.push 7 false)))

/-- The cost of one pair. -/
def ufp_Pt (L : List (List SatSym)) (Nb : ℕ) : ℕ := ufp_P L Nb + 40 * Nb + 40

/-- The clean part for the triangle rows. -/
structure ufp_Ct (L : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hc : dp_Cl L s
  hN : s.N = List.replicate n true
  hXC : s.XC = []
  hS : s.S = []
  hZ : s.Z = []

theorem ufp_tRow_eq (rows : List (List SatSym)) (n i j : ℕ) :
    ufp_tRow rows n i j = if isPos (ent rows i j) then ufp_xrow n i j else [] := rfl

theorem ufp_ex_tp (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (i j : ℕ) (hc : ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hi : i + 2 ≤ Nb) (hj : j < Nb)
    (hn : rows.length ≤ Nb) (hR : s.R = rv E) :
    ExecLe ufp_tp s.st
      (.norm {s with R := rv (E ++ (ufp_tRow rows rows.length i j ++ [sep])),
                     Y := dp_oh (j + 1)}.st)
      (ufp_Pt (kr :: rows) Nb) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hXC, hS, hZ⟩ := hc
  have hXl : s.X.length ≤ Nb := by rw [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by rw [hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 (kr :: rows) Nb s false hsep hM hQ hCC hG hT
    (by simp [hH, CookLevin.fl]) hRF hCT hXl hYl
  have e1 : ({s with H := CookLevin.fl (false || hv_goS s.Y (kr :: rows) s.X)} : hv_HS) =
      {s with H := CookLevin.fl (isPos (ent rows i j))} := by
    rw [hX, hY, ufp_scan_eq]; simp
  have h1' := h1.cast (congrArg (fun t : hv_HS => Res.norm t.st) e1) le_rfl
  have h2 : ExecLe (.pop 14 .skip .skip ufp_tri)
      {s with H := CookLevin.fl (isPos (ent rows i j))}.st
      (.norm {s with R := rv (E ++ ufp_tRow rows rows.length i j)}.st) (40 * Nb + 41) := by
    rw [ufp_tRow_eq]
    cases hb : isPos (ent rows i j)
    · exact (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.skip _)).cast
        (by congr 1; cases s; simp_all [CookLevin.fl]) (by omega)
    · refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      rw [if_pos rfl, hv_u14]
      exact (ufp_ex_tri rows.length Nb i j {s with H := []} E hN hX hY hXC hS hZ hT hR hi hj
        hn).cast (by congr 1; cases s; simp_all) le_rfl
  have h3 := dp_ex_em [sep] (E ++ ufp_tRow rows rows.length i j)
    {s with R := rv (E ++ ufp_tRow rows rows.length i j)} rfl
  have h4 := ExecLe.push 7 false
    ({s with R := rv (E ++ ufp_tRow rows rows.length i j ++ [sep])} : hv_HS).st
  rw [hv_u7] at h4
  refine (h1'.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [ufp_Pt, ufp_P, hM]; simp; omega

end Pnp.Karp.UFVS
