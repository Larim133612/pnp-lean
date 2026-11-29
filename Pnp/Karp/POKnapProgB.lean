import Pnp.Karp.POKnapProgA

/-!
# PARTIALLY ORDERED KNAPSACK, the reduction program (part B): one pair item

For `i, j < n` (`X = dp_oh (i + 1)`, `Y = dp_oh j`, `P = (dp_oh i).drop j`, empty iff `i < j`),
`pkp_tp` prints the three rows of the pair item `(i, j)`: `[]`; `[zero]` iff `i < j` and both
entries `(i, j)`, `(j, i)` are `pos` (two scans, the second with the row flags `dp_oh (j + 1)` in
`RF` and the columns `dp_oh i` in `CT`); the row with `pos` exactly at the columns `i`, `j`
(`pkp_tri`, an `or` of the copies `XC = dp_oh i` and `S = dp_oh j`).
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The `or` row -/

/-- The symbols printed by `k` steps of the `or` loop. -/
def pkp_xr : ℕ → Str → Str → List SatSym
  | 0, _, _ => []
  | k + 1, A, B => dp_sym (A.headD false || B.headD false) :: pkp_xr k A.tail B.tail

theorem pkp_xr_eq : ∀ (k : ℕ) (A B : Str),
    pkp_xr k A B = (List.range k).map fun t => dp_sym (A.getD t false || B.getD t false)
  | 0, _, _ => rfl
  | k + 1, A, B => by
    rw [pkp_xr, pkp_xr_eq k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · cases A <;> cases B <;> rfl
    · congr 1; funext t
      cases A <;> cases B <;> simp

def pkp_kb (a : Bool) : Cmd :=
  .pop 9 (dp_em [dp_sym a]) (dp_em [dp_sym a]) (dp_em [pos])

def pkp_kB : Cmd := .pop 12 (pkp_kb false) (pkp_kb false) (pkp_kb true)

def pkp_kL : Cmd := .loop (.pop 8 .brk pkp_kB pkp_kB)

theorem pkp_ex_kb (a : Bool) (s : hv_HS) (E : List SatSym) (hR : s.R = rv E) :
    ExecLe (pkp_kb a) s.st
      (.norm {s with S := s.S.tail, R := rv (E ++ [dp_sym (a || s.S.headD false)])}.st) 4 := by
  rcases hB : s.S with _ | ⟨b, B⟩
  · exact (ExecLe.pop_nil (by simpa using hB) (dp_ex_em _ E s hR)).cast
      (by congr 1; cases s; simp_all) (by simp)
  · refine ExecLe.pop_cons (b := b) (s := B) (by simpa using hB) ?_
    rw [hv_u9]
    cases b
    · exact (dp_ex_em _ E {s with S := B} hR).cast (by simp) (by simp)
    · exact (dp_ex_em _ E {s with S := B} hR).cast (by simp [dp_sym]) (by simp)

theorem pkp_ex_kB (s : hv_HS) (E : List SatSym) (hR : s.R = rv E) :
    ExecLe pkp_kB s.st
      (.norm {s with XC := s.XC.tail, S := s.S.tail,
                     R := rv (E ++ [dp_sym (s.XC.headD false || s.S.headD false)])}.st) 5 := by
  rcases hA : s.XC with _ | ⟨a, A⟩
  · exact (ExecLe.pop_nil (by simpa using hA) (pkp_ex_kb false s E hR)).cast
      (by congr 1; cases s; simp_all) (by simp)
  · refine ExecLe.pop_cons (b := a) (s := A) (by simpa using hA) ?_
    rw [hv_u12]
    cases a
    · exact (pkp_ex_kb false {s with XC := A} E hR).cast (by simp) le_rfl
    · exact (pkp_ex_kb true {s with XC := A} E hR).cast (by simp) le_rfl

theorem pkp_ex_kL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.Z = List.replicate k true →
    s.R = rv E →
    ExecLe pkp_kL s.st
      (.norm {s with Z := [], XC := s.XC.drop k, S := s.S.drop k,
                     R := rv (E ++ pkp_xr k s.XC s.S)}.st) (6 * k + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [pkp_xr]) (by omega)
  | k + 1, s, E, hZ, hR => by
    have hb := pkp_ex_kB {s with Z := List.replicate k true} E hR
    have ih := pkp_ex_kL k
      {s with Z := List.replicate k true, XC := s.XC.tail, S := s.S.tail,
              R := rv (E ++ [dp_sym (s.XC.headD false || s.S.headD false)])}
      (E ++ [dp_sym (s.XC.headD false || s.S.headD false)]) rfl rfl
    have hb' : ExecLe (.pop 8 .brk pkp_kB pkp_kB) s.st (.norm
        {s with Z := List.replicate k true, XC := s.XC.tail, S := s.S.tail,
                R := rv (E ++ [dp_sym (s.XC.headD false || s.S.headD false)])}.st) 6 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using hb)
    refine (ExecLe.loop_norm hb' ih).cast ?_ (by omega)
    simp [pkp_xr, List.drop_tail, List.append_assoc]

/-- Print the `or` row of `X` (shifted by one) and `Y`. -/
def pkp_tri : Cmd :=
  .seq (copyVia 6 12 10) (.seq (.pop 12 .skip .skip .skip) (.seq (copyVia 7 9 10)
    (.seq (copyVia 4 8 10) (.seq pkp_kL (.seq (drain 12) (drain 9))))))

/-- The `or` row. -/
def pkp_orow (n i j : ℕ) : List SatSym :=
  (List.range n).map fun k => dp_sym (decide (k = i) || decide (k = j))

theorem pkp_orow_eq (n i j : ℕ) : pkp_orow n i j = tRow n i j := by
  unfold pkp_orow tRow
  congr 1; funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj, dp_sym]

theorem pkp_ex_tri (n Nb i j : ℕ) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate n true) (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j)
    (hXC : s.XC = []) (hS : s.S = []) (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E)
    (hi : i + 2 ≤ Nb) (hj : j < Nb) (hn : n ≤ Nb) :
    ExecLe pkp_tri s.st (.norm {s with R := rv (E ++ pkp_orow n i j)}.st) (40 * Nb + 40) := by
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
  have h5 := pkp_ex_kL n {s with XC := dp_oh i, S := s.Y ++ s.S, Z := s.N ++ s.Z} E
    (by simp [hN, hZ]) hR
  simp only at h5
  have h6 := hv_ex_drain 12
    {s with XC := (dp_oh i).drop n, S := (s.Y ++ s.S).drop n, Z := [],
            R := rv (E ++ pkp_xr n (dp_oh i) (s.Y ++ s.S))}.st
  simp only [hv_st12, hv_u12] at h6
  have h7 := hv_ex_drain 9
    {s with XC := [], S := (s.Y ++ s.S).drop n, Z := [],
            R := rv (E ++ pkp_xr n (dp_oh i) (s.Y ++ s.S))}.st
  simp only [hv_st9, hv_u9] at h7
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm h7)))))).cast ?_ ?_
  · congr 1; cases s
    simp_all [pkp_orow, pkp_xr_eq, UFVS.ufp_oh_get]
  · simp only [hX, hY, hN, hS, List.length_replicate, List.length_drop, dp_length_oh,
      List.append_nil]
    omega

/-! ## The value row -/

theorem pkp_scan_eq (kr : List SatSym) (rows : List (List SatSym)) (u v : ℕ) :
    hv_goS (dp_oh v) (kr :: rows) (dp_oh (u + 1)) = isPos (ent rows u v) := by
  simp [dp_oh, hv_goS, dp_goS_oh, dp_anyHit_oh, ent]

/-- The second scan: entry `(j, i)`. -/
def pkp_scan2 : Cmd :=
  .seq (copyVia 7 15 10) (.seq (.push 15 false) (.seq (copyVia 6 16 10)
    (.seq (.pop 16 .skip .skip .skip) hv_scanCore)))

def pkp_edge : Cmd :=
  .seq (hv_scanP 6 7) (.pop 14 .skip .skip (.seq pkp_scan2 (.pop 14 .skip .skip (dp_em [zero]))))

/-- The cost of the two scans. -/
def pkp_Pe (L : List (List SatSym)) (Nb : ℕ) : ℕ := 2 * UFVS.ufp_P L Nb + 20 * Nb + 40

theorem pkp_ex_scan2 (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (i j : ℕ) (hc : dp_Cl (kr :: rows) s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hi : i + 2 ≤ Nb) (hj : j < Nb) :
    ExecLe pkp_scan2 s.st (.norm {s with H := CookLevin.fl (isPos (ent rows j i))}.st)
      (UFVS.ufp_P (kr :: rows) Nb + 20 * Nb + 20) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have h1 := hv_ex_copy (a := 7) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 := ExecLe.push 15 false {s with RF := s.Y}.st
  rw [hv_u15, hv_st15] at h2
  simp only at h2
  have h3 := hv_ex_copy (a := 6) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := false :: s.Y}.st (by simpa)
  simp only [hv_st6, hv_st16, hv_u16] at h3
  have h4 : ExecLe (.pop 16 .skip .skip .skip) {s with RF := false :: s.Y, CT := s.X ++ s.CT}.st
      (.norm {s with RF := dp_oh (j + 1), CT := dp_oh i}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [hX, hY, hCT, dp_oh]
  have h5 := hv_ex_scanCore (kr :: rows) Nb {s with RF := dp_oh (j + 1), CT := dp_oh i} false
    hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl]) (by simp [dp_length_oh]; omega)
  simp only [Bool.false_or, pkp_scan_eq] at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [UFVS.ufp_P, hX, hY, hM, dp_length_oh]; omega

theorem pkp_ex_edge (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (E : List SatSym) (i j : ℕ)
    (hc : dp_Cl (kr :: rows) s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hi : i + 2 ≤ Nb) (hj : j < Nb)
    (hR : s.R = rv E) :
    ExecLe pkp_edge s.st
      (.norm {s with R := rv (E ++ if ent rows i j = pos ∧ ent rows j i = pos then [zero]
        else [])}.st) (pkp_Pe (kr :: rows) Nb) := by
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
  refine (h1'.seq_norm (T₂ := UFVS.ufp_P (kr :: rows) Nb + 20 * Nb + 25) ?_).cast rfl ?_
  · cases hb : isPos (ent rows i j)
    · have hne : ¬ ent rows i j = pos := fun h => by rw [h] at hb; simp [isPos] at hb
      refine (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.skip _)).cast ?_ (by omega)
      congr 1; cases s; simp_all [CookLevin.fl]
    · have hp : ent rows i j = pos := (UFVS.ufp_isPos _).1 hb
      refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      rw [if_pos rfl, hv_u14, hs]
      have h2 := pkp_ex_scan2 kr rows Nb hsep s i j hc0 hX hY hi hj
      refine h2.seq_norm (T₂ := 4) ?_ |>.cast rfl (by omega)
      cases hb2 : isPos (ent rows j i)
      · have hne : ¬ ent rows j i = pos := fun h => by rw [h] at hb2; simp [isPos] at hb2
        refine (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.skip _)).cast ?_ (by omega)
        congr 1; cases s; simp_all [CookLevin.fl]
      · have hp2 : ent rows j i = pos := (UFVS.ufp_isPos _).1 hb2
        refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
        rw [if_pos rfl, hv_u14]
        refine (dp_ex_em [zero] E {s with H := []} hR).cast ?_ (by simp)
        congr 1; cases s; simp_all
  · simp only [pkp_Pe, UFVS.ufp_P, hM]; omega

/-! ## One pair item -/

/-- The value row of the pair `(i, j)`. -/
def pkp_val (rows : List (List SatSym)) (i j : ℕ) : List SatSym :=
  if i < j ∧ ent rows i j = pos ∧ ent rows j i = pos then [zero] else []

/-- The printed pair item `(i, j)`. -/
def pkp_item (rows : List (List SatSym)) (n i j : ℕ) : List SatSym :=
  [sep] ++ pkp_val rows i j ++ [sep] ++ pkp_orow n i j ++ [sep]

def pkp_tp : Cmd :=
  .seq (dp_em [sep]) (.seq (.pop 2 pkp_edge .skip .skip) (.seq (dp_em [sep])
    (.seq pkp_tri (.seq (dp_em [sep]) (.push 7 false)))))

/-- The cost of one pair item. -/
def pkp_Pt (L : List (List SatSym)) (Nb : ℕ) : ℕ := pkp_Pe L Nb + 40 * Nb + 60

theorem pkp_ex_tp (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r)
    (s : hv_HS) (E : List SatSym) (i j : ℕ) (hc : UFVS.ufp_Ct (kr :: rows) rows.length s)
    (hX : s.X = dp_oh (i + 1)) (hY : s.Y = dp_oh j) (hP : s.P = (dp_oh i).drop j)
    (hi : i + 2 ≤ Nb) (hj : j < Nb) (hn : rows.length ≤ Nb) (hR : s.R = rv E) :
    ExecLe pkp_tp s.st
      (.norm {s with R := rv (E ++ pkp_item rows rows.length i j),
                     Y := dp_oh (j + 1), P := (dp_oh i).drop (j + 1)}.st)
      (pkp_Pt (kr :: rows) Nb) := by
  obtain ⟨hcl, hN, hXC, hS, hZ⟩ := hc
  have h1 := dp_ex_em [sep] E s hR
  set s1 : hv_HS := {s with R := rv (E ++ [sep])}
  have h2 : ExecLe (.pop 2 pkp_edge .skip .skip) s1.st
      (.norm {s1 with R := rv (E ++ [sep] ++ pkp_val rows i j),
                      P := (dp_oh i).drop (j + 1)}.st) (pkp_Pe (kr :: rows) Nb + 1) := by
    rcases hW : (dp_oh i).drop j with _ | ⟨b, W⟩
    · have hij : i < j := by
        have := congrArg List.length hW; simp [dp_length_oh] at this; omega
      have hd : (dp_oh i).drop (j + 1) = [] := by
        rw [← List.drop_drop, hW]; rfl
      have he := pkp_ex_edge kr rows Nb hsep s1 (E ++ [sep]) i j
        ⟨hcl.hM, hcl.hQ, hcl.hCC, hcl.hG, hcl.hT, hcl.hH, hcl.hRF, hcl.hCT⟩ hX hY hi hj rfl
      have hv : pkp_val rows i j = if ent rows i j = pos ∧ ent rows j i = pos then [zero] else [] := by
        simp [pkp_val, hij]
      have hP' : s.P = [] := by rw [hP, hW]
      refine (ExecLe.pop_nil (by simp [s1, hP']) he).cast ?_ le_rfl
      rw [hd, hv]; clear hd hW hP hv he
      congr 1; cases s; simp_all [s1]
    · have hij : ¬ i < j := by
        have := congrArg List.length hW; simp [dp_length_oh] at this; omega
      have hd : (dp_oh i).drop (j + 1) = W := by
        rw [← List.drop_drop, hW]; rfl
      have hv : pkp_val rows i j = [] := by simp [pkp_val, hij]
      have hP' : s.P = b :: W := by rw [hP, hW]
      refine (ExecLe.pop_same (b := b) (s := W) (by simp [s1, hP']) (ExecLe.skip _)).cast ?_
        (by unfold pkp_Pe; omega)
      rw [hv_u2, hd, hv]; clear hd hW hP hv
      congr 1; cases s; simp_all [s1]
  set s2 : hv_HS :=
    {s1 with R := rv (E ++ [sep] ++ pkp_val rows i j), P := (dp_oh i).drop (j + 1)}
  have h3 := dp_ex_em [sep] (E ++ [sep] ++ pkp_val rows i j) s2 rfl
  set s3 : hv_HS := {s2 with R := rv (E ++ [sep] ++ pkp_val rows i j ++ [sep])}
  have h4 := pkp_ex_tri rows.length Nb i j s3 (E ++ [sep] ++ pkp_val rows i j ++ [sep])
    hN hX hY hXC hS hZ hcl.hT rfl hi hj hn
  have h5 := dp_ex_em [sep] _ {s3 with R := rv (E ++ [sep] ++ pkp_val rows i j ++ [sep] ++
    pkp_orow rows.length i j)} rfl
  have h6 := ExecLe.push 7 false
    ({s3 with R := rv (E ++ [sep] ++ pkp_val rows i j ++ [sep] ++ pkp_orow rows.length i j ++
      [sep])} : hv_HS).st
  rw [hv_u7] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 1; cases s; simp_all [s1, s2, s3, dp_oh, pkp_item, List.append_assoc]
  · simp only [pkp_Pt]; simp; omega

end Pnp.Karp.POKnap
