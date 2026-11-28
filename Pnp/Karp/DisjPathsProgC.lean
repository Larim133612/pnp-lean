import Pnp.Karp.DisjPathsProgB

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 3: the adjacency rows

* `dpp_row pre kc P`: a row (`pre` prints the terminal part, `kc` sets `Kc`, `dpp_G P` prints
  the occurrence part, then `sep`);
* `dpp_sR`, `dpp_tR`: the rows of the variable terminals `s_j`, `t_j`;
* `dpp_cR`: the row of a clause terminal `c_k` / `c'_k`;
* `dpp_oR s δ`: the row of the occurrence vertex `ob k j + δ` (`s = sy w k j`).
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Entries -/

/-- `pos` / `zero`. -/
def dpp_ent (b : Bool) : SatSym := if b then pos else zero

/-- A literal symbol. -/
def dpp_lit (s : SatSym) : Bool := decide (s = pos ∨ s = neg)

/-- Vertex `ob k j + δ` is on the positive route (`s = sy w k j`). -/
def dpp_onP (s : SatSym) (δ : ℕ) : Bool := decide ((δ = 0 ∧ s = pos) ∨ (δ = 1 ∧ s ≠ pos))

/-- Vertex `ob k j + δ` is on the negative route. -/
def dpp_onN (s : SatSym) (δ : ℕ) : Bool := decide ((δ = 0 ∧ s = neg) ∨ (δ = 2 ∧ s ≠ neg))

/-- The three entries of the vertices `ob k' j' + δ'` (`s' = sy w k' j'`) in a route row. -/
def dpp_tri (pu nu : Bool) (s' : SatSym) : List SatSym :=
  [dpp_ent ((pu && dpp_onP s' 0) || (nu && dpp_onN s' 0)),
   dpp_ent ((pu && dpp_onP s' 1) || (nu && dpp_onN s' 1)),
   dpp_ent ((pu && dpp_onP s' 2) || (nu && dpp_onN s' 2))]

/-- The entry blocks of a route row: active for the clauses before / after (classes `3` / `1`)
at the own position. -/
def dpp_PR (pu nu : Bool) : ℕ → Bool → SatSym → List SatSym := fun i xm s' =>
  if (i = 1 ∨ i = 3) ∧ xm = true then dpp_tri pu nu s' else [zero, zero, zero]

/-- The entry blocks of a clause row: active for the own clause (class `2`). -/
def dpp_PC : ℕ → Bool → SatSym → List SatSym := fun i _ s' =>
  if i = 2 then [dpp_ent (dpp_lit s'), zero, zero] else [zero, zero, zero]

theorem dpp_okPR (pu nu : Bool) (i : ℕ) : dpp_okP (dpp_PR pu nu i) := by
  intro b a; unfold dpp_PR; split_ifs <;> simp [dpp_tri]

theorem dpp_okPC (i : ℕ) : dpp_okP (dpp_PC i) := by
  intro b a; unfold dpp_PC; split_ifs <;> simp

/-! ## Rows -/

/-- The context of the row printing. -/
def dpp_Ctx (V : ℕ) (cs : List (List SatSym)) (st : dpp_R) : Prop :=
  st.C2 = 0 ∧ st.X = 0 ∧ st.D2 = 0 ∧ st.Kc = 0 ∧ st.M = cs.length ∧ st.L ≤ V ∧ st.M ≤ V ∧
    (∀ c ∈ cs, sep ∉ c ∧ c.length ≤ st.L) ∧ (dpp_code cs).length ≤ V

def dpp_row (pre kc : Cmd) (P : ℕ → Bool → SatSym → List SatSym) : Cmd :=
  .seq pre (.seq kc (.seq (dpp_G P) (emL [sep])))

theorem dpp_ex_row (P : ℕ → Bool → SatSym → List SatSym) (hP : ∀ i, dpp_okP (P i)) (V : ℕ)
    (cs : List (List SatSym)) (pre kc : Cmd) (o : List SatSym) (T1 T2 κ : ℕ) (st : dpp_R)
    (hpre : dpp_Em pre st o T1)
    (hkc : ∀ O E, ExecLe kc (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] E {st with Kc := κ})) T2)
    (hc : dpp_Ctx V cs st) (hJ : st.J ≤ V) (hκ : κ ≤ V) (O : Str) (E : List SatSym) :
    ExecLe (dpp_row pre kc P) (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ (o ++ dpp_obP P st.L st.J κ cs ++ [sep])) st))
      (T1 + T2 + dpp_BG V + 3) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have p1 := hpre (dpp_code cs) O [] E
  have p2 := hkc O (E ++ o)
  have p3 := dpp_ex_G P hP V cs O (E ++ o) {st with Kc := κ} h8 h5 h1 h2 h3 hJ h6 h7 hκ h9
  have e : ({ ({st with Kc := κ} : dpp_R) with Kc := 0 } : dpp_R) = st := by
    cases st; simp_all
  rw [e] at p3
  have p4 := dpp_em_emL [sep] st (dpp_code cs) O [] (E ++ o ++ dpp_obP P st.L st.J κ cs)
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm p4))).cast (by simp [List.append_assoc]) ?_
  simp only [List.length_cons, List.length_nil]
  omega

/-! ## Setting `Kc` -/

def dpp_kcR (r : ℕ) : Cmd := .seq (copyVia r 16 11) (.seq (.push 16 true) (.push 16 true))

theorem dpp_ex_kcR {r : ℕ} (h : dpp_ok r) (hr : r ≠ 16) (W O Q : Str) (E : List SatSym)
    (st : dpp_R) (hK : st.Kc = 0) :
    ExecLe (dpp_kcR r) (dpp_S W O Q E st)
      (.norm (dpp_S W O Q E {st with Kc := dpp_rg st r + 2})) (5 * dpp_rg st r + 6) := by
  have p1 := dpp_copy W O Q E st h dpp_ok16 hr
  have p2 := dpp_push W O Q E (dpp_set st 16 (dpp_rg st 16 + dpp_rg st r)) dpp_ok16
  have p3 := dpp_push W O Q E (dpp_set (dpp_set st 16 (dpp_rg st 16 + dpp_rg st r)) 16
    (dpp_rg (dpp_set st 16 (dpp_rg st 16 + dpp_rg st r)) 16 + 1)) dpp_ok16
  refine (p1.seq_norm (p2.seq_norm p3)).cast ?_ (by omega)
  simp only [dpp_set16, dpp_rg16, hK, Nat.zero_add]

theorem dpp_ex_kc1 (W O Q : Str) (E : List SatSym) (st : dpp_R) (hK : st.Kc = 0) :
    ExecLe (.push 16 true) (dpp_S W O Q E st) (.norm (dpp_S W O Q E {st with Kc := 1})) 1 :=
  (dpp_push W O Q E st dpp_ok16).cast (by simp [hK]) le_rfl

/-! ## The rows of the variable terminals -/

def dpp_preS (b : List SatSym) : Cmd :=
  .seq (dpp_z2 12) (.seq (dpp_ifz 6 (emL b) (emL [zero, zero])) (.seq (dpp_z2 10) (dpp_z2 6)))

theorem dpp_em_preS (b : List SatSym) (hb : b.length = 2) (st : dpp_R) :
    dpp_Em (dpp_preS b) st (List.replicate (2 * st.J) zero ++
      (if st.M = 0 then b else [zero, zero]) ++ List.replicate (2 * st.D) zero ++
      List.replicate (2 * st.M) zero) (18 * st.J + 18 * st.D + 18 * st.M + 43) := by
  have q := (dpp_em_z2 dpp_ok12 st).seq ((dpp_em_ifz dpp_ok6 (dpp_em_emL b st)
    ((dpp_em_emL [zero, zero] st).cast rfl (show 2 * 2 + 1 ≤ 2 * b.length + 1 by omega))).seq
    ((dpp_em_z2 dpp_ok10 st).seq (dpp_em_z2 dpp_ok6 st)))
  exact q.cast (by simp [List.append_assoc]) (by simp only [dpp_rg12, dpp_rg10, dpp_rg6]; omega)

/-- The row of `s_j`. -/
def dpp_sR : Cmd := dpp_row (dpp_preS [zero, pos]) (.push 16 true) (dpp_PR true true)
/-- The row of `t_j`. -/
def dpp_tR : Cmd := dpp_row (dpp_preS [pos, zero]) (dpp_kcR 6) (dpp_PR true true)

/-- The printed row of `s_j` (`D = L - 1 - j`). -/
def dpp_oS (L M j D : ℕ) (cs : List (List SatSym)) : List SatSym :=
  List.replicate (2 * j) zero ++ (if M = 0 then [zero, pos] else [zero, zero]) ++
    List.replicate (2 * D) zero ++ List.replicate (2 * M) zero ++
    dpp_obP (dpp_PR true true) L j 1 cs ++ [sep]

/-- The printed row of `t_j`. -/
def dpp_oT (L M j D : ℕ) (cs : List (List SatSym)) : List SatSym :=
  List.replicate (2 * j) zero ++ (if M = 0 then [pos, zero] else [zero, zero]) ++
    List.replicate (2 * D) zero ++ List.replicate (2 * M) zero ++
    dpp_obP (dpp_PR true true) L j (M + 2) cs ++ [sep]

/-- The bound of one row. -/
def dpp_BR (V : ℕ) : ℕ := dpp_BG V + 150 * V + 150

theorem dpp_ex_sR (V : ℕ) (cs : List (List SatSym)) (st : dpp_R) (hc : dpp_Ctx V cs st)
    (hJ : st.J ≤ V) (hD : st.D ≤ V) (hV : 1 ≤ V) (O : Str) (E : List SatSym) :
    ExecLe dpp_sR (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oS st.L st.M st.J st.D cs) st)) (dpp_BR V) := by
  have hM := hc.2.2.2.2.2.2.1
  have := dpp_ex_row (dpp_PR true true) (dpp_okPR true true) V cs _ _ _ _ _ 1 st
    (dpp_em_preS [zero, pos] rfl st) (fun O E => dpp_ex_kc1 _ O [] E st hc.2.2.2.1) hc hJ
    hV O E
  exact this.cast (by simp [dpp_oS, List.append_assoc]) (by unfold dpp_BR; omega)

theorem dpp_ex_tR (V : ℕ) (cs : List (List SatSym)) (st : dpp_R) (hc : dpp_Ctx V cs st)
    (hJ : st.J ≤ V) (hD : st.D ≤ V) (hMV : st.M + 2 ≤ V) (O : Str) (E : List SatSym) :
    ExecLe dpp_tR (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oT st.L st.M st.J st.D cs) st)) (dpp_BR V) := by
  have hM := hc.2.2.2.2.2.2.1
  have := dpp_ex_row (dpp_PR true true) (dpp_okPR true true) V cs _ _ _ _ _ (st.M + 2) st
    (dpp_em_preS [pos, zero] rfl st)
    (fun O E => (dpp_ex_kcR dpp_ok6 (by norm_num) _ O [] E st hc.2.2.2.1).cast (by simp)
      le_rfl) hc hJ hMV O E
  exact this.cast (by simp [dpp_oT, List.append_assoc]) (by simp only [dpp_rg6]; unfold dpp_BR; omega)

/-! ## The rows of the clause terminals -/

def dpp_preC : Cmd := .seq (dpp_z2 5) (dpp_z2 6)

/-- The row of `c_k` / `c'_k`. -/
def dpp_cR : Cmd := dpp_row dpp_preC (dpp_kcR 9) dpp_PC

/-- The printed row of `c_k` (`J = 0`). -/
def dpp_oC (L M k : ℕ) (cs : List (List SatSym)) : List SatSym :=
  List.replicate (2 * L) zero ++ List.replicate (2 * M) zero ++ dpp_obP dpp_PC L 0 (k + 2) cs ++
    [sep]

theorem dpp_ex_cR (V : ℕ) (cs : List (List SatSym)) (st : dpp_R) (hc : dpp_Ctx V cs st)
    (hJ : st.J = 0) (hK : st.K + 2 ≤ V) (O : Str) (E : List SatSym) :
    ExecLe dpp_cR (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oC st.L st.M st.K cs) st)) (dpp_BR V) := by
  have hM := hc.2.2.2.2.2.2.1
  have hL := hc.2.2.2.2.2.1
  have := dpp_ex_row dpp_PC dpp_okPC V cs _ _ _ _ _ (st.K + 2) st
    ((dpp_em_z2 dpp_ok5 st).seq (dpp_em_z2 dpp_ok6 st))
    (fun O E => (dpp_ex_kcR dpp_ok9 (by norm_num) _ O [] E st hc.2.2.2.1).cast (by simp)
      le_rfl) hc (by omega) hK O E
  exact this.cast (by simp [dpp_oC, hJ, List.append_assoc])
    (by simp only [dpp_rg5, dpp_rg6, dpp_rg9]; unfold dpp_BR; omega)

/-! ## The rows of the occurrence vertices -/

/-- Route vertex (`R`) and clause-edge vertex (`c`) flags. -/
def dpp_R1 (s : SatSym) (δ : ℕ) : Bool := dpp_onP s δ || dpp_onN s δ
def dpp_c1 (s : SatSym) (δ : ℕ) : Bool := decide (δ = 0) && dpp_lit s

def dpp_preO (s : SatSym) (δ : ℕ) : Cmd :=
  .seq (dpp_z2 12) (.seq (dpp_ifz 9 (emL [dpp_ent (dpp_R1 s δ)]) (emL [zero]))
    (.seq (dpp_ifz 8 (emL [dpp_ent (dpp_R1 s δ)]) (emL [zero])) (.seq (dpp_z2 10)
      (.seq (dpp_z2 9) (.seq (emL [dpp_ent (dpp_c1 s δ), dpp_ent (dpp_c1 s δ)]) (dpp_z2 8))))))

/-- The terminal part of an occurrence row (`j = J`, `D = L - 1 - j`, `k = K`,
`C = M - 1 - k`). -/
def dpp_tO (s : SatSym) (δ j D k C : ℕ) : List SatSym :=
  List.replicate (2 * j) zero ++ [if k = 0 then dpp_ent (dpp_R1 s δ) else zero] ++
    [if C = 0 then dpp_ent (dpp_R1 s δ) else zero] ++ List.replicate (2 * D) zero ++
    List.replicate (2 * k) zero ++ [dpp_ent (dpp_c1 s δ), dpp_ent (dpp_c1 s δ)] ++
    List.replicate (2 * C) zero

theorem dpp_em_preO (s : SatSym) (δ : ℕ) (st : dpp_R) :
    dpp_Em (dpp_preO s δ) st (dpp_tO s δ st.J st.D st.K st.C)
      (18 * st.J + 18 * st.D + 18 * st.K + 18 * st.C + 66) := by
  have q := (dpp_em_z2 dpp_ok12 st).seq ((dpp_em_ifz dpp_ok9
    (dpp_em_emL [dpp_ent (dpp_R1 s δ)] st)
    (dpp_em_emL [zero] st)).seq ((dpp_em_ifz dpp_ok8 (dpp_em_emL [dpp_ent (dpp_R1 s δ)] st)
    (dpp_em_emL [zero] st)).seq ((dpp_em_z2 dpp_ok10 st).seq ((dpp_em_z2 dpp_ok9 st).seq
    ((dpp_em_emL [dpp_ent (dpp_c1 s δ), dpp_ent (dpp_c1 s δ)] st).seq (dpp_em_z2 dpp_ok8 st))))))
  refine q.cast ?_ ?_
  swap
  · simp only [dpp_rg12, dpp_rg10, dpp_rg9, dpp_rg8, List.length_cons, List.length_nil]
    omega
  simp only [dpp_tO, dpp_rg12, dpp_rg9, dpp_rg8, dpp_rg10, List.append_assoc]
  congr 1
  split_ifs <;> simp

/-- The row of `ob k j + δ` (symbol `s`). -/
def dpp_oR (s : SatSym) (δ : ℕ) : Cmd :=
  dpp_row (dpp_preO s δ) (dpp_kcR 9) (dpp_PR (dpp_onP s δ) (dpp_onN s δ))

/-- The printed row of `ob k j + δ`. -/
def dpp_oO (L : ℕ) (s : SatSym) (δ j D k C : ℕ) (cs : List (List SatSym)) : List SatSym :=
  dpp_tO s δ j D k C ++ dpp_obP (dpp_PR (dpp_onP s δ) (dpp_onN s δ)) L j (k + 2) cs ++ [sep]

theorem dpp_ex_oR (V : ℕ) (cs : List (List SatSym)) (s : SatSym) (δ : ℕ) (st : dpp_R)
    (hc : dpp_Ctx V cs st) (hJ : st.J ≤ V) (hD : st.D ≤ V) (hK : st.K + 2 ≤ V) (hC : st.C ≤ V)
    (O : Str) (E : List SatSym) :
    ExecLe (dpp_oR s δ) (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oO st.L s δ st.J st.D st.K st.C cs) st))
      (dpp_BR V) := by
  have := dpp_ex_row (dpp_PR (dpp_onP s δ) (dpp_onN s δ)) (dpp_okPR _ _) V cs _ _ _ _ _
    (st.K + 2) st (dpp_em_preO s δ st)
    (fun O E => (dpp_ex_kcR dpp_ok9 (by norm_num) _ O [] E st hc.2.2.2.1).cast (by simp)
      le_rfl) hc hJ hK O E
  exact this.cast (by simp [dpp_oO, List.append_assoc])
    (by simp only [dpp_rg9]; unfold dpp_BR; omega)

end Pnp.Karp.DisjPaths
