import Pnp.Karp.PathForbProgA

/-!
# The PATH WITH FORBIDDEN PAIRS reduction program, part 2: the forbidden-pair rows

* `pfp_G`: with `J = j`, print for every clause `c` of `W` the entries
  `[j' = j ∧ c[j'] = neg]` for `j' < L` (`pfp_Go`), reading a copy of `W` on stack `4`;
* `pfp_eLoop`: for every clause `c` (stack `3`) and every position `j < L`, the row
  `fRow … j (c[j]) ++ [sep]` (`pfp_eS`, padded with `sep`s).
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Code of rows (with separators). -/
def pfp_code (cs : List (List SatSym)) : Str := (cs.flatMap (· ++ [sep])).flatMap ic

theorem pfp_code_cons (c : List SatSym) (cs : List (List SatSym)) :
    pfp_code (c :: cs) = (c ++ sep :: cs.flatMap (· ++ [sep])).flatMap ic := by
  simp [pfp_code]

theorem pfp_code_len (cs : List (List SatSym)) :
    (pfp_code cs).length = 2 * (cs.flatMap (· ++ [sep])).length := length_flatMap_ic _

/-- The flags. -/
theorem pfp_ok5 : pfp_ok 5 := by unfold pfp_ok; omega
theorem pfp_ok6 : pfp_ok 6 := by unfold pfp_ok; omega
theorem pfp_ok8 : pfp_ok 8 := by unfold pfp_ok; omega
theorem pfp_ok9 : pfp_ok 9 := by unfold pfp_ok; omega
theorem pfp_ok10 : pfp_ok 10 := by unfold pfp_ok; omega
theorem pfp_ok12 : pfp_ok 12 := by unfold pfp_ok; omega
theorem pfp_ok13 : pfp_ok 13 := by unfold pfp_ok; omega
theorem pfp_ok14 : pfp_ok 14 := by unfold pfp_ok; omega
theorem pfp_ok15 : pfp_ok 15 := by unfold pfp_ok; omega

/-- Printing a constant symbol `n` times. -/
theorem pfp_rep1 {r : ℕ} (h : pfp_ok r) (a : SatSym) (W O Q : Str) (n : ℕ) (E : List SatSym)
    (s : pfp_R) (hs : pfp_rg s r = n) :
    ExecLe (.loop (.pop r .brk (emL [a]) (emL [a]))) (pfp_S W O Q E s)
      (.norm (pfp_S W O Q (E ++ List.replicate n a) (pfp_set s r 0))) (4 * n + 2) := by
  refine (pfp_rep h W O Q n E s hs (fun k => pfp_em_emL [a] _)).cast ?_ (by simp; omega)
  congr 2; congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-! ## The position test -/

/-- The entry for a symbol at the tested position. -/
def pfp_b (a : SatSym) : SatSym := if a = neg then pos else zero

/-- Print `pfp_b a` if `X = 1`, else `zero`; decrement `X`. -/
def pfp_gs (a : SatSym) : Cmd :=
  .pop 14 (emL [zero]) (emL [zero])
    (.pop 14 (emL [pfp_b a]) (emL [zero]) (.seq (.push 14 true) (emL [zero])))

theorem pfp_ex_gs (a : SatSym) (W O Q : Str) (E : List SatSym) (st : pfp_R) :
    ExecLe (pfp_gs a) (pfp_S W O Q E st)
      (.norm (pfp_S W O Q (E ++ [if st.X = 1 then pfp_b a else zero]) {st with X := st.X - 1}))
      6 := by
  rcases hX : st.X with _ | _ | n
  · refine (ExecLe.pop_nil (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg14, hX]; rfl)
      (pfp_em_emL [zero] st W O Q E)).cast ?_ (by norm_num)
    have e : ({st with X := 0 - 1} : pfp_R) = st := by cases st; simp_all
    rw [e]; simp
  · refine ExecLe.pop_cons (b := true) (s := List.replicate 0 true)
      (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg14, hX]; rfl) ?_
    rw [if_pos rfl, pfp_updS _ _ _ _ _ pfp_ok14]
    refine (ExecLe.pop_nil (by rw [pfp_Sreg _ _ _ _ _ (by norm_num)]; simp)
      (pfp_em_emL [pfp_b a] _ W O Q E)).cast ?_ (by norm_num)
    simp
  · refine ExecLe.pop_cons (b := true) (s := List.replicate (n + 1) true)
      (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg14, hX]; rfl) ?_
    rw [if_pos rfl, pfp_updS _ _ _ _ _ pfp_ok14]
    refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [pfp_Sreg _ _ _ _ _ (by norm_num)]; simp [List.replicate_succ]) ?_
    rw [if_pos rfl, pfp_updS _ _ _ _ _ pfp_ok14]
    refine ((pfp_push W O Q E _ pfp_ok14).seq_norm (pfp_em_emL [zero] _ W O Q E)).cast ?_
      (by norm_num)
    simp

/-- One step of the inner scan. -/
def pfp_fG : SatSym → Cmd
  | sep => .brk
  | a => .seq (pfp_gs a) (hg_dec 15)

theorem pfp_ex_fG {a : SatSym} (ha : a ≠ sep) (W O Q : Str) (E : List SatSym) (st : pfp_R) :
    ExecLe (pfp_fG a) (pfp_S W O Q E st)
      (.norm (pfp_S W O Q (E ++ [if st.X = 1 then pfp_b a else zero])
        {st with X := st.X - 1, D2 := st.D2 - 1})) 8 := by
  have h := (pfp_ex_gs a W O Q E st).seq_norm (pfp_dec W O Q _ _ pfp_ok15)
  have e : pfp_set { st with X := st.X - 1 } 15 (pfp_rg { st with X := st.X - 1 } 15 - 1) =
      {st with X := st.X - 1, D2 := st.D2 - 1} := by simp
  rw [e] at h
  cases a with
  | sep => exact absurd rfl ha
  | zero => exact h
  | pos => exact h
  | neg => exact h

/-- The printed entries of one clause (`X = j + 1 - j'` at position `j'`). -/
def pfp_gS : ℕ → List SatSym → List SatSym
  | _, [] => []
  | X, a :: c => (if X = 1 then pfp_b a else zero) :: pfp_gS (X - 1) c

def pfp_oG (a : SatSym) (st : pfp_R) : List SatSym := [if st.X = 1 then pfp_b a else zero]
def pfp_nxG (_ : SatSym) (st : pfp_R) : pfp_R := {st with X := st.X - 1, D2 := st.D2 - 1}

theorem pfp_outG : ∀ (c : List SatSym) (st : pfp_R),
    pfp_out pfp_oG pfp_nxG st c = pfp_gS st.X c ∧
      pfp_nx pfp_nxG st c = {st with X := st.X - c.length, D2 := st.D2 - c.length}
  | [], st => by simp [pfp_out, pfp_nx, pfp_gS]
  | a :: c, st => by
    obtain ⟨h1, h2⟩ := pfp_outG c (pfp_nxG a st)
    refine ⟨?_, ?_⟩
    · rw [pfp_out, h1]; simp [pfp_gS, pfp_oG, pfp_nxG]
    · rw [pfp_nx, h2]; simp only [pfp_nxG, List.length_cons]
      congr 1 <;> omega

/-! ## One clause of the inner scan -/

def pfp_zD2 : Cmd := .loop (.pop 15 .brk (emL [zero]) (emL [zero]))

def pfp_gB : Cmd :=
  .seq (copyVia 12 14 11) (.seq (.push 14 true) (.seq (copyVia 5 15 11)
    (.seq (.loop (disp 4 pfp_fG)) (.seq pfp_zD2 (drain 14)))))

theorem pfp_ex_gB (V : ℕ) (W O : Str) (c rest E : List SatSym) (hc : sep ∉ c) (st : pfp_R)
    (hX : st.X = 0) (hD2 : st.D2 = 0) (hJ : st.J ≤ V) (hL : st.L ≤ V) (hcV : c.length ≤ V) :
    ExecLe pfp_gB (pfp_S W O ((c ++ sep :: rest).flatMap ic) E st)
      (.norm (pfp_S W O (rest.flatMap ic)
        (E ++ (pfp_gS (st.J + 1) c ++ List.replicate (st.L - c.length) zero)) st))
      (30 * V + 30) := by
  set Q := (c ++ sep :: rest).flatMap ic
  have p1 := pfp_copy W O Q E st pfp_ok12 pfp_ok14 (by norm_num)
  set s1 := pfp_set st 14 (pfp_rg st 14 + pfp_rg st 12)
  have p2 := pfp_push W O Q E s1 pfp_ok14
  set s2 := pfp_set s1 14 (pfp_rg s1 14 + 1)
  have p3 := pfp_copy W O Q E s2 pfp_ok5 pfp_ok15 (by norm_num)
  set s3 := pfp_set s2 15 (pfp_rg s2 15 + pfp_rg s2 5)
  have hs3 : s3 = {st with X := st.J + 1, D2 := st.L} := by
    simp [s3, s2, s1, hX, hD2]
  have p4 := pfp_scan4 pfp_fG rfl pfp_oG pfp_nxG (fun _ _ => True) 8 W O
    (fun a ha _ st' _ => ⟨trivial, fun Q' E' => pfp_ex_fG ha W O Q' E' st'⟩) c hc rest E s3
    trivial
  obtain ⟨o1, o2⟩ := pfp_outG c s3
  set s4 : pfp_R := {st with X := st.J + 1 - c.length, D2 := st.L - c.length}
  have p4' : ExecLe (.loop (disp 4 pfp_fG)) (pfp_S W O Q E s3)
      (.norm (pfp_S W O (rest.flatMap ic) (E ++ pfp_gS (st.J + 1) c) s4)) _ :=
    p4.cast (by rw [o1, o2, hs3]) le_rfl
  have p5 := pfp_rep1 pfp_ok15 zero W O (rest.flatMap ic) (st.L - c.length)
    (E ++ pfp_gS (st.J + 1) c) s4 (by simp [s4])
  have p6 := pfp_drain W O (rest.flatMap ic)
    (E ++ pfp_gS (st.J + 1) c ++ List.replicate (st.L - c.length) zero) (pfp_set s4 15 0)
    pfp_ok14
  have e6 : pfp_set (pfp_set s4 15 0) 14 0 = st := by
    simp only [s4, pfp_set15, pfp_set14]; cases st; simp_all
  rw [e6] at p6
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4'.seq_norm (p5.seq_norm p6))))).cast
    (by simp [List.append_assoc]) ?_
  have hm : c.length * (8 + 2) ≤ V * 10 := Nat.mul_le_mul_right _ hcV
  simp only [pfp_rg12, pfp_rg5, pfp_rg14, pfp_rg15, s1, s2, s4, pfp_set14, pfp_set15, hX]
  omega

/-! ## The inner clause loop and `G` -/

def pfp_gLoop : Cmd := .loop (.pop 13 .brk pfp_gB pfp_gB)

/-- The printed entries for `J = j` (all clauses `cs`). -/
def pfp_Go (L j : ℕ) (cs : List (List SatSym)) : List SatSym :=
  cs.flatMap fun c => pfp_gS (j + 1) c ++ List.replicate (L - c.length) zero

theorem pfp_ex_gLoop (V : ℕ) (W O : Str) : ∀ (cs : List (List SatSym)) (E : List SatSym)
    (st : pfp_R), (∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) → st.C2 = cs.length → st.X = 0 →
    st.D2 = 0 → st.J ≤ V → st.L ≤ V →
    ExecLe pfp_gLoop (pfp_S W O (pfp_code cs) E st)
      (.norm (pfp_S W O [] (E ++ pfp_Go st.L st.J cs) {st with C2 := 0}))
      (cs.length * (30 * V + 31) + 2)
  | [], E, st, _, hC, _, _, _, _ => by
    refine (hg_cend (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg13, hC]; rfl)).cast ?_
      (by simp)
    have e : ({st with C2 := 0} : pfp_R) = st := by cases st; simp_all
    rw [e]; simp [pfp_Go, pfp_code]
  | c :: cs, E, st, hcs, hC, hX, hD2, hJ, hL => by
    obtain ⟨hc, hcV⟩ := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V := fun c' h => hcs c' (by simp [h])
    simp only [List.length_cons] at hC
    have p1 := pfp_ex_gB V W O c (cs.flatMap (· ++ [sep])) E hc {st with C2 := cs.length}
      hX hD2 hJ hL hcV
    have ih := pfp_ex_gLoop V W O cs
      (E ++ (pfp_gS (st.J + 1) c ++ List.replicate (st.L - c.length) zero))
      {st with C2 := cs.length} hcs' rfl hX hD2 hJ hL
    rw [pfp_code_cons]
    refine (hg_cstep (n := cs.length) (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg13, hC])
      (by rw [pfp_updS _ _ _ _ _ pfp_ok13]; exact p1) ih).cast ?_ ?_
    · simp [pfp_Go, pfp_code, List.append_assoc]
    · simp only [List.length_cons]; nlinarith

def pfp_G : Cmd := .seq (copyVia 2 4 11) (.seq (copyVia 6 13 11) pfp_gLoop)

theorem pfp_ex_G (V : ℕ) (cs : List (List SatSym)) (O : Str) (E : List SatSym) (st : pfp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : st.M = cs.length) (hC2 : st.C2 = 0)
    (hX : st.X = 0) (hD2 : st.D2 = 0) (hJ : st.J ≤ V) (hL : st.L ≤ V) (hMV : st.M ≤ V)
    (hW : (pfp_code cs).length ≤ V) :
    ExecLe pfp_G (pfp_S (pfp_code cs) O [] E st)
      (.norm (pfp_S (pfp_code cs) O [] (E ++ pfp_Go st.L st.J cs) st))
      (V * (30 * V + 31) + 10 * V + 10) := by
  have p1 : ExecLe (copyVia 2 4 11) (pfp_S (pfp_code cs) O [] E st)
      (.norm (pfp_S (pfp_code cs) O (pfp_code cs) E st)) (5 * (pfp_code cs).length + 4) :=
    ex_copyW _ _ (pfp_rg11 st)
  have p2 := pfp_copy (pfp_code cs) O (pfp_code cs) E st pfp_ok6 pfp_ok13 (by norm_num)
  simp only [pfp_rg13, pfp_rg6, pfp_set13, hC2, Nat.zero_add] at p2
  have p3 := pfp_ex_gLoop V (pfp_code cs) O cs E {st with C2 := st.M} hcs hM hX hD2 hJ hL
  have e : ({ { st with C2 := st.M } with C2 := 0 } : pfp_R) = st := by
    cases st; simp_all
  rw [e] at p3
  refine (p1.seq_norm (p2.seq_norm p3)).cast rfl ?_
  have : cs.length * (30 * V + 31) ≤ V * (30 * V + 31) := Nat.mul_le_mul_right _ (hM ▸ hMV)
  omega

/-! ## The forbidden-pair rows of one clause -/

def pfp_eT : Cmd := .seq (emL [sep]) (.seq (.push 12 true) (hg_dec 10))
def pfp_eP : Cmd := .seq (pfp_zs 6) (.seq (emL [zero]) pfp_G)

def pfp_fE : SatSym → Cmd
  | sep => .brk
  | pos => .seq pfp_eP pfp_eT
  | zero => pfp_eT
  | neg => pfp_eT

/-- The printed rows of one clause, from position `j` on (without padding). -/
def pfp_eS (M L : ℕ) (cs : List (List SatSym)) : ℕ → List SatSym → List SatSym
  | _, [] => []
  | j, a :: c => ((if a = pos then List.replicate M zero ++ [zero] ++ pfp_Go L j cs else []) ++
      [sep]) ++ pfp_eS M L cs (j + 1) c

def pfp_oE (cs : List (List SatSym)) (a : SatSym) (st : pfp_R) : List SatSym :=
  (if a = pos then List.replicate st.M zero ++ [zero] ++ pfp_Go st.L st.J cs else []) ++ [sep]
def pfp_nxE (_ : SatSym) (st : pfp_R) : pfp_R := {st with J := st.J + 1, D := st.D - 1}

theorem pfp_outE (cs : List (List SatSym)) : ∀ (c : List SatSym) (st : pfp_R),
    pfp_out (pfp_oE cs) pfp_nxE st c = pfp_eS st.M st.L cs st.J c ∧
      pfp_nx pfp_nxE st c = {st with J := st.J + c.length, D := st.D - c.length}
  | [], st => by simp [pfp_out, pfp_nx, pfp_eS]
  | a :: c, st => by
    obtain ⟨h1, h2⟩ := pfp_outE cs c (pfp_nxE a st)
    refine ⟨?_, ?_⟩
    · rw [pfp_out, h1]; simp [pfp_eS, pfp_oE, pfp_nxE]
    · rw [pfp_nx, h2]; simp only [pfp_nxE, List.length_cons]
      congr 1 <;> omega

/-- The bound of one step of the outer scan. -/
def pfp_BE (V : ℕ) : ℕ := V * (30 * V + 31) + 20 * V + 30

/-- The invariant of the outer scan. -/
def pfp_PE (V : ℕ) (cs : List (List SatSym)) (n : ℕ) (st : pfp_R) : Prop :=
  st.C2 = 0 ∧ st.X = 0 ∧ st.D2 = 0 ∧ st.L ≤ V ∧ st.M = cs.length ∧ st.M ≤ V ∧ st.J + n ≤ V

theorem pfp_ex_fE (V : ℕ) (cs : List (List SatSym)) (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V)
    (hW : (pfp_code cs).length ≤ V) {a : SatSym} (ha : a ≠ sep) (n : ℕ) (st : pfp_R)
    (hP : pfp_PE V cs (n + 1) st) :
    pfp_PE V cs n (pfp_nxE a st) ∧ ∀ O E,
      ExecLe (pfp_fE a) (pfp_S (pfp_code cs) O [] E st)
        (.norm (pfp_S (pfp_code cs) O [] (E ++ pfp_oE cs a st) (pfp_nxE a st))) (pfp_BE V) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
  refine ⟨⟨h1, h2, h3, h4, h5, h6, by simp only [pfp_nxE]; omega⟩, fun O E => ?_⟩
  have hT : ∀ E', ExecLe pfp_eT (pfp_S (pfp_code cs) O [] E' st)
      (.norm (pfp_S (pfp_code cs) O [] (E' ++ [sep]) (pfp_nxE a st))) 6 := by
    intro E'
    have q := (pfp_em_emL [sep] st (pfp_code cs) O [] E').seq_norm
      ((pfp_push (pfp_code cs) O [] (E' ++ [sep]) st pfp_ok12).seq_norm
        (pfp_dec (pfp_code cs) O [] (E' ++ [sep]) _ pfp_ok10))
    refine q.cast ?_ (by norm_num)
    simp [pfp_nxE]
  cases a with
  | sep => exact absurd rfl ha
  | zero => exact (hT E).cast (by simp [pfp_oE]) (by unfold pfp_BE; omega)
  | neg => exact (hT E).cast (by simp [pfp_oE]) (by unfold pfp_BE; omega)
  | pos =>
    have q1 := pfp_em_zs pfp_ok6 st (pfp_code cs) O [] E
    have q2 := pfp_em_emL [zero] st (pfp_code cs) O [] (E ++ List.replicate (pfp_rg st 6) zero)
    have q3 := pfp_ex_G V cs O (E ++ List.replicate (pfp_rg st 6) zero ++ [zero]) st hcs h5 h1
      h2 h3 (by omega) h4 h6 hW
    have q4 := hT (E ++ List.replicate (pfp_rg st 6) zero ++ [zero] ++ pfp_Go st.L st.J cs)
    refine ((q1.seq_norm (q2.seq_norm q3)).seq_norm q4).cast ?_ ?_
    · simp [pfp_oE, List.append_assoc]
    · simp only [pfp_rg6, pfp_BE, List.length_cons, List.length_nil]; omega

/-! ## The outer clause loop of the forbidden-pair rows -/

def pfp_sepD : Cmd := .loop (.pop 10 .brk (emL [sep]) (emL [sep]))

def pfp_eB : Cmd :=
  .seq (copyVia 5 10 11) (.seq (.loop (disp 3 pfp_fE)) (.seq pfp_sepD (drain 12)))

/-- The printed rows of one clause (with padding). -/
def pfp_eC (M L : ℕ) (cs : List (List SatSym)) (c : List SatSym) : List SatSym :=
  pfp_eS M L cs 0 c ++ List.replicate (L - c.length) sep

theorem pfp_ex_eB (V : ℕ) (cs : List (List SatSym)) (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V)
    (hW : (pfp_code cs).length ≤ V) (c rest E : List SatSym) (hc : sep ∉ c) (hcV : c.length ≤ V)
    (st : pfp_R) (hP : pfp_PE V cs c.length st) (hJ : st.J = 0) (hD : st.D = 0) :
    ExecLe pfp_eB (pfp_S (pfp_code cs) ((c ++ sep :: rest).flatMap ic) [] E st)
      (.norm (pfp_S (pfp_code cs) (rest.flatMap ic) [] (E ++ pfp_eC st.M st.L cs c) st))
      (V * (pfp_BE V + 2) + 15 * V + 20) := by
  set O := (c ++ sep :: rest).flatMap ic
  have p1 := pfp_copy (pfp_code cs) O [] E st pfp_ok5 pfp_ok10 (by norm_num)
  simp only [pfp_rg10, pfp_rg5, pfp_set10, hD, Nat.zero_add] at p1
  have hP1 : pfp_PE V cs c.length {st with D := st.L} := hP
  have p2 := pfp_scan3 pfp_fE rfl (pfp_oE cs) pfp_nxE (pfp_PE V cs) (pfp_BE V) (pfp_code cs) []
    (fun a ha n st' hP' => pfp_ex_fE V cs hcs hW ha n st' hP') c hc rest E {st with D := st.L}
    hP1
  obtain ⟨o1, o2⟩ := pfp_outE cs c {st with D := st.L}
  set s2 : pfp_R := {st with J := c.length, D := st.L - c.length}
  have p2' : ExecLe (.loop (disp 3 pfp_fE)) (pfp_S (pfp_code cs) O [] E {st with D := st.L})
      (.norm (pfp_S (pfp_code cs) (rest.flatMap ic) [] (E ++ pfp_eS st.M st.L cs 0 c) s2)) _ :=
    p2.cast (by rw [o1, o2]; simp [s2, hJ]) le_rfl
  have p3 := pfp_rep1 pfp_ok10 sep (pfp_code cs) (rest.flatMap ic) [] (st.L - c.length)
    (E ++ pfp_eS st.M st.L cs 0 c) s2 (by simp [s2])
  have p4 := pfp_drain (pfp_code cs) (rest.flatMap ic) []
    (E ++ pfp_eS st.M st.L cs 0 c ++ List.replicate (st.L - c.length) sep) (pfp_set s2 10 0)
    pfp_ok12
  have e4 : pfp_set (pfp_set s2 10 0) 12 0 = st := by
    simp only [s2, pfp_set10, pfp_set12]; cases st; simp_all
  rw [e4] at p4
  refine (p1.seq_norm (p2'.seq_norm (p3.seq_norm p4))).cast
    (by simp [pfp_eC, List.append_assoc]) ?_
  have hm : c.length * (pfp_BE V + 2) ≤ V * (pfp_BE V + 2) := Nat.mul_le_mul_right _ hcV
  have hL := hP.2.2.2.1
  simp only [pfp_rg12, s2, pfp_set10]
  omega

def pfp_eLoop : Cmd := .loop (.pop 8 .brk pfp_eB pfp_eB)

theorem pfp_ex_eLoop (V : ℕ) (cs : List (List SatSym)) (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V)
    (hW : (pfp_code cs).length ≤ V) : ∀ (r : List (List SatSym)) (E : List SatSym)
    (st : pfp_R), (∀ c ∈ r, sep ∉ c ∧ c.length ≤ V) → st.C = r.length → pfp_PE V cs V st →
    st.J = 0 → st.D = 0 →
    ExecLe pfp_eLoop (pfp_S (pfp_code cs) (pfp_code r) [] E st)
      (.norm (pfp_S (pfp_code cs) [] [] (E ++ r.flatMap (pfp_eC st.M st.L cs)) {st with C := 0}))
      (r.length * (V * (pfp_BE V + 2) + 15 * V + 21) + 2)
  | [], E, st, _, hC, _, _, _ => by
    refine (hg_cend (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg8, hC]; rfl)).cast ?_
      (by simp)
    have e : ({st with C := 0} : pfp_R) = st := by cases st; simp_all
    rw [e]; simp [pfp_code]
  | c :: r, E, st, hr, hC, hP, hJ, hD => by
    obtain ⟨hc, hcV⟩ := hr c (by simp)
    have hr' : ∀ c ∈ r, sep ∉ c ∧ c.length ≤ V := fun c' h => hr c' (by simp [h])
    simp only [List.length_cons] at hC
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
    have hPc : pfp_PE V cs c.length {st with C := r.length} :=
      ⟨h1, h2, h3, h4, h5, h6, by simp only; omega⟩
    have p1 := pfp_ex_eB V cs hcs hW c (r.flatMap (· ++ [sep])) E hc hcV {st with C := r.length}
      hPc hJ hD
    have ih := pfp_ex_eLoop V cs hcs hW r (E ++ pfp_eC st.M st.L cs c) {st with C := r.length}
      hr' rfl ⟨h1, h2, h3, h4, h5, h6, h7⟩ hJ hD
    rw [pfp_code_cons]
    refine (hg_cstep (n := r.length) (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg8, hC])
      (by rw [pfp_updS _ _ _ _ _ pfp_ok8]; exact p1) ih).cast ?_ ?_
    · simp [List.append_assoc]
    · simp only [List.length_cons]; nlinarith

end Pnp.Karp.PathForb
