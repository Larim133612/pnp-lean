import Pnp.Karp.PathForbProgB

/-!
# The PATH WITH FORBIDDEN PAIRS reduction program, part 3: the other rows

* `pfp_cnt`: `L += |trunc w|`, `M += #clauses`;
* `pfp_hd`: the three header rows;
* `pfp_aLoop`: the adjacency rows of the clause vertices (`cRow`);
* `pfp_cLoop`: the adjacency rows of the literal vertices (`lRow`);
* `pfp_dL`: empty rows.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Rows indexed from `m`. -/
def pfp_it (F : ℕ → List SatSym → List SatSym) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | m, c :: r => F m c ++ pfp_it F (m + 1) r

/-! ## Counting -/

def pfp_cntB : SatSym → Cmd
  | sep => .seq (.push 5 true) (.push 6 true)
  | _ => .push 5 true

def pfp_cnt : Cmd := .loop (disp 4 pfp_cntB)

theorem pfp_ex_cnt (W O : Str) : ∀ (l E : List SatSym) (s : pfp_R),
    ExecLe pfp_cnt (pfp_S W O (l.flatMap ic) E s)
      (.norm (pfp_S W O [] E {s with L := s.L + l.length, M := s.M + (l.flatMap hg).length}))
      (4 * l.length + 2)
  | [], E, s => (ex_disp_nil rfl).cast (by simp) (by simp)
  | a :: l, E, s => by
    have hb : ExecLe (pfp_cntB a) (pfp_S W O (l.flatMap ic) E s)
        (.norm (pfp_S W O (l.flatMap ic) E {s with L := s.L + 1, M := s.M + (hg a).length})) 2 := by
      cases a with
      | sep =>
        exact ((pfp_push W O _ E s pfp_ok5).seq_norm (pfp_push W O _ E _ pfp_ok6)).cast
          (by simp [hg]) le_rfl
      | zero => exact (pfp_push W O _ E s pfp_ok5).cast (by simp [hg]) (by omega)
      | pos => exact (pfp_push W O _ E s pfp_ok5).cast (by simp [hg]) (by omega)
      | neg => exact (pfp_push W O _ E s pfp_ok5).cast (by simp [hg]) (by omega)
    have hd := ex_disp (k := 4) (f := pfp_cntB) (s := a) (Q' := l.flatMap ic)
      (σ := pfp_S W O ((a :: l).flatMap ic) E s) (by simp) (by rw [pfp_updS4]; exact hb)
    have ih := pfp_ex_cnt W O l E {s with L := s.L + 1, M := s.M + (hg a).length}
    refine (ExecLe.loop_norm hd ih).cast ?_ (by simp; omega)
    congr 2; simp only [List.length_cons, List.flatMap_cons, List.length_append]; congr 1 <;> omega

/-! ## The header -/

def pfp_hL : Cmd := .loop (.pop 8 .brk (pfp_zs 5) (pfp_zs 5))

def pfp_hd : Cmd :=
  .seq (.seq (pfp_zs 6) (emL [zero])) (.seq (copyVia 6 8 11) (.seq pfp_hL
    (.seq (emL [sep, sep]) (.seq (pfp_zs 6) (emL [sep])))))

/-- The printed header. -/
def pfp_hdO (M L : ℕ) : List SatSym :=
  List.replicate M zero ++ [zero] ++ (List.replicate M (List.replicate L zero)).flatten ++
    [sep, sep] ++ List.replicate M zero ++ [sep]

theorem pfp_ex_hd (V : ℕ) (st : pfp_R) (hC : st.C = 0) (hM : st.M ≤ V) (hL : st.L ≤ V) :
    pfp_Em pfp_hd st (pfp_hdO st.M st.L) (V * (9 * V + 7) + 30 * V + 40) := by
  intro W O Q E
  have q1 := ((pfp_em_zs pfp_ok6 st).seq (pfp_em_emL [zero] st)) W O Q E
  have q2 := pfp_copy W O Q (E ++ (List.replicate (pfp_rg st 6) zero ++ [zero])) st pfp_ok6
    pfp_ok8 (by norm_num)
  simp only [pfp_rg8, pfp_rg6, pfp_set8, hC, Nat.zero_add] at q2
  have q3 := pfp_rep (B := 9 * st.L + 6) (o := List.replicate st.L zero) pfp_ok8 W O Q st.M
    (E ++ (List.replicate (pfp_rg st 6) zero ++ [zero])) {st with C := st.M} (by simp)
    (fun k => (pfp_em_zs pfp_ok5 _).cast (by simp) (by simp))
  have e3 : pfp_set {st with C := st.M} 8 0 = st := by
    simp only [pfp_set8]; cases st; simp_all
  rw [e3] at q3
  have q4 := ((pfp_em_emL [sep, sep] st).seq ((pfp_em_zs pfp_ok6 st).seq
    (pfp_em_emL [sep] st))) W O Q (E ++ (List.replicate (pfp_rg st 6) zero ++ [zero]) ++
      (List.replicate st.M (List.replicate st.L zero)).flatten)
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).cast ?_ ?_
  · simp [pfp_hdO, List.append_assoc]
  · have : st.M * (9 * st.L + 6 + 1) ≤ V * (9 * V + 7) := Nat.mul_le_mul hM (by omega)
    simp only [pfp_rg6, List.length_cons, List.length_nil]
    omega

/-! ## The adjacency rows of the clause vertices -/

/-- The entry of a clause symbol in a clause row. -/
def pfp_lit (a : SatSym) : SatSym := if isLit a then pos else zero

def pfp_fA : SatSym → Cmd
  | sep => .brk
  | a => emL [pfp_lit a]

theorem pfp_ex_fA {a : SatSym} (ha : a ≠ sep) (W O Q : Str) (E : List SatSym) (st : pfp_R) :
    ExecLe (pfp_fA a) (pfp_S W O Q E st) (.norm (pfp_S W O Q (E ++ [pfp_lit a]) st)) 3 := by
  cases a with
  | sep => exact absurd rfl ha
  | zero => exact pfp_em_emL [pfp_lit zero] st W O Q E
  | pos => exact pfp_em_emL [pfp_lit pos] st W O Q E
  | neg => exact pfp_em_emL [pfp_lit neg] st W O Q E

theorem pfp_outA : ∀ (c : List SatSym) (st : pfp_R),
    pfp_out (fun a _ => [pfp_lit a]) (fun _ st => st) st c = c.map pfp_lit ∧
      pfp_nx (fun _ st => st) st c = st
  | [], st => by simp [pfp_out, pfp_nx]
  | a :: c, st => by
    obtain ⟨h1, h2⟩ := pfp_outA c st
    exact ⟨by rw [pfp_out, h1]; simp, by rw [pfp_nx, h2]⟩

def pfp_aB : Cmd :=
  .seq (pfp_zs 9) (.seq (.loop (disp 3 pfp_fA)) (.seq (emL [sep]) (copyVia 5 9 11)))

def pfp_aLoop : Cmd := .loop (.pop 8 .brk pfp_aB pfp_aB)

/-- A clause row (with `sep`). -/
def pfp_FA (M L k : ℕ) (c : List SatSym) : List SatSym :=
  List.replicate (M + 1 + k * L) zero ++ c.map pfp_lit ++ [sep]

theorem pfp_ex_aLoop (V : ℕ) (W Q : Str) : ∀ (r : List (List SatSym)) (m : ℕ) (E : List SatSym)
    (st : pfp_R), (∀ c ∈ r, sep ∉ c ∧ c.length ≤ V) → st.C = r.length →
    st.A = st.M + 1 + m * st.L → st.M + 1 + (m + r.length) * st.L ≤ V → st.L ≤ V →
    ExecLe pfp_aLoop (pfp_S W (pfp_code r) Q E st)
      (.norm (pfp_S W [] Q (E ++ pfp_it (pfp_FA st.M st.L) m r)
        {st with C := 0, A := st.M + 1 + (m + r.length) * st.L}))
      (r.length * (20 * V + 21) + 2)
  | [], m, E, st, _, hC, hA, _, _ => by
    refine (hg_cend (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg8, hC]; rfl)).cast ?_
      (by simp)
    have e : ({st with C := 0, A := st.M + 1 + (m + ([] : List (List SatSym)).length) * st.L} :
        pfp_R) = st := by
      cases st; simp_all
    rw [e]; simp [pfp_it, pfp_code]
  | c :: r, m, E, st, hr, hC, hA, hV, hL => by
    obtain ⟨hc, hcV⟩ := hr c (by simp)
    have hr' : ∀ c ∈ r, sep ∉ c ∧ c.length ≤ V := fun c' h => hr c' (by simp [h])
    simp only [List.length_cons] at hC hV
    set s1 : pfp_R := {st with C := r.length}
    set O := (c ++ sep :: r.flatMap (· ++ [sep])).flatMap ic
    have p1 := pfp_em_zs pfp_ok9 s1 W O Q E
    have p2 := pfp_scan3 pfp_fA rfl (fun a _ => [pfp_lit a]) (fun _ st => st) (fun _ _ => True) 3
      W Q (fun a ha _ st' _ => ⟨trivial, fun O' E' => pfp_ex_fA ha W O' Q E' st'⟩) c hc
      (r.flatMap (· ++ [sep])) (E ++ List.replicate (pfp_rg s1 9) zero) s1 trivial
    obtain ⟨o1, o2⟩ := pfp_outA c s1
    rw [o1, o2] at p2
    have p3 := pfp_em_emL [sep] s1 W ((r.flatMap (· ++ [sep])).flatMap ic) Q
      (E ++ List.replicate (pfp_rg s1 9) zero ++ c.map pfp_lit)
    have p4 := pfp_copy W ((r.flatMap (· ++ [sep])).flatMap ic) Q
      (E ++ List.replicate (pfp_rg s1 9) zero ++ c.map pfp_lit ++ [sep]) s1 pfp_ok5 pfp_ok9
      (by norm_num)
    set s2 : pfp_R := {st with C := r.length, A := st.A + st.L}
    have e4 : pfp_set s1 9 (pfp_rg s1 9 + pfp_rg s1 5) = s2 := by simp [s1, s2]
    rw [e4] at p4
    have ih := pfp_ex_aLoop V W Q r (m + 1)
      (E ++ List.replicate (pfp_rg s1 9) zero ++ c.map pfp_lit ++ [sep]) s2 hr' rfl
      (by simp only [s2, hA]; ring) (by simp only [s2]; nlinarith) hL
    rw [pfp_code_cons]
    refine (hg_cstep (n := r.length) (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg8, hC])
      (by rw [pfp_updS _ _ _ _ _ pfp_ok8]; exact p1.seq_norm (p2.seq_norm (p3.seq_norm p4))) ih).cast
      ?_ ?_
    · congr 2
      · simp only [s2, s1, pfp_rg9, pfp_it, pfp_FA, hA, List.append_assoc]
      · simp only [s2]; congr 1; simp only [List.length_cons]; ring
    · have hA' : st.A ≤ V := by rw [hA]; nlinarith
      have hm : c.length * (3 + 2) ≤ V * 5 := Nat.mul_le_mul_right _ hcV
      simp only [s1, pfp_rg9, pfp_rg5, List.length_cons, List.length_nil] at *
      nlinarith

/-! ## The adjacency rows of the literal vertices -/

/-- The printed row of a literal vertex (with `sep`, `A = k + 1`). -/
def pfp_oC (A : ℕ) (a : SatSym) : List SatSym :=
  if isLit a then List.replicate A zero ++ [pos, sep] else [sep]

def pfp_cL : Cmd := .seq (pfp_zs 9) (emL [pos, sep])

def pfp_fC : SatSym → Cmd
  | sep => .brk
  | zero => .seq (emL [sep]) (hg_dec 10)
  | pos => .seq pfp_cL (hg_dec 10)
  | neg => .seq pfp_cL (hg_dec 10)

theorem pfp_ex_fC (V : ℕ) {a : SatSym} (ha : a ≠ sep) (W O Q : Str) (E : List SatSym)
    (st : pfp_R) (hA : st.A ≤ V) :
    ExecLe (pfp_fC a) (pfp_S W O Q E st)
      (.norm (pfp_S W O Q (E ++ pfp_oC st.A a) {st with D := st.D - 1})) (9 * V + 13) := by
  have hL : ExecLe pfp_cL (pfp_S W O Q E st)
      (.norm (pfp_S W O Q (E ++ (List.replicate st.A zero ++ [pos, sep])) st)) (9 * V + 11) :=
    (((pfp_em_zs pfp_ok9 st).seq (pfp_em_emL [pos, sep] st)) W O Q E).cast (by simp)
      (by simp; omega)
  cases a with
  | sep => exact absurd rfl ha
  | zero =>
    exact ((pfp_em_emL [sep] st W O Q E).seq_norm (pfp_dec W O Q _ st pfp_ok10)).cast
      (by simp [pfp_oC, isLit]) (by simp)
  | pos =>
    exact (hL.seq_norm (pfp_dec W O Q _ st pfp_ok10)).cast (by simp [pfp_oC, isLit]) (by omega)
  | neg =>
    exact (hL.seq_norm (pfp_dec W O Q _ st pfp_ok10)).cast (by simp [pfp_oC, isLit]) (by omega)

theorem pfp_outC : ∀ (c : List SatSym) (st : pfp_R),
    pfp_out (fun a st => pfp_oC st.A a) (fun _ st => {st with D := st.D - 1}) st c =
      c.flatMap (pfp_oC st.A) ∧
      pfp_nx (fun _ st => {st with D := st.D - 1}) st c = {st with D := st.D - c.length}
  | [], st => by simp [pfp_out, pfp_nx]
  | a :: c, st => by
    obtain ⟨h1, h2⟩ := pfp_outC c {st with D := st.D - 1}
    refine ⟨by rw [pfp_out, h1]; simp, ?_⟩
    rw [pfp_nx, h2]; simp only [List.length_cons]; congr 1; omega

def pfp_cB : Cmd :=
  .seq (copyVia 5 10 11) (.seq (.loop (disp 3 pfp_fC)) (.seq pfp_sepD (.push 9 true)))

def pfp_cLoop : Cmd := .loop (.pop 8 .brk pfp_cB pfp_cB)

/-- The rows of the literal vertices of a clause. -/
def pfp_FC (L k : ℕ) (c : List SatSym) : List SatSym :=
  c.flatMap (pfp_oC (k + 1)) ++ List.replicate (L - c.length) sep

/-- Cost of one clause. -/
def pfp_BC (V : ℕ) : ℕ := V * (9 * V + 15) + 10 * V + 10

theorem pfp_ex_cLoop (V : ℕ) (W Q : Str) : ∀ (r : List (List SatSym)) (m : ℕ) (E : List SatSym)
    (st : pfp_R), (∀ c ∈ r, sep ∉ c ∧ c.length ≤ V) → st.C = r.length → st.A = m + 1 →
    st.D = 0 → m + r.length + 1 ≤ V → st.L ≤ V →
    ExecLe pfp_cLoop (pfp_S W (pfp_code r) Q E st)
      (.norm (pfp_S W [] Q (E ++ pfp_it (pfp_FC st.L) m r)
        {st with C := 0, A := m + 1 + r.length}))
      (r.length * (pfp_BC V + 1) + 2)
  | [], m, E, st, _, hC, hA, _, _, _ => by
    refine (hg_cend (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg8, hC]; rfl)).cast ?_
      (by simp)
    have e : ({st with C := 0, A := m + 1 + ([] : List (List SatSym)).length} : pfp_R) = st := by
      cases st; simp_all
    rw [e]; simp [pfp_it, pfp_code]
  | c :: r, m, E, st, hr, hC, hA, hD, hV, hL => by
    obtain ⟨hc, hcV⟩ := hr c (by simp)
    have hr' : ∀ c ∈ r, sep ∉ c ∧ c.length ≤ V := fun c' h => hr c' (by simp [h])
    simp only [List.length_cons] at hC hV
    set s1 : pfp_R := {st with C := r.length}
    set O := (c ++ sep :: r.flatMap (· ++ [sep])).flatMap ic
    set R := (r.flatMap (· ++ [sep])).flatMap ic
    have p1 := pfp_copy W O Q E s1 pfp_ok5 pfp_ok10 (by norm_num)
    have e1 : pfp_set s1 10 (pfp_rg s1 10 + pfp_rg s1 5) = {st with C := r.length, D := st.L} := by
      simp [s1, hD]
    rw [e1] at p1
    have p2 := pfp_scan3 pfp_fC rfl (fun a st => pfp_oC st.A a)
      (fun _ st => {st with D := st.D - 1}) (fun _ st => st.A ≤ V) (9 * V + 13) W Q
      (fun a ha _ st' h => ⟨h, fun O' E' => pfp_ex_fC V ha W O' Q E' st' h⟩) c hc
      (r.flatMap (· ++ [sep])) E {st with C := r.length, D := st.L} (by simp only; omega)
    obtain ⟨o1, o2⟩ := pfp_outC c {st with C := r.length, D := st.L}
    set sa : pfp_R := {st with C := r.length, D := st.L - c.length}
    have p2' : ExecLe (.loop (disp 3 pfp_fC)) (pfp_S W O Q E {st with C := r.length, D := st.L})
        (.norm (pfp_S W R Q (E ++ c.flatMap (pfp_oC st.A)) sa)) _ :=
      p2.cast (by rw [o1, o2]) le_rfl
    have p3 := pfp_rep1 pfp_ok10 sep W R Q (st.L - c.length)
      (E ++ c.flatMap (pfp_oC st.A)) sa (by simp [sa])
    have p4 := pfp_push W R Q (E ++ c.flatMap (pfp_oC st.A) ++
      List.replicate (st.L - c.length) sep) (pfp_set sa 10 0) pfp_ok9
    set s2 : pfp_R := {st with C := r.length, A := st.A + 1}
    have e4 : pfp_set (pfp_set sa 10 0) 9 (pfp_rg (pfp_set sa 10 0) 9 + 1) = s2 := by
      simp only [s2, sa, pfp_set10, pfp_set9, pfp_rg9]; cases st; simp_all
    rw [e4] at p4
    have ih := pfp_ex_cLoop V W Q r (m + 1)
      (E ++ c.flatMap (pfp_oC st.A) ++ List.replicate (st.L - c.length) sep) s2 hr' rfl
      (by simp only [s2, hA]) (by simp only [s2, hD]) (by omega) hL
    rw [pfp_code_cons]
    refine (hg_cstep (n := r.length) (by rw [pfp_Sreg _ _ _ _ _ (by norm_num), pfp_rg8, hC])
      (by rw [pfp_updS _ _ _ _ _ pfp_ok8]; exact p1.seq_norm (p2'.seq_norm (p3.seq_norm p4))) ih).cast
      ?_ ?_
    · congr 2
      · simp only [s2, pfp_it, pfp_FC, hA, List.append_assoc]
      · simp only [s2]; congr 1; simp only [List.length_cons]; omega
    · have hm : c.length * (9 * V + 13 + 2) ≤ V * (9 * V + 15) := Nat.mul_le_mul hcV le_rfl
      have hLc : st.L - c.length ≤ V := by omega
      simp only [s1, pfp_rg5, pfp_BC, List.length_cons, Nat.add_mul, Nat.one_mul] at *
      omega

end Pnp.Karp.PathForb
