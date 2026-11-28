import Pnp.Karp.DisjPathsProgA

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 2: the inner scan

`dpp_G P` prints, reading a copy of `W` on stack `4`, for every clause `c` (index `k'`) and every
position `j' < L` the entry block `P (dpp_cl (Kc - k')) (j' = J) (c[j'])` (`dpp_obP`).
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Entry blocks (of length at most `3`). -/
def dpp_okP (pe : Bool → SatSym → List SatSym) : Prop := ∀ b a, (pe b a).length ≤ 3

/-! ## The position test -/

/-- Print `pe (X = 1) a`; decrement `X`. -/
def dpp_xs (pe : Bool → SatSym → List SatSym) (a : SatSym) : Cmd :=
  .pop 14 (emL (pe false a)) .skip
    (.pop 14 (emL (pe true a)) .skip (.seq (.push 14 true) (emL (pe false a))))

theorem dpp_ex_xs (pe : Bool → SatSym → List SatSym) (hpe : dpp_okP pe) (a : SatSym)
    (W O Q : Str) (E : List SatSym) (st : dpp_R) :
    ExecLe (dpp_xs pe a) (dpp_S W O Q E st)
      (.norm (dpp_S W O Q (E ++ pe (decide (st.X = 1)) a) {st with X := st.X - 1})) 10 := by
  have h1 := hpe false a
  have h2 := hpe true a
  rcases hX : st.X with _ | _ | n
  · refine (ExecLe.pop_nil (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg14, hX]; rfl)
      (dpp_em_emL (pe false a) st W O Q E)).cast ?_ (by omega)
    have e : ({st with X := 0 - 1} : dpp_R) = st := by cases st; simp_all
    rw [e]; simp
  · refine ExecLe.pop_cons (b := true) (s := List.replicate 0 true)
      (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg14, hX]; rfl) ?_
    rw [if_pos rfl, dpp_updS _ _ _ _ _ dpp_ok14]
    refine (ExecLe.pop_nil (by rw [dpp_Sreg _ _ _ _ _ (by norm_num)]; simp)
      (dpp_em_emL (pe true a) _ W O Q E)).cast ?_ (by omega)
    simp
  · refine ExecLe.pop_cons (b := true) (s := List.replicate (n + 1) true)
      (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg14, hX]; rfl) ?_
    rw [if_pos rfl, dpp_updS _ _ _ _ _ dpp_ok14]
    refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [dpp_Sreg _ _ _ _ _ (by norm_num)]; simp [List.replicate_succ]) ?_
    rw [if_pos rfl, dpp_updS _ _ _ _ _ dpp_ok14]
    refine ((dpp_push W O Q E _ dpp_ok14).seq_norm (dpp_em_emL (pe false a) _ W O Q E)).cast ?_
      (by omega)
    simp

/-- One step of the inner scan. -/
def dpp_fI (pe : Bool → SatSym → List SatSym) : SatSym → Cmd
  | sep => .brk
  | a => .seq (dpp_xs pe a) (hg_dec 15)

theorem dpp_ex_fI (pe : Bool → SatSym → List SatSym) (hpe : dpp_okP pe) {a : SatSym}
    (ha : a ≠ sep) (W O Q : Str) (E : List SatSym) (st : dpp_R) :
    ExecLe (dpp_fI pe a) (dpp_S W O Q E st)
      (.norm (dpp_S W O Q (E ++ pe (decide (st.X = 1)) a)
        {st with X := st.X - 1, D2 := st.D2 - 1})) 12 := by
  have h := (dpp_ex_xs pe hpe a W O Q E st).seq_norm (dpp_dec W O Q _ _ dpp_ok15)
  have e : dpp_set { st with X := st.X - 1 } 15 (dpp_rg { st with X := st.X - 1 } 15 - 1) =
      {st with X := st.X - 1, D2 := st.D2 - 1} := by simp
  rw [e] at h
  cases a with
  | sep => exact absurd rfl ha
  | zero => exact h
  | pos => exact h
  | neg => exact h

/-- The printed blocks of the symbols of a clause (`X = J + 1 - j'` at position `j'`). -/
def dpp_sc (pe : Bool → SatSym → List SatSym) : ℕ → List SatSym → List SatSym
  | _, [] => []
  | X, a :: c => pe (decide (X = 1)) a ++ dpp_sc pe (X - 1) c

/-- The printed blocks of the padding. -/
def dpp_zp (pe : Bool → SatSym → List SatSym) : ℕ → ℕ → List SatSym
  | _, 0 => []
  | X, n + 1 => pe (decide (X = 1)) zero ++ dpp_zp pe (X - 1) n

theorem dpp_outI (pe : Bool → SatSym → List SatSym) : ∀ (c : List SatSym) (st : dpp_R),
    dpp_out (fun a st => pe (decide (st.X = 1)) a)
      (fun _ st => {st with X := st.X - 1, D2 := st.D2 - 1}) st c = dpp_sc pe st.X c ∧
      dpp_nx (fun _ st => {st with X := st.X - 1, D2 := st.D2 - 1}) st c =
        {st with X := st.X - c.length, D2 := st.D2 - c.length}
  | [], st => by simp [dpp_out, dpp_nx, dpp_sc]
  | a :: c, st => by
    obtain ⟨h1, h2⟩ := dpp_outI pe c {st with X := st.X - 1, D2 := st.D2 - 1}
    refine ⟨?_, ?_⟩
    · rw [dpp_out, h1]; simp [dpp_sc]
    · rw [dpp_nx, h2]; simp only [List.length_cons]
      congr 1 <;> omega

def dpp_padI (pe : Bool → SatSym → List SatSym) : Cmd :=
  .loop (.pop 15 .brk (dpp_xs pe zero) (dpp_xs pe zero))

theorem dpp_ro_pad (pe : Bool → SatSym → List SatSym) : ∀ (n : ℕ) (st : dpp_R),
    dpp_ro 15 (fun st => pe (decide (st.X = 1)) zero) (fun st => {st with X := st.X - 1}) n st =
      dpp_zp pe st.X n ∧
    dpp_rn 15 (fun st => {st with X := st.X - 1}) n st =
      (if n = 0 then st else {st with X := st.X - n, D2 := 0})
  | 0, st => by simp [dpp_ro, dpp_rn, dpp_zp]
  | n + 1, st => by
    obtain ⟨h1, h2⟩ := dpp_ro_pad pe n {st with X := st.X - 1, D2 := n}
    refine ⟨?_, ?_⟩
    · simp only [dpp_ro, dpp_set15]; rw [h1]; simp [dpp_zp]
    · simp only [dpp_rn, dpp_set15]; rw [h2]
      cases st; rcases n with _ | n <;> simp <;> omega

theorem dpp_ex_padI (pe : Bool → SatSym → List SatSym) (hpe : dpp_okP pe) (W O Q : Str)
    (n : ℕ) (E : List SatSym) (st : dpp_R) (hD : st.D2 = n) :
    ExecLe (dpp_padI pe) (dpp_S W O Q E st)
      (.norm (dpp_S W O Q (E ++ dpp_zp pe st.X n) {st with X := st.X - n, D2 := 0}))
      (n * 11 + 2) := by
  have p := dpp_repS dpp_ok15 (fun st => pe (decide (st.X = 1)) zero)
    (fun st => {st with X := st.X - 1}) (fun _ _ => True) 10 W O Q
    (fun m st' _ _ => ⟨trivial, by simp, fun E' => dpp_ex_xs pe hpe zero W O Q E' _⟩)
    n E st (by simp [hD]) trivial
  obtain ⟨h1, h2⟩ := dpp_ro_pad pe n st
  rw [h1, h2] at p
  refine p.cast ?_ (by omega)
  split_ifs with hn
  · subst hn; have e : ({st with X := st.X - 0, D2 := 0} : dpp_R) = st := by
      cases st; simp_all
    rw [e]
  · rfl

/-! ## One clause -/

def dpp_cb (pe : Bool → SatSym → List SatSym) : Cmd :=
  .seq (copyVia 12 14 11) (.seq (.push 14 true) (.seq (copyVia 5 15 11)
    (.seq (.loop (disp 4 (dpp_fI pe))) (.seq (dpp_padI pe) (drain 14)))))

theorem dpp_ex_cb (pe : Bool → SatSym → List SatSym) (hpe : dpp_okP pe) (V : ℕ) (W O : Str)
    (c rest E : List SatSym) (hc : sep ∉ c) (st : dpp_R)
    (hX : st.X = 0) (hD2 : st.D2 = 0) (hJ : st.J ≤ V) (hL : st.L ≤ V) (hcV : c.length ≤ V) :
    ExecLe (dpp_cb pe) (dpp_S W O ((c ++ sep :: rest).flatMap ic) E st)
      (.norm (dpp_S W O (rest.flatMap ic)
        (E ++ (dpp_sc pe (st.J + 1) c ++ dpp_zp pe (st.J + 1 - c.length) (st.L - c.length))) st))
      (40 * V + 40) := by
  set Q := (c ++ sep :: rest).flatMap ic
  have p1 := dpp_copy W O Q E st dpp_ok12 dpp_ok14 (by norm_num)
  set s1 := dpp_set st 14 (dpp_rg st 14 + dpp_rg st 12)
  have p2 := dpp_push W O Q E s1 dpp_ok14
  set s2 := dpp_set s1 14 (dpp_rg s1 14 + 1)
  have p3 := dpp_copy W O Q E s2 dpp_ok5 dpp_ok15 (by norm_num)
  set s3 := dpp_set s2 15 (dpp_rg s2 15 + dpp_rg s2 5)
  have hs3 : s3 = {st with X := st.J + 1, D2 := st.L} := by
    simp [s3, s2, s1, hX, hD2]
  have p4 := dpp_scan4 (dpp_fI pe) rfl (fun a st => pe (decide (st.X = 1)) a)
    (fun _ st => {st with X := st.X - 1, D2 := st.D2 - 1}) (fun _ _ => True) 12 W O
    (fun a ha _ st' _ => ⟨trivial, fun Q' E' => dpp_ex_fI pe hpe ha W O Q' E' st'⟩) c hc rest E
    s3 trivial
  obtain ⟨o1, o2⟩ := dpp_outI pe c s3
  set s4 : dpp_R := {st with X := st.J + 1 - c.length, D2 := st.L - c.length}
  have p4' : ExecLe (.loop (disp 4 (dpp_fI pe))) (dpp_S W O Q E s3)
      (.norm (dpp_S W O (rest.flatMap ic) (E ++ dpp_sc pe (st.J + 1) c) s4)) _ :=
    p4.cast (by rw [o1, o2, hs3]) le_rfl
  have p5 := dpp_ex_padI pe hpe W O (rest.flatMap ic) (st.L - c.length)
    (E ++ dpp_sc pe (st.J + 1) c) s4 rfl
  have p6 := dpp_drain W O (rest.flatMap ic)
    (E ++ dpp_sc pe (st.J + 1) c ++ dpp_zp pe s4.X (st.L - c.length))
    {s4 with X := s4.X - (st.L - c.length), D2 := 0} dpp_ok14
  have e6 : dpp_set {s4 with X := s4.X - (st.L - c.length), D2 := 0} 14 0 = st := by
    simp only [s4, dpp_set14]; cases st; simp_all
  rw [e6] at p6
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4'.seq_norm (p5.seq_norm p6))))).cast
    (by simp [s4, List.append_assoc]) ?_
  have hm : c.length * (12 + 2) ≤ V * 14 := Nat.mul_le_mul_right _ hcV
  have hm2 : (st.L - c.length) * 11 ≤ V * 11 := Nat.mul_le_mul_right _ (by omega)
  simp only [dpp_rg12, dpp_rg5, dpp_rg14, dpp_rg15, s1, s2, s4, dpp_set14, dpp_set15, hX]
  omega

/-- The block of one clause. -/
def dpp_blk (pe : Bool → SatSym → List SatSym) (L J : ℕ) (c : List SatSym) : List SatSym :=
  (List.range L).flatMap fun j' => pe (decide (j' = J)) (c.getD j' zero)

theorem dpp_zp_range (pe : Bool → SatSym → List SatSym) (J : ℕ) : ∀ (n i : ℕ),
    (List.range' i n).flatMap (fun j' => pe (decide (j' = J)) zero) = dpp_zp pe (J + 1 - i) n
  | 0, i => rfl
  | n + 1, i => by
    rw [List.range'_succ, List.flatMap_cons, dpp_zp_range pe J n (i + 1), dpp_zp]
    congr 2
    · by_cases h : i = J
      · subst h; simp
      · rw [decide_eq_false h, decide_eq_false]; omega

theorem dpp_blk_aux (pe : Bool → SatSym → List SatSym) (J : ℕ) : ∀ (c : List SatSym) (i n : ℕ),
    c.length ≤ n →
    (List.range' i n).flatMap (fun j' => pe (decide (j' = J)) (c.getD (j' - i) zero)) =
      dpp_sc pe (J + 1 - i) c ++ dpp_zp pe (J + 1 - i - c.length) (n - c.length)
  | [], i, n, _ => by
    simp only [List.getD_nil, dpp_sc, List.length_nil, Nat.sub_zero, List.nil_append]
    exact dpp_zp_range pe J n i
  | a :: c, i, 0, h => by simp at h
  | a :: c, i, n + 1, h => by
    rw [List.range'_succ, List.flatMap_cons]
    have e : (List.range' (i + 1) n).flatMap
        (fun j' => pe (decide (j' = J)) ((a :: c).getD (j' - i) zero)) =
        (List.range' (i + 1) n).flatMap (fun j' => pe (decide (j' = J)) (c.getD (j' - (i + 1)) zero)) := by
      refine List.flatMap_congr fun j hj => ?_
      rw [List.mem_range'_1] at hj
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getD_cons_succ]
    simp only [List.length_cons] at h
    rw [e, dpp_blk_aux pe J c (i + 1) n (by omega)]
    simp only [dpp_sc, Nat.sub_self, List.getD_cons_zero, List.length_cons, List.append_assoc]
    congr 1
    · congr 1
      by_cases h : i = J
      · subst h; simp
      · rw [decide_eq_false h, decide_eq_false]; omega
    · rw [show J + 1 - (i + 1) = J + 1 - i - 1 by omega,
        show J + 1 - i - 1 - c.length = J + 1 - i - (c.length + 1) by omega,
        show n - c.length = n + 1 - (c.length + 1) by omega]

theorem dpp_blk_eq (pe : Bool → SatSym → List SatSym) (L J : ℕ) (c : List SatSym)
    (h : c.length ≤ L) :
    dpp_sc pe (J + 1) c ++ dpp_zp pe (J + 1 - c.length) (L - c.length) = dpp_blk pe L J c := by
  have := dpp_blk_aux pe J c 0 L h
  simp only [Nat.sub_zero, ← List.range_eq_range'] at this
  rw [dpp_blk, this]

/-! ## The inner clause loop and `G` -/

def dpp_gB (P : ℕ → Bool → SatSym → List SatSym) : Cmd :=
  .seq (dpp_cls fun i => dpp_cb (P i)) (hg_dec 16)

def dpp_gLoop (P : ℕ → Bool → SatSym → List SatSym) : Cmd :=
  .loop (.pop 13 .brk (dpp_gB P) (dpp_gB P))

/-- The printed blocks of all clauses `cs` (clause test counter `Kc`). -/
def dpp_obP (P : ℕ → Bool → SatSym → List SatSym) (L J : ℕ) :
    ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | Kc, c :: cs => dpp_blk (P (dpp_cl Kc)) L J c ++ dpp_obP P L J (Kc - 1) cs

theorem dpp_ex_gLoop (P : ℕ → Bool → SatSym → List SatSym) (hP : ∀ i, dpp_okP (P i)) (V : ℕ)
    (W O : Str) : ∀ (cs : List (List SatSym)) (E : List SatSym)
    (st : dpp_R), (∀ c ∈ cs, sep ∉ c ∧ c.length ≤ st.L) → st.C2 = cs.length → st.X = 0 →
    st.D2 = 0 → st.J ≤ V → st.L ≤ V →
    ExecLe (dpp_gLoop P) (dpp_S W O (dpp_code cs) E st)
      (.norm (dpp_S W O [] (E ++ dpp_obP P st.L st.J st.Kc cs)
        {st with C2 := 0, Kc := st.Kc - cs.length}))
      (cs.length * (40 * V + 53) + 2)
  | [], E, st, _, hC, _, _, _, _ => by
    refine (hg_cend (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg13, hC]; rfl)).cast ?_
      (by simp)
    have e : ({st with C2 := 0, Kc := st.Kc - ([] : List (List SatSym)).length} : dpp_R) = st := by
      cases st; simp_all
    rw [e]; simp [dpp_obP, dpp_code]
  | c :: cs, E, st, hcs, hC, hX, hD2, hJ, hL => by
    obtain ⟨hc, hcL⟩ := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ st.L := fun c' h => hcs c' (by simp [h])
    simp only [List.length_cons] at hC
    set s1 : dpp_R := {st with C2 := cs.length}
    have p1 := dpp_ex_cb (P (dpp_cl s1.Kc)) (hP _) V W O c (cs.flatMap (· ++ [sep])) E hc s1
      hX hD2 hJ hL (by omega)
    have p2 := dpp_ex_cls (fun i => dpp_cb (P i)) W O _ E s1 _ _ p1
    have p3 := dpp_dec W O ((cs.flatMap (· ++ [sep])).flatMap ic)
      (E ++ (dpp_sc (P (dpp_cl s1.Kc)) (s1.J + 1) c ++
        dpp_zp (P (dpp_cl s1.Kc)) (s1.J + 1 - c.length) (s1.L - c.length))) s1 dpp_ok16
    set s2 : dpp_R := {st with C2 := cs.length, Kc := st.Kc - 1}
    have e3 : dpp_set s1 16 (dpp_rg s1 16 - 1) = s2 := by simp [s1, s2]
    rw [e3] at p3
    have ih := dpp_ex_gLoop P hP V W O cs
      (E ++ (dpp_sc (P (dpp_cl s1.Kc)) (s1.J + 1) c ++
        dpp_zp (P (dpp_cl s1.Kc)) (s1.J + 1 - c.length) (s1.L - c.length))) s2 hcs' rfl hX hD2
      hJ hL
    rw [dpp_code_cons]
    refine (hg_cstep (n := cs.length) (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg13, hC])
      (by rw [dpp_updS _ _ _ _ _ dpp_ok13]; exact p2.seq_norm p3) ih).cast ?_ ?_
    · rw [dpp_blk_eq _ _ _ _ hcL]
      simp only [s1, s2, dpp_obP, List.append_assoc, List.length_cons]
      congr 2
      rw [Nat.sub_sub, Nat.add_comm 1]
    · have h := Nat.add_one_mul cs.length (40 * V + 53)
      simp only [List.length_cons]
      omega

def dpp_G (P : ℕ → Bool → SatSym → List SatSym) : Cmd :=
  .seq (copyVia 2 4 11) (.seq (copyVia 6 13 11) (.seq (dpp_gLoop P) (drain 16)))

/-- The bound of `dpp_G`. -/
def dpp_BG (V : ℕ) : ℕ := V * (40 * V + 53) + 20 * V + 20

theorem dpp_ex_G (P : ℕ → Bool → SatSym → List SatSym) (hP : ∀ i, dpp_okP (P i)) (V : ℕ)
    (cs : List (List SatSym)) (O : Str) (E : List SatSym) (st : dpp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ st.L) (hM : st.M = cs.length) (hC2 : st.C2 = 0)
    (hX : st.X = 0) (hD2 : st.D2 = 0) (hJ : st.J ≤ V) (hL : st.L ≤ V) (hMV : st.M ≤ V)
    (hK : st.Kc ≤ V) (hW : (dpp_code cs).length ≤ V) :
    ExecLe (dpp_G P) (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_obP P st.L st.J st.Kc cs) {st with Kc := 0}))
      (dpp_BG V) := by
  have p1 : ExecLe (copyVia 2 4 11) (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O (dpp_code cs) E st)) (5 * (dpp_code cs).length + 4) :=
    ex_copyW _ _ (dpp_rg11 st)
  have p2 := dpp_copy (dpp_code cs) O (dpp_code cs) E st dpp_ok6 dpp_ok13 (by norm_num)
  simp only [dpp_rg13, dpp_rg6, dpp_set13, hC2, Nat.zero_add] at p2
  have p3 := dpp_ex_gLoop P hP V (dpp_code cs) O cs E {st with C2 := st.M} hcs hM hX hD2 hJ hL
  have p4 := dpp_drain (dpp_code cs) O [] (E ++ dpp_obP P st.L st.J st.Kc cs)
    {st with C2 := 0, Kc := st.Kc - cs.length} dpp_ok16
  have e : dpp_set {st with C2 := 0, Kc := st.Kc - cs.length} 16 0 = {st with Kc := 0} := by
    cases st; simp_all
  rw [e] at p4
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm p4))).cast rfl ?_
  have : cs.length * (40 * V + 53) ≤ V * (40 * V + 53) := Nat.mul_le_mul_right _ (hM ▸ hMV)
  simp only [dpp_rg16, dpp_BG]
  omega

end Pnp.Karp.DisjPaths
