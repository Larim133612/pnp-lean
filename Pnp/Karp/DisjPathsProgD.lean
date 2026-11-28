import Pnp.Karp.DisjPathsProgC

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 4: the row loops

* `dpp_tL`: for `j < L` the rows of `s_j`, `t_j` (`dpp_oTL`);
* `dpp_cL`: for `k < M` the rows of `c_k`, `c'_k` (`dpp_oCL`);
* `dpp_oL`: for every clause `k` and position `j < L` the three rows of `ob k j + δ`
  (`dpp_itO`).
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Closed form of a counter loop's output. -/
theorem dpp_ro_eq {r : ℕ} (h : dpp_ok r) (o : dpp_R → List SatSym) (nx : dpp_R → dpp_R)
    (F : ℕ → List SatSym) (g : dpp_R → ℕ) (I : dpp_R → Prop) (N : ℕ)
    (ho : ∀ st m, I st → g st + m + 1 = N → o (dpp_set st r m) = F (g st))
    (hg : ∀ st m, I st → g st + m + 1 = N → g (nx (dpp_set st r m)) = g st + 1)
    (hI : ∀ st m, I st → g st + m + 1 = N → I (nx (dpp_set st r m))) :
    ∀ n st, I st → g st + n = N → dpp_ro r o nx n st = (List.range' (g st) n).flatMap F
  | 0, st, _, _ => rfl
  | n + 1, st, hi, hn => by
    rw [dpp_ro, List.range'_succ, List.flatMap_cons, ho st n hi (by omega),
      dpp_ro_eq h o nx F g I N ho hg hI n _ (hI st n hi (by omega)) (by rw [hg st n hi (by omega)]; omega),
      hg st n hi (by omega)]

/-! ## The rows of the variable terminals -/

def dpp_tB : Cmd := .seq dpp_sR (.seq dpp_tR (.push 12 true))

def dpp_tL : Cmd := .loop (.pop 10 .brk dpp_tB dpp_tB)

/-- The printed rows of the variable terminals. -/
def dpp_oTL (L M : ℕ) (cs : List (List SatSym)) : List SatSym :=
  (List.range L).flatMap fun j => dpp_oS L M j (L - 1 - j) cs ++ dpp_oT L M j (L - 1 - j) cs

theorem dpp_ex_tL (V : ℕ) (cs : List (List SatSym)) (st : dpp_R) (hc : dpp_Ctx V cs st)
    (hJ : st.J = 0) (hD : st.D = st.L) (hMV : st.M + 2 ≤ V) (hV : 1 ≤ V) (O : Str)
    (E : List SatSym) :
    ExecLe dpp_tL (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oTL st.L st.M cs) {st with J := st.L, D := 0}))
      (V * (2 * dpp_BR V + 2) + 2) := by
  have hLV := hc.2.2.2.2.2.1
  set o : dpp_R → List SatSym := fun st =>
    dpp_oS st.L st.M st.J st.D cs ++ dpp_oT st.L st.M st.J st.D cs
  set nx : dpp_R → dpp_R := fun st => {st with J := st.J + 1}
  have p := dpp_repS dpp_ok10 o nx
    (fun n st' => dpp_Ctx V cs st' ∧ st'.J + n = st.L ∧ st'.L = st.L ∧ st'.M = st.M)
    (2 * dpp_BR V + 1) (dpp_code cs) O []
    (fun n st' ⟨h1, h2, h3, h3'⟩ h4 => by
      refine ⟨⟨h1, by simp [nx]; omega, by simp [nx, h3], by simp [nx, h3']⟩, by simp [nx],
        fun E' => ?_⟩
      have q1 := dpp_ex_sR V cs (dpp_set st' 10 n) h1 (by simp; omega) (by simp; omega) hV O E'
      have q2 := dpp_ex_tR V cs (dpp_set st' 10 n) h1 (by simp; omega) (by simp; omega)
        (by simp; omega) O (E' ++ dpp_oS st'.L st'.M st'.J n cs)
      have q3 := dpp_push (dpp_code cs) O [] (E' ++ dpp_oS st'.L st'.M st'.J n cs ++
        dpp_oT st'.L st'.M st'.J n cs) (dpp_set st' 10 n) dpp_ok12
      simp only [dpp_set10] at q1 q2 q3
      refine (q1.seq_norm (q2.seq_norm q3)).cast ?_ (by omega)
      simp [o, nx, List.append_assoc])
    st.L E st (by simp [hD]) ⟨hc, by omega, rfl, rfl⟩
  have e1 : dpp_ro 10 o nx st.L st = dpp_oTL st.L st.M cs := by
    rw [dpp_oTL, List.range_eq_range']
    have := dpp_ro_eq dpp_ok10 o nx
      (fun j => dpp_oS st.L st.M j (st.L - 1 - j) cs ++ dpp_oT st.L st.M j (st.L - 1 - j) cs)
      (fun st' => st'.J) (fun st' => st'.L = st.L ∧ st'.M = st.M) st.L
      (fun st' m ⟨a1, a2⟩ hm => by
        simp only [o, dpp_set10, a1, a2]
        rw [show st.L - 1 - st'.J = m by omega])
      (fun st' m _ _ => by simp [nx])
      (fun st' m ⟨a1, a2⟩ _ => by simp [nx, a1, a2]) st.L st ⟨rfl, rfl⟩ (by omega)
    rw [this, hJ]
  have e2 : ∀ n (st' : dpp_R), st'.D = n →
      dpp_rn 10 nx n st' = {st' with J := st'.J + n, D := 0} := by
    intro n
    induction n with
    | zero => intro st' h; cases st'; simp_all [dpp_rn]
    | succ n ih =>
      intro st' h
      rw [dpp_rn, ih _ (by simp [nx])]
      simp only [nx, dpp_set10]; congr 1; omega
  rw [e1, e2 st.L st hD, hJ, Nat.zero_add] at p
  refine p.cast rfl ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

/-! ## The rows of the clause terminals -/

def dpp_cB : Cmd := .seq dpp_cR (.seq dpp_cR (.push 9 true))

def dpp_cL : Cmd := .loop (.pop 8 .brk dpp_cB dpp_cB)

/-- The printed rows of the clause terminals. -/
def dpp_oCL (L M : ℕ) (cs : List (List SatSym)) : List SatSym :=
  (List.range M).flatMap fun k => dpp_oC L M k cs ++ dpp_oC L M k cs

theorem dpp_ex_cL (V : ℕ) (cs : List (List SatSym)) (st : dpp_R) (hc : dpp_Ctx V cs st)
    (hJ : st.J = 0) (hK : st.K = 0) (hC : st.C = st.M) (hMV : st.M + 2 ≤ V) (O : Str)
    (E : List SatSym) :
    ExecLe dpp_cL (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oCL st.L st.M cs) {st with K := st.M, C := 0}))
      (V * (2 * dpp_BR V + 2) + 2) := by
  set o : dpp_R → List SatSym := fun st => dpp_oC st.L st.M st.K cs ++ dpp_oC st.L st.M st.K cs
  set nx : dpp_R → dpp_R := fun st => {st with K := st.K + 1}
  have p := dpp_repS dpp_ok8 o nx
    (fun n st' => dpp_Ctx V cs st' ∧ st'.K + n = st.M ∧ st'.M = st.M ∧ st'.J = 0)
    (2 * dpp_BR V + 1) (dpp_code cs) O []
    (fun n st' ⟨h1, h2, h3, h4⟩ h5 => by
      refine ⟨⟨h1, by simp [nx]; omega, by simp [nx, h3], by simp [nx, h4]⟩, by simp [nx],
        fun E' => ?_⟩
      have q1 := dpp_ex_cR V cs (dpp_set st' 8 n) h1 (by simp [h4]) (by simp; omega) O E'
      have q2 := dpp_ex_cR V cs (dpp_set st' 8 n) h1 (by simp [h4]) (by simp; omega) O
        (E' ++ dpp_oC st'.L st'.M st'.K cs)
      have q3 := dpp_push (dpp_code cs) O [] (E' ++ dpp_oC st'.L st'.M st'.K cs ++
        dpp_oC st'.L st'.M st'.K cs) (dpp_set st' 8 n) dpp_ok9
      simp only [dpp_set8] at q1 q2 q3
      refine (q1.seq_norm (q2.seq_norm q3)).cast ?_ (by omega)
      simp [o, nx, List.append_assoc])
    st.M E st (by simp [hC]) ⟨hc, by omega, rfl, hJ⟩
  have e1 : dpp_ro 8 o nx st.M st = dpp_oCL st.L st.M cs := by
    rw [dpp_oCL, List.range_eq_range']
    have := dpp_ro_eq dpp_ok8 o nx
      (fun k => dpp_oC st.L st.M k cs ++ dpp_oC st.L st.M k cs)
      (fun st' => st'.K) (fun st' => st'.L = st.L ∧ st'.M = st.M) st.M
      (fun st' m ⟨a1, a2⟩ hm => by simp only [o, dpp_set8, a1, a2])
      (fun st' m _ _ => by simp [nx])
      (fun st' m ⟨a1, a2⟩ _ => by simp [nx, a1, a2]) st.M st ⟨rfl, rfl⟩ (by omega)
    rw [this, hK]
  have e2 : ∀ n (st' : dpp_R), st'.C = n →
      dpp_rn 8 nx n st' = {st' with K := st'.K + n, C := 0} := by
    intro n
    induction n with
    | zero => intro st' h; cases st'; simp_all [dpp_rn]
    | succ n ih =>
      intro st' h
      rw [dpp_rn, ih _ (by simp [nx])]
      simp only [nx, dpp_set8]; congr 1; omega
  rw [e1, e2 st.M st hC, hK, Nat.zero_add] at p
  refine p.cast rfl ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

/-! ## The rows of the occurrence vertices -/

def dpp_pB (a : SatSym) : Cmd :=
  .seq (dpp_oR a 0) (.seq (dpp_oR a 1) (.seq (dpp_oR a 2) (.push 12 true)))

/-- The printed rows of position `j` (symbol `s`). -/
def dpp_oP (L : ℕ) (s : SatSym) (j D k C : ℕ) (cs : List (List SatSym)) : List SatSym :=
  dpp_oO L s 0 j D k C cs ++ dpp_oO L s 1 j D k C cs ++ dpp_oO L s 2 j D k C cs

theorem dpp_ex_pB (V : ℕ) (cs : List (List SatSym)) (a : SatSym) (st : dpp_R)
    (hc : dpp_Ctx V cs st) (hJ : st.J ≤ V) (hD : st.D ≤ V) (hK : st.K + 2 ≤ V) (hC : st.C ≤ V)
    (O : Str) (E : List SatSym) :
    ExecLe (dpp_pB a) (dpp_S (dpp_code cs) O [] E st)
      (.norm (dpp_S (dpp_code cs) O [] (E ++ dpp_oP st.L a st.J st.D st.K st.C cs)
        {st with J := st.J + 1})) (3 * dpp_BR V + 1) := by
  have q1 := dpp_ex_oR V cs a 0 st hc hJ hD hK hC O E
  have q2 := dpp_ex_oR V cs a 1 st hc hJ hD hK hC O
    (E ++ dpp_oO st.L a 0 st.J st.D st.K st.C cs)
  have q3 := dpp_ex_oR V cs a 2 st hc hJ hD hK hC O
    (E ++ dpp_oO st.L a 0 st.J st.D st.K st.C cs ++ dpp_oO st.L a 1 st.J st.D st.K st.C cs)
  have q4 := dpp_push (dpp_code cs) O [] (E ++ dpp_oO st.L a 0 st.J st.D st.K st.C cs ++
    dpp_oO st.L a 1 st.J st.D st.K st.C cs ++ dpp_oO st.L a 2 st.J st.D st.K st.C cs) st dpp_ok12
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).cast ?_ (by omega)
  simp [dpp_oP, List.append_assoc]

def dpp_fO : SatSym → Cmd
  | sep => .brk
  | a => .seq (hg_dec 10) (dpp_pB a)

def dpp_padO : Cmd := .loop (.pop 10 .brk (dpp_pB zero) (dpp_pB zero))

def dpp_oB : Cmd :=
  .seq (copyVia 5 10 11) (.seq (.loop (disp 3 dpp_fO)) (.seq dpp_padO (.seq (drain 12)
    (.push 9 true))))

/-- The printed rows of one clause `c` (index `k`, `C` clauses after it). -/
def dpp_oCl (L k C : ℕ) (c : List SatSym) (cs : List (List SatSym)) : List SatSym :=
  (List.range L).flatMap fun j => dpp_oP L (c.getD j zero) j (L - 1 - j) k C cs

/-- The bound of one clause. -/
def dpp_BO (V : ℕ) : ℕ := V * (3 * dpp_BR V + 5) + 10 * V + 20

theorem dpp_outO (cs : List (List SatSym)) : ∀ (c : List SatSym) (st : dpp_R),
    st.J + st.D = st.L → c.length ≤ st.D →
    dpp_out (fun a st => dpp_oP st.L a st.J (st.D - 1) st.K st.C cs)
      (fun _ st => {st with J := st.J + 1, D := st.D - 1}) st c =
      (List.range' st.J c.length).flatMap
        (fun j => dpp_oP st.L (c.getD (j - st.J) zero) j (st.L - 1 - j) st.K st.C cs) ∧
    dpp_nx (fun _ st => {st with J := st.J + 1, D := st.D - 1}) st c =
      {st with J := st.J + c.length, D := st.D - c.length}
  | [], st, _, _ => by simp [dpp_out, dpp_nx]
  | a :: c, st, h, hc => by
    simp only [List.length_cons] at hc
    obtain ⟨h1, h2⟩ := dpp_outO cs c {st with J := st.J + 1, D := st.D - 1} (by simp; omega)
      (by simp; omega)
    refine ⟨?_, ?_⟩
    · rw [dpp_out, h1, List.length_cons, List.range'_succ, List.flatMap_cons]
      simp only [Nat.sub_self, List.getD_cons_zero]
      congr 1
      · congr 1; omega
      · refine List.flatMap_congr fun j hj => ?_
        rw [List.mem_range'_1] at hj
        rw [show j - st.J = (j - (st.J + 1)) + 1 by omega, List.getD_cons_succ]
    · rw [dpp_nx, h2]; simp only [List.length_cons]; congr 1 <;> omega

theorem dpp_rn10 (nx : dpp_R → dpp_R) (hnx : nx = fun st => {st with J := st.J + 1}) :
    ∀ n (st' : dpp_R), st'.D = n → dpp_rn 10 nx n st' = {st' with J := st'.J + n, D := 0} := by
  intro n
  induction n with
  | zero => intro st' h; cases st'; simp_all [dpp_rn]
  | succ n ih =>
    intro st' h
    rw [dpp_rn, ih _ (by simp [hnx])]
    simp only [hnx, dpp_set10]; congr 1; omega

theorem dpp_ex_oB (V : ℕ) (cs : List (List SatSym)) (c rest E : List SatSym) (hc : sep ∉ c)
    (st : dpp_R) (hx : dpp_Ctx V cs st) (hcL : c.length ≤ st.L) (hJ : st.J = 0) (hD : st.D = 0)
    (hK : st.K + 2 ≤ V) (hC : st.C ≤ V) :
    ExecLe dpp_oB (dpp_S (dpp_code cs) ((c ++ sep :: rest).flatMap ic) [] E st)
      (.norm (dpp_S (dpp_code cs) (rest.flatMap ic) []
        (E ++ dpp_oCl st.L st.K st.C c cs) {st with K := st.K + 1})) (dpp_BO V) := by
  have hLV := hx.2.2.2.2.2.1
  set W := dpp_code cs
  set O := (c ++ sep :: rest).flatMap ic
  have p1 := dpp_copy W O [] E st dpp_ok5 dpp_ok10 (by norm_num)
  simp only [dpp_rg10, dpp_rg5, dpp_set10, hD, Nat.zero_add] at p1
  set s1 : dpp_R := {st with D := st.L}
  set oS : SatSym → dpp_R → List SatSym := fun a st => dpp_oP st.L a st.J (st.D - 1) st.K st.C cs
  set nS : SatSym → dpp_R → dpp_R := fun _ st => {st with J := st.J + 1, D := st.D - 1}
  have p2 := dpp_scan3 dpp_fO rfl oS nS
    (fun n st' => dpp_Ctx V cs st' ∧ st'.J + st'.D = st'.L ∧ n ≤ st'.D ∧ st'.L = st.L ∧
      st'.K = st.K ∧ st'.C = st.C) (3 * dpp_BR V + 3) W []
    (fun a ha n st' ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, by simp [nS]; omega, by simp [nS]; omega, h4, h5, h6⟩, fun O' E' => ?_⟩
      have q1 := dpp_dec W O' [] E' st' dpp_ok10
      have q2 := dpp_ex_pB V cs a (dpp_set st' 10 (dpp_rg st' 10 - 1)) h1 (by simp; omega)
        (by simp; omega) (by simp; omega) (by simp; omega) O' E'
      have q := q1.seq_norm q2
      cases a with
      | sep => exact absurd rfl ha
      | zero => exact q.cast (by simp [oS, nS, W]) (by omega)
      | pos => exact q.cast (by simp [oS, nS, W]) (by omega)
      | neg => exact q.cast (by simp [oS, nS, W]) (by omega))
    c hc rest E s1 ⟨hx, by simp [s1, hJ], by simp [s1]; omega, rfl, rfl, rfl⟩
  obtain ⟨o1, o2⟩ := dpp_outO cs c s1 (by simp [s1, hJ]) (by simp [s1]; omega)
  rw [o1, o2] at p2
  simp only [s1, hJ, Nat.zero_add] at p2
  simp only [s1, hJ] at p1
  set s2 : dpp_R := {st with J := c.length, D := st.L - c.length}
  set oP : dpp_R → List SatSym := fun st => dpp_oP st.L zero st.J st.D st.K st.C cs
  set nP : dpp_R → dpp_R := fun st => {st with J := st.J + 1}
  set E2 := E ++ (List.range' 0 c.length).flatMap
    (fun j => dpp_oP st.L (c.getD (j - 0) zero) j (st.L - 1 - j) st.K st.C cs)
  have p3 := dpp_repS dpp_ok10 oP nP
    (fun n st' => dpp_Ctx V cs st' ∧ st'.J + n = st.L ∧ st'.L = st.L ∧ st'.K = st.K ∧
      st'.C = st.C) (3 * dpp_BR V + 1) W (rest.flatMap ic) []
    (fun n st' ⟨h1, h2, h4, h5, h6⟩ h3 => by
      refine ⟨⟨h1, by simp [nP]; omega, by simp [nP, h4], by simp [nP, h5], by simp [nP, h6]⟩,
        by simp [nP], fun E' => ?_⟩
      exact (dpp_ex_pB V cs zero (dpp_set st' 10 n) h1 (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (rest.flatMap ic) E').cast (by simp [oP, nP, W]) le_rfl)
    (st.L - c.length) E2 s2 (by simp [s2]) ⟨hx, by simp [s2]; omega, rfl, rfl, rfl⟩
  have e3 : dpp_ro 10 oP nP (st.L - c.length) s2 = (List.range' c.length (st.L - c.length)).flatMap
      (fun j => dpp_oP st.L zero j (st.L - 1 - j) st.K st.C cs) := by
    have := dpp_ro_eq dpp_ok10 oP nP (fun j => dpp_oP st.L zero j (st.L - 1 - j) st.K st.C cs)
      (fun st' => st'.J) (fun st' => st'.L = st.L ∧ st'.K = st.K ∧ st'.C = st.C) st.L
      (fun st' m ⟨a1, a2, a3⟩ hm => by
        simp only [oP, dpp_set10, a1, a2, a3]
        rw [show st.L - 1 - st'.J = m by omega])
      (fun st' m _ _ => by simp [nP])
      (fun st' m ⟨a1, a2, a3⟩ _ => by simp [nP, a1, a2, a3]) (st.L - c.length) s2 ⟨rfl, rfl, rfl⟩
      (by simp [s2]; omega)
    rw [this]
  rw [e3, dpp_rn10 nP rfl _ s2 rfl] at p3
  set E3 := E2 ++ (List.range' c.length (st.L - c.length)).flatMap
      (fun j => dpp_oP st.L zero j (st.L - 1 - j) st.K st.C cs)
  set s3 : dpp_R := {s2 with J := s2.J + (st.L - c.length), D := 0}
  have p4 := dpp_drain W (rest.flatMap ic) [] E3 s3 dpp_ok12
  have p5 := dpp_push W (rest.flatMap ic) [] E3 (dpp_set s3 12 0) dpp_ok9
  have e5 : dpp_set (dpp_set s3 12 0) 9 (dpp_rg (dpp_set s3 12 0) 9 + 1) =
      {st with K := st.K + 1} := by
    simp only [s3, s2, dpp_set12, dpp_set9, dpp_rg9]; cases st; simp_all
  rw [e5] at p5
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5)))).cast ?_ ?_
  · congr 2
    simp only [E3, E2, List.append_assoc, dpp_oCl]
    congr 1
    have hsplit : List.range' 0 st.L =
        List.range' 0 c.length ++ List.range' (0 + c.length) (st.L - c.length) := by
      rw [List.range'_append_1, show c.length + (st.L - c.length) = st.L by omega]
    rw [List.range_eq_range', hsplit, List.flatMap_append, Nat.zero_add]
    congr 1
    refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range'_1] at hj
    rw [List.getD_eq_default _ _ (by omega)]
  · simp only [dpp_rg5, dpp_rg12, dpp_rg9, s3, s2, dpp_set12, dpp_BO]
    rw [show 3 * dpp_BR V + 3 + 2 = 3 * dpp_BR V + 5 by omega]
    generalize 3 * dpp_BR V = B
    have hm2 : (st.L - c.length) * (B + 1 + 1) ≤ (st.L - c.length) * (B + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm3 : st.L * (B + 5) ≤ V * (B + 5) := Nat.mul_le_mul_right _ hLV
    have hm4 : c.length * (B + 5) + (st.L - c.length) * (B + 5) = st.L * (B + 5) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

def dpp_oL : Cmd := .loop (.pop 8 .brk dpp_oB dpp_oB)

/-- The printed rows of the clauses `r` (from index `k`). -/
def dpp_itO (L : ℕ) (cs : List (List SatSym)) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | k, c :: r => dpp_oCl L k r.length c cs ++ dpp_itO L cs (k + 1) r

theorem dpp_ex_oL (V : ℕ) (cs : List (List SatSym)) : ∀ (r : List (List SatSym))
    (E : List SatSym) (st : dpp_R), (∀ c ∈ r, sep ∉ c ∧ c.length ≤ st.L) → st.C = r.length →
    dpp_Ctx V cs st → st.J = 0 → st.D = 0 → st.K + r.length + 2 ≤ V →
    ExecLe dpp_oL (dpp_S (dpp_code cs) (dpp_code r) [] E st)
      (.norm (dpp_S (dpp_code cs) [] [] (E ++ dpp_itO st.L cs st.K r)
        {st with C := 0, K := st.K + r.length}))
      (r.length * (dpp_BO V + 1) + 2)
  | [], E, st, _, hC, _, _, _, _ => by
    refine (hg_cend (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg8, hC]; rfl)).cast ?_
      (by simp)
    have e : ({st with C := 0, K := st.K + ([] : List (List SatSym)).length} : dpp_R) = st := by
      cases st; simp_all
    rw [e]; simp [dpp_itO, dpp_code]
  | c :: r, E, st, hr, hC, hx, hJ, hD, hK => by
    obtain ⟨hc, hcL⟩ := hr c (by simp)
    have hr' : ∀ c ∈ r, sep ∉ c ∧ c.length ≤ st.L := fun c' h => hr c' (by simp [h])
    simp only [List.length_cons] at hC hK
    have p1 := dpp_ex_oB V cs c (r.flatMap (· ++ [sep])) E hc {st with C := r.length} hx hcL hJ hD
      (by simp; omega) (by simp; omega)
    have ih := dpp_ex_oL V cs r (E ++ dpp_oCl st.L st.K r.length c cs)
      {st with C := r.length, K := st.K + 1} hr' rfl hx hJ hD (by simp; omega)
    rw [dpp_code_cons]
    refine (hg_cstep (n := r.length) (by rw [dpp_Sreg _ _ _ _ _ (by norm_num), dpp_rg8, hC])
      (by rw [dpp_updS _ _ _ _ _ dpp_ok8]; exact p1) ih).cast ?_ ?_
    · simp only [dpp_itO, List.append_assoc, List.length_cons]
      congr 3; omega
    · have h := Nat.add_one_mul r.length (dpp_BO V + 1)
      simp only [List.length_cons]
      omega

end Pnp.Karp.DisjPaths
