import Pnp.Karp.TwoFlowVerA

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP: the vertex checks and the vertex loop

* `tcv_leL`, `tcv_chk`: the check at one vertex for one commodity, on the unary in-count `I`,
  out-count `O` and requirement `R`: at the sink `|R| + |O| ≤ |I|`, at the source nothing,
  elsewhere `|O| = |I|` (`tcv_chkP`);
* `tcv_vL`: the vertex loop.  For the vertex `v` (mask `E = false^v ++ [true]`) it runs the row
  loop over all `n` rows (`Pnp/Karp/TwoFlowVerA.lean`), so that `I1` counts the set bits of
  column `v` and `O1` those of row `v` of the first matrix (`I2`, `O2`: the second), then pops
  the markers and checks both commodities.  `tcv_ex_vL`: from the canonical state `tcv_cs`.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.GraphPart Classical

/-! ## Comparing counters -/

def tcv_leB (i : ℕ) : Cmd := .pop i (.halt false) .skip .skip

/-- Pop `o` and `i` in lockstep; halt `false` if `i` runs out first. -/
def tcv_leL (i o : ℕ) : Cmd := .loop (.pop o .brk (tcv_leB i) (tcv_leB i))

theorem tcv_ex_leL {i o : ℕ} (hio : i ≠ o) : ∀ (b a : ℕ) (σ : ℕ → Str),
    σ o = List.replicate b true → σ i = List.replicate a true →
    ExecLe (tcv_leL i o) σ
      (if b ≤ a then .norm (update (update σ o []) i (List.replicate (a - b) true))
        else .halt false) (3 * b + 2)
  | 0, a, σ, ho, hi => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using ho) (ExecLe.brk _))).cast ?_
      (by omega)
    rw [if_pos (Nat.zero_le _)]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | b + 1, 0, σ, ho, hi => by
    refine (ExecLe.loop_halt (ExecLe.pop_same (b := true) (s := List.replicate b true)
      (by simpa [List.replicate_succ] using ho) (ExecLe.pop_nil (by
        rw [update_of_ne hio]; simpa using hi) (ExecLe.halt false _)))).cast ?_ (by omega)
    rw [if_neg (by omega)]
  | b + 1, a + 1, σ, ho, hi => by
    have hb : ExecLe (.pop o .brk (tcv_leB i) (tcv_leB i)) σ
        (.norm (update (update σ o (List.replicate b true)) i (List.replicate a true))) 3 :=
      ExecLe.pop_same (b := true) (s := List.replicate b true)
        (by simpa [List.replicate_succ] using ho)
        (ExecLe.pop_same (b := true) (s := List.replicate a true)
          (by rw [update_of_ne hio]; simpa [List.replicate_succ] using hi) (ExecLe.skip _))
    have ih := tcv_ex_leL hio b a (update (update σ o (List.replicate b true)) i
      (List.replicate a true)) (by rw [update_of_ne (Ne.symm hio), update_self])
      (by rw [update_self])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
    split_ifs
    · congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
    · rfl

/-- The check at one vertex (flags: sink `isT`, source `isS`). -/
def tcv_chk (isT isS : Bool) (i o r : ℕ) : Cmd :=
  if isT then .seq (copyVia r o 1) (.seq (tcv_leL i o) (drain i))
  else if isS then .seq (drain i) (drain o) else eqLen o i false

/-- What `tcv_chk` checks, for the counts `a` (in), `b` (out) and the requirement `c`. -/
def tcv_chkP (isT isS : Bool) (a b c : ℕ) : Prop :=
  if isT = true then c + b ≤ a else if isS = true then True else b = a

theorem tcv_ex_chk (isT isS : Bool) {i o r : ℕ} (hio : i ≠ o) (hir : i ≠ r) (hor : o ≠ r)
    (hi1 : i ≠ 1) (ho1 : o ≠ 1) (hr1 : r ≠ 1) (a b c : ℕ) (σ : ℕ → Str) (h1 : σ 1 = [])
    (hi : σ i = List.replicate a true) (ho : σ o = List.replicate b true)
    (hr : σ r = List.replicate c true) :
    ExecLe (tcv_chk isT isS i o r) σ
      (if tcv_chkP isT isS a b c then .norm (update (update σ i []) o []) else .halt false)
      (8 * c + 3 * b + 2 * a + 20) := by
  unfold tcv_chk tcv_chkP
  cases isT
  · cases isS
    · simp only [Bool.false_eq_true, if_false]
      have he := exec_eqLen (Ne.symm hio) false _ _ σ ho hi
      by_cases hab : b = a
      · rw [if_pos hab]
        refine (ExecLe.of (he.1 (by simp [hab]))).cast ?_ (by simp; omega)
        rw [update_comm (Ne.symm hio)]
      · rw [if_neg hab]
        exact (he.2 (by simpa using hab)).cast rfl (by simp; omega)
    · simp only [Bool.false_eq_true, if_false, if_true, if_pos trivial]
      have h1 := exec_drain i _ σ hi
      have h2 := exec_drain o _ (update σ i []) (by rw [update_of_ne (Ne.symm hio), ho])
      exact (ExecLe.of (Exec.seq_norm h1 h2)).cast rfl (by simp; omega)
  · simp only [if_true]
    have h1 := exec_copyVia (a := r) (b := o) (t := 1) (Ne.symm hor) hr1 ho1 σ h1
    rw [hr, ho, ← List.replicate_add] at h1
    have h2 := tcv_ex_leL hio (c + b) a (update σ o (List.replicate (c + b) true))
      (by rw [update_self]) (by rw [update_of_ne hio, hi])
    by_cases hle : c + b ≤ a
    · rw [if_pos hle] at h2
      have h3 := exec_drain i _ (update (update (update σ o (List.replicate (c + b) true)) o [])
        i (List.replicate (a - (c + b)) true)) rfl
      rw [if_pos hle]
      refine ((ExecLe.of h1).seq_norm (h2.seq_norm (ExecLe.of h3))).cast ?_ (by simp; omega)
      congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
    · rw [if_neg hle] at h2
      rw [if_neg hle]
      exact ((ExecLe.of h1).seq_norm (ExecLe.seq_halt h2)).cast rfl (by simp; omega)

/-- Pop the sink marker `t`, the source marker `s`, and check. -/
def tcv_ck (t s i o r : ℕ) : Cmd :=
  tcv_popT t fun isT => tcv_popT s fun isS => tcv_chk isT isS i o r

theorem tcv_ex_ck1 (s : TS) (a b c : ℕ) (hI : s.I1 = List.replicate a true)
    (hO : s.O1 = List.replicate b true) (hR : s.R1 = List.replicate c true) :
    ExecLe (tcv_ck 5 4 20 21 8) s.st
      (if tcv_chkP (!s.T1.headD true) (!s.S1.headD true) a b c then
        .norm { s with T1 := s.T1.tail, S1 := s.S1.tail, I1 := [], O1 := [] }.st
        else .halt false) (8 * c + 3 * b + 2 * a + 22) := by
  unfold tcv_ck
  refine tcv_ex_popT ?_
  simp only [tcv_s5, tcv_u5]
  refine tcv_ex_popT ?_
  simp only [tcv_s4, tcv_u4]
  refine (tcv_ex_chk _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) a b c _ rfl (by simpa using hI) (by simpa using hO) (by simpa using hR)).cast ?_
    le_rfl
  simp only [tcv_u20, tcv_u21]

theorem tcv_ex_ck2 (s : TS) (a b c : ℕ) (hI : s.I2 = List.replicate a true)
    (hO : s.O2 = List.replicate b true) (hR : s.R2 = List.replicate c true) :
    ExecLe (tcv_ck 7 6 22 23 9) s.st
      (if tcv_chkP (!s.T2.headD true) (!s.S2.headD true) a b c then
        .norm { s with T2 := s.T2.tail, S2 := s.S2.tail, I2 := [], O2 := [] }.st
        else .halt false) (8 * c + 3 * b + 2 * a + 22) := by
  unfold tcv_ck
  refine tcv_ex_popT ?_
  simp only [tcv_s7, tcv_u7]
  refine tcv_ex_popT ?_
  simp only [tcv_s6, tcv_u6]
  refine (tcv_ex_chk _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) a b c _ rfl (by simpa using hI) (by simpa using hO) (by simpa using hR)).cast ?_
    le_rfl
  simp only [tcv_u22, tcv_u23]


/-! ## The vertex loop -/

/-- The data of an instance: certificate `y`, arc bits `A`, `n` vertices, terminals,
requirements. -/
structure TI where
  (y A : Str)
  (n s1 t1 s2 t2 r1 r2 : ℕ)

/-- The marker of the terminal `t` after `v` pops. -/
def tcv_mk (t v : ℕ) : Str := (List.replicate t true ++ [false]).drop v

/-- The vertex mask of `v`. -/
def tcv_E (v : ℕ) : Str := List.replicate v false ++ [true]

/-- The canonical state before vertex `v`, with `k` vertices left. -/
def tcv_cs (p : TI) (v k : ℕ) : TS :=
  ⟨p.y, [], [], tcv_mk p.s1 v, tcv_mk p.t1 v, tcv_mk p.s2 v, tcv_mk p.t2 v,
    List.replicate p.r1 true, List.replicate p.r2 true, List.replicate p.n true, p.A, [], [],
    List.replicate k true, tcv_E v, [], [], [], [], [], [], [], []⟩

/-- The in-count of commodity `c + 1` at the mask `E`. -/
def tcv_inC (y E : Str) (n c : ℕ) : ℕ :=
  ∑ u ∈ Finset.range n, tcv_cn (fun x => E.getD x false && (y.drop (2 * n * u)).getD (2 * x + c) false) n

/-- The out-count of commodity `c + 1` at the mask `E`. -/
def tcv_outC (y E : Str) (n c : ℕ) : ℕ :=
  ∑ u ∈ Finset.range n, tcv_cn (fun x => E.getD u false && (y.drop (2 * n * u)).getD (2 * x + c) false) n

theorem tcv_sum_cn_le (n : ℕ) (f : ℕ → ℕ → Bool) :
    ∑ u ∈ Finset.range n, tcv_cn (f u) n ≤ n * n := by
  calc ∑ u ∈ Finset.range n, tcv_cn (f u) n ≤ ∑ u ∈ Finset.range n, n :=
        Finset.sum_le_sum fun u _ => tcv_cn_le _ _
    _ = n * n := by simp

theorem tcv_inC_le (y E : Str) (n c : ℕ) : tcv_inC y E n c ≤ n * n := tcv_sum_cn_le n _

theorem tcv_outC_le (y E : Str) (n c : ℕ) : tcv_outC y E n c ≤ n * n := tcv_sum_cn_le n _

/-- The checks of both commodities at the vertex `v`. -/
def tcv_vok (p : TI) (v : ℕ) : Prop :=
  tcv_chkP (!(tcv_mk p.t1 v).headD true) (!(tcv_mk p.s1 v).headD true)
    (tcv_inC p.y (tcv_E v) p.n 0) (tcv_outC p.y (tcv_E v) p.n 0) p.r1 ∧
  tcv_chkP (!(tcv_mk p.t2 v).headD true) (!(tcv_mk p.s2 v).headD true)
    (tcv_inC p.y (tcv_E v) p.n 1) (tcv_outC p.y (tcv_E v) p.n 1) p.r2

def tcv_vB : Cmd :=
  .seq (copyVia 0 18 1) (.seq (copyVia 11 19 1) (.seq (copyVia 15 16 1) (.seq (copyVia 10 13 1)
    (.seq tcv_rowL (.seq (drain 18) (.seq (drain 19) (.seq (drain 16)
      (.seq (tcv_ck 5 4 20 21 8) (.seq (tcv_ck 7 6 22 23 9) (.push 15 false))))))))))

def tcv_vL : Cmd := .loop (.pop 14 .brk tcv_vB tcv_vB)

/-- The cost of one vertex. -/
def tcv_Cv (p : TI) : ℕ :=
  7 * p.y.length + 7 * p.A.length + 60 * p.n * p.n + 60 * p.n + 8 * p.r1 + 8 * p.r2 + 100

theorem tcv_E_length (v : ℕ) : (tcv_E v).length = v + 1 := by simp [tcv_E]

theorem tcv_ex_cv0 {a b : ℕ} (hab : a ≠ b) (ha : a ≠ 1) (hb : b ≠ 1) (s : TS) (l : Str)
    (hl : s.st a = l) (h0 : s.st b = []) :
    ExecLe (copyVia a b 1) s.st (.norm (update s.st b l)) (5 * l.length + 4) := by
  have := tcv_ex_cv hab ha hb s; rwa [hl, h0, List.append_nil] at this

theorem tcv_mk_tail (t v : ℕ) : (tcv_mk t v).tail = tcv_mk t (v + 1) := by
  simp [tcv_mk, List.tail_drop]

theorem tcv_E_succ (v : ℕ) : false :: tcv_E v = tcv_E (v + 1) := by
  simp [tcv_E, List.replicate_succ]

theorem tcv_ex_vB (p : TI) (v k : ℕ) (hv : v < p.n) :
    ExecLe tcv_vB (tcv_cs p v k).st
      (if ¬ tcv_rbad p.y p.A p.n p.n ∧ tcv_vok p v then .norm (tcv_cs p (v + 1) k).st
        else .halt false) (tcv_Cv p) := by
  set n := p.n with hn
  have c1 := tcv_ex_cv0 (a := 0) (b := 18) (by decide) (by decide) (by decide) (tcv_cs p v k)
    p.y rfl rfl
  rw [tcv_u18] at c1
  have c2 := tcv_ex_cv0 (a := 11) (b := 19) (by decide) (by decide) (by decide)
    { tcv_cs p v k with Yc := p.y } p.A rfl rfl
  rw [tcv_u19] at c2
  have c3 := tcv_ex_cv0 (a := 15) (b := 16) (by decide) (by decide) (by decide)
    { tcv_cs p v k with Yc := p.y, Ac := p.A } (tcv_E v) rfl rfl
  rw [tcv_u16] at c3
  have c4 := tcv_ex_cv0 (a := 10) (b := 13) (by decide) (by decide) (by decide)
    { tcv_cs p v k with Yc := p.y, Ac := p.A, Eb := tcv_E v } (List.replicate n true) rfl rfl
  rw [tcv_u13] at c4
  set s1 : TS :=
    { tcv_cs p v k with Yc := p.y, Ac := p.A, Eb := tcv_E v, Nr := List.replicate n true }
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c s1.st r T →
      ExecLe (.seq (copyVia 0 18 1) (.seq (copyVia 11 19 1) (.seq (copyVia 15 16 1)
        (.seq (copyVia 10 13 1) c)))) (tcv_cs p v k).st r
        (5 * p.y.length + 4 + (5 * p.A.length + 4 + (5 * (tcv_E v).length + 4 +
          (5 * (List.replicate n true).length + 4 + T)))) :=
    fun c r T h => c1.seq_norm (c2.seq_norm (c3.seq_norm (c4.seq_norm h)))
  have hr := tcv_ex_rowL n n s1 rfl rfl rfl (by simp [s1])
  have hE : s1.E.length = v + 1 := tcv_E_length v
  have hEl : (tcv_E v).length = v + 1 := tcv_E_length v
  have hnv : n * (v + 1) ≤ n * n := Nat.mul_le_mul_left _ hv
  have hc0 : n * (16 * n + 7 * (v + 1) + 14) ≤ 23 * (n * n) + 14 * n := by nlinarith
  by_cases hrb : tcv_rbad s1.Yc s1.Ac n n
  · rw [if_pos hrb] at hr
    refine (hpre _ _ _ (ExecLe.seq_halt hr)).cast ?_ ?_
    · rw [if_neg (fun h => h.1 hrb)]
    · rw [hE] at *; simp only [hEl, List.length_replicate]; unfold tcv_Cv
      rw [← hn]; nlinarith
  · rw [if_neg hrb] at hr
    set s2 := tcv_rowR n n s1
    have d1 := tcv_ex_dr 18 s2
    rw [tcv_u18] at d1
    have d2 := tcv_ex_dr 19 { s2 with Yc := [] }
    rw [tcv_u19] at d2
    have d3 := tcv_ex_dr 16 { s2 with Yc := [], Ac := [] }
    rw [tcv_u16] at d3
    set s3 : TS := { s2 with Yc := [], Ac := [], Eb := [] }
    set a1 := tcv_inC p.y (tcv_E v) n 0
    set b1 := tcv_outC p.y (tcv_E v) n 0
    set a2 := tcv_inC p.y (tcv_E v) n 1
    set b2 := tcv_outC p.y (tcv_E v) n 1
    have k1 : ExecLe (tcv_ck 5 4 20 21 8) s3.st
        (if tcv_chkP (!(tcv_mk p.t1 v).headD true) (!(tcv_mk p.s1 v).headD true) a1 b1 p.r1 then
          .norm { s3 with
                  T1 := (tcv_mk p.t1 v).tail, S1 := (tcv_mk p.s1 v).tail, I1 := [], O1 := [] }.st
          else .halt false) (8 * p.r1 + 3 * b1 + 2 * a1 + 22) :=
      tcv_ex_ck1 s3 a1 b1 p.r1 (by simp [s3, s2, s1, tcv_rowR, a1, tcv_inC, tcv_cs])
        (by simp [s3, s2, s1, tcv_rowR, b1, tcv_outC, tcv_cs]) rfl
    set s4 : TS := { s3 with
      T1 := (tcv_mk p.t1 v).tail, S1 := (tcv_mk p.s1 v).tail, I1 := [], O1 := [] }
    have k2 : ExecLe (tcv_ck 7 6 22 23 9) s4.st
        (if tcv_chkP (!(tcv_mk p.t2 v).headD true) (!(tcv_mk p.s2 v).headD true) a2 b2 p.r2 then
          .norm { s4 with
                  T2 := (tcv_mk p.t2 v).tail, S2 := (tcv_mk p.s2 v).tail, I2 := [], O2 := [] }.st
          else .halt false) (8 * p.r2 + 3 * b2 + 2 * a2 + 22) :=
      tcv_ex_ck2 s4 a2 b2 p.r2 (by simp [s4, s3, s2, s1, tcv_rowR, a2, tcv_inC, tcv_cs])
        (by simp [s4, s3, s2, s1, tcv_rowR, b2, tcv_outC, tcv_cs]) rfl
    set s5 : TS := { s4 with
      T2 := (tcv_mk p.t2 v).tail, S2 := (tcv_mk p.s2 v).tail, I2 := [], O2 := [] }
    have hpu := ExecLe.push 15 false s5.st
    rw [tcv_u15] at hpu
    have e5 : { s5 with E := false :: s5.st 15 } = tcv_cs p (v + 1) k := by
      simp [s5, s4, s3, s2, s1, tcv_rowR, tcv_cs, tcv_mk_tail, tcv_E_succ]
    rw [e5] at hpu
    have hd1 : (s2.st 18).length ≤ p.y.length := by simp [s2, s1, tcv_rowR]
    have hd2 : ({ s2 with Yc := [] }.st 19).length ≤ p.A.length := by simp [s2, s1, tcv_rowR]
    have hd3 : ({ s2 with Yc := [], Ac := [] }.st 16).length ≤ v + 1 := by
      simp [s2, s1, tcv_rowR, tcv_E]
    have ha1 := tcv_inC_le p.y (tcv_E v) n 0
    have hb1 := tcv_outC_le p.y (tcv_E v) n 0
    have ha2 := tcv_inC_le p.y (tcv_E v) n 1
    have hb2 := tcv_outC_le p.y (tcv_E v) n 1
    have hcost : 5 * p.y.length + 4 + (5 * p.A.length + 4 + (5 * (tcv_E v).length + 4 +
        (5 * (List.replicate n true).length + 4 + (n * (16 * n + 7 * s1.E.length + 14) + 2 +
        (2 * (s2.st 18).length + 2 + (2 * ({ s2 with Yc := [] }.st 19).length + 2 +
        (2 * ({ s2 with Yc := [], Ac := [] }.st 16).length + 2 +
        (8 * p.r1 + 3 * b1 + 2 * a1 + 22 + (8 * p.r2 + 3 * b2 + 2 * a2 + 22 + 1))))))))) ≤
        tcv_Cv p := by
      rw [hE]; simp only [hEl, List.length_replicate]; unfold tcv_Cv; rw [← hn]; nlinarith
    have hmid := fun (c : Cmd) (r : Res) (T : ℕ) (h : ExecLe c s3.st r T) =>
      hpre _ _ _ (hr.seq_norm (d1.seq_norm (d2.seq_norm (d3.seq_norm h))))
    by_cases hk1 : tcv_chkP (!(tcv_mk p.t1 v).headD true) (!(tcv_mk p.s1 v).headD true) a1 b1 p.r1
    · rw [if_pos hk1] at k1
      by_cases hk2 : tcv_chkP (!(tcv_mk p.t2 v).headD true) (!(tcv_mk p.s2 v).headD true) a2 b2
          p.r2
      · rw [if_pos hk2] at k2
        refine (hmid _ _ _ (k1.seq_norm (k2.seq_norm hpu))).cast ?_ hcost
        rw [if_pos ⟨hrb, hk1, hk2⟩]
      · rw [if_neg hk2] at k2
        have := hmid _ _ _ (k1.seq_norm (ExecLe.seq_halt (d := .push 15 false) k2))
        refine this.cast ?_ ?_
        · rw [if_neg (fun h => hk2 h.2.2)]
        · linarith
    · rw [if_neg hk1] at k1
      have := hmid _ _ _ (ExecLe.seq_halt (d := (tcv_ck 7 6 22 23 9).seq (.push 15 false)) k1)
      refine this.cast ?_ ?_
      · rw [if_neg (fun h => hk1 h.2.1)]
      · linarith


theorem tcv_ex_vL (p : TI) : ∀ (k v : ℕ), v + k ≤ p.n →
    ExecLe tcv_vL (tcv_cs p v k).st
      (if (k = 0 ∨ ¬ tcv_rbad p.y p.A p.n p.n) ∧ ∀ j < k, tcv_vok p (v + j) then
        .norm (tcv_cs p (v + k) 0).st else .halt false)
      (k * (tcv_Cv p + 1) + 2)
  | 0, v, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [tcv_cs]) (ExecLe.brk _))).cast ?_
      (by omega)
    rw [if_pos ⟨Or.inl rfl, fun j hj => absurd hj (by omega)⟩, Nat.add_zero]
  | k + 1, v, h => by
    have hb := tcv_ex_vB p v k (by omega)
    have hp : ExecLe (.pop 14 .brk tcv_vB tcv_vB) (tcv_cs p v (k + 1)).st
        (if ¬ tcv_rbad p.y p.A p.n p.n ∧ tcv_vok p v then .norm (tcv_cs p (v + 1) k).st
          else .halt false) (tcv_Cv p + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true) (by simp [tcv_cs, List.replicate_succ])
        (by rw [tcv_u14]; exact hb)
    by_cases hc : ¬ tcv_rbad p.y p.A p.n p.n ∧ tcv_vok p v
    · rw [if_pos hc] at hp
      have ih := tcv_ex_vL p k (v + 1) (by omega)
      refine (ExecLe.loop_norm hp ih).cast ?_ (by rw [Nat.add_mul]; omega)
      have e : v + 1 + k = v + (k + 1) := by omega
      rw [e]
      have hiff : ((k = 0 ∨ ¬ tcv_rbad p.y p.A p.n p.n) ∧ ∀ j < k, tcv_vok p (v + 1 + j)) ↔
          ((k + 1 = 0 ∨ ¬ tcv_rbad p.y p.A p.n p.n) ∧ ∀ j < k + 1, tcv_vok p (v + j)) := by
        constructor
        · rintro ⟨-, h2⟩
          refine ⟨Or.inr hc.1, fun j hj => ?_⟩
          rcases j with _ | j
          · simpa using hc.2
          · have := h2 j (by omega); rwa [show v + 1 + j = v + (j + 1) by omega] at this
        · rintro ⟨-, h2⟩
          exact ⟨Or.inr hc.1, fun j hj => by
            have := h2 (j + 1) (by omega); rwa [show v + (j + 1) = v + 1 + j by omega] at this⟩
      by_cases hd : (k + 1 = 0 ∨ ¬ tcv_rbad p.y p.A p.n p.n) ∧ ∀ j < k + 1, tcv_vok p (v + j)
      · rw [if_pos (hiff.2 hd), if_pos hd]
      · rw [if_neg (fun h' => hd (hiff.1 h')), if_neg hd]
    · rw [if_neg hc] at hp
      refine (ExecLe.loop_halt hp).cast ?_ (by rw [Nat.add_mul]; omega)
      rw [if_neg]
      rintro ⟨h1, h2⟩
      refine hc ⟨?_, by simpa using h2 0 (by omega)⟩
      rcases h1 with h1 | h1
      · omega
      · exact h1

end Pnp.Karp.TwoFlow
