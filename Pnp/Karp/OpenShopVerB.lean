import Pnp.Karp.OpenShopVerA

/-!
# OPEN-SHOP SCHEDULING ∈ NP: the walk over the history

* `osv_ex_chk`: the disjointness test of the current task `[S, E)` (stacks `8`, `5`) and the
  task `[SU, EU)` read from the history (stacks `17`, `18`);
* `osv_ex_wb`: one step of the walk (read a task, advance the counters `AC`, `CC`, test it if
  it is of the same job or of the same processor);
* `osv_ex_wL`: the loop `osv_wL` computes `osv_walk` (`Pnp/Karp/OpenShopVerA.lean`).
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.JobSeq

/-! ## The disjointness test -/

/-- The second comparison `EU ≤ S` (halt `false` otherwise). -/
def osv_chk2 : Cmd := .seq (copyVia 8 19 10) (.seq (.push 21 true) (.seq (kv_cmpLoop 18 19 21)
  (.pop 21 (.halt false) .skip .skip)))

/-- The test `E ≤ SU ∨ EU ≤ S` (halt `false` otherwise); empties `SU`, `EU`. -/
def osv_chk : Cmd := .seq (copyVia 5 19 10) (.seq (.push 21 true) (.seq (kv_cmpLoop 19 17 21)
  (.pop 21 osv_chk2 (drain 18) (drain 18))))

theorem osv_ex_chk2 (s : osv_S) (hT : s.T = []) (hX1 : s.X1 = []) (hFL : s.FL = []) :
    ExecLe osv_chk2 s.st (osv_ok (kv_leF true s.EU s.S) {s with EU := []}.st)
      (5 * s.S.length + 5 * (s.EU.length + s.S.length) + 12) := by
  have h1 := hv_ex_copy (a := 8) (b := 19) (by decide) (by decide) (by decide) s.st (by simp [hT])
  simp only [osv_st8, osv_st19, osv_u19] at h1
  have h2 := ExecLe.push 21 true {s with X1 := s.S ++ s.X1}.st
  simp only [osv_st21, osv_u21] at h2
  have h3 := jsv_ex_cmp (a := 18) (b := 19) (f := 21) (by decide) (by decide) (by decide)
    s.EU s.S true {s with X1 := s.S ++ s.X1, FL := true :: s.FL}.st (by simp) (by simp [hX1])
    (by simp [hFL, CookLevin.fl])
  simp only [osv_u18, osv_u19, osv_u21] at h3
  have h4 : ExecLe (.pop 21 (.halt false) .skip .skip)
      {s with X1 := [], EU := [], FL := CookLevin.fl (kv_leF true s.EU s.S)}.st
      (osv_ok (kv_leF true s.EU s.S) {s with EU := []}.st) 2 := by
    cases hb : kv_leF true s.EU s.S
    · exact ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _)
    · refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      simp only [if_true, osv_u21]
      refine (ExecLe.skip _).cast ?_ le_rfl
      rw [osv_ok_true]; congr 1; cases s; simp_all
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
  omega

theorem osv_ex_chk (s : osv_S) (Nb : ℕ) (hT : s.T = []) (hX1 : s.X1 = []) (hFL : s.FL = [])
    (hS : s.S.length ≤ Nb) (hA : s.A.length ≤ Nb) (hSU : s.SU.length ≤ Nb)
    (hEU : s.EU.length ≤ Nb) :
    ExecLe osv_chk s.st (osv_ok (osv_dj s.S s.A s.SU s.EU) {s with SU := [], EU := []}.st)
      (40 * Nb + 40) := by
  have h1 := hv_ex_copy (a := 5) (b := 19) (by decide) (by decide) (by decide) s.st (by simp [hT])
  simp only [osv_st5, osv_st19, osv_u19] at h1
  have h2 := ExecLe.push 21 true {s with X1 := s.A ++ s.X1}.st
  simp only [osv_st21, osv_u21] at h2
  have h3 := jsv_ex_cmp (a := 19) (b := 17) (f := 21) (by decide) (by decide) (by decide)
    s.A s.SU true {s with X1 := s.A ++ s.X1, FL := true :: s.FL}.st (by simp [hX1]) (by simp)
    (by simp [hFL, CookLevin.fl])
  simp only [osv_u17, osv_u19, osv_u21] at h3
  have h4 : ExecLe (.pop 21 osv_chk2 (drain 18) (drain 18))
      {s with X1 := [], SU := [], FL := CookLevin.fl (kv_leF true s.A s.SU)}.st
      (osv_ok (osv_dj s.S s.A s.SU s.EU) {s with SU := [], EU := []}.st)
      (5 * s.S.length + 5 * (s.EU.length + s.S.length) + 12 + 2 * s.EU.length + 1) := by
    cases hb : kv_leF true s.A s.SU
    · refine ExecLe.pop_nil (by simp [CookLevin.fl]) ?_
      have := osv_ex_chk2 {s with X1 := [], SU := [], FL := CookLevin.fl false} (by simp [hT])
        rfl (by simp [CookLevin.fl])
      have e : osv_dj s.S s.A s.SU s.EU = kv_leF true s.EU s.S := by simp [osv_dj, hb]
      rw [e]
      refine this.cast ?_ (by osv_le)
      congr 2; cases s; simp_all [CookLevin.fl]
    · refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      simp only [if_true, osv_u21]
      have := hv_ex_drain 18 {s with X1 := [], SU := [], FL := []}.st
      simp only [osv_u18, osv_st18] at this
      have e : osv_dj s.S s.A s.SU s.EU = true := by simp [osv_dj, hb]
      rw [e, osv_ok_true]
      refine this.cast ?_ (by osv_le)
      congr 1; cases s; simp_all [CookLevin.fl]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
  omega

/-! ## One step of the walk -/

/-- Skip a task of another job and processor. -/
def osv_skp : Cmd := .seq (drain 17) (drain 18)

/-- Reload `CC` if it ran out, then test. -/
def osv_wY : Cmd := .seq (jsv_pk 16 .skip (copyVia 9 16 10)) osv_chk

/-- Not of the same job: test only if `CC` ran out (same processor), reloading it. -/
def osv_wX : Cmd := jsv_pk 16 osv_skp (.seq (copyVia 9 16 10) osv_chk)

/-- One step of the walk: read the task, advance `CC` and `AC`, test. -/
def osv_wb : Cmd := .seq (segCmd 14 17) (.seq (segCmd 14 18) (.seq (.pop 16 .skip .skip .skip)
  (.pop 15 osv_wX osv_wY osv_wY)))

/-- The walk over the history copy `HC`. -/
def osv_wL : Cmd := .loop (jsv_pk 14 osv_wb .brk)

theorem osv_seg_hc (p : Str × Str) (H : List (Str × Str)) :
    seg (osv_hc (p :: H)) = (p.1.reverse, dbl p.2.reverse ++ true :: true :: osv_hc H) := by
  simp only [osv_hc]; exact seg_dbl_sep _ _

theorem osv_length_dbl (x : Str) : (dbl x).length = 2 * x.length := by
  unfold dbl; induction x <;> simp_all; omega

theorem osv_length_hc (p : Str × Str) (H : List (Str × Str)) :
    (osv_hc (p :: H)).length = 2 * p.1.length + 2 * p.2.length + 4 + (osv_hc H).length := by
  simp only [osv_hc, List.length_append, List.length_cons, osv_length_dbl, List.length_reverse]
  omega

theorem osv_ex_wY (u : osv_S) (Nb : ℕ) (hT : u.T = []) (hX1 : u.X1 = []) (hFL : u.FL = [])
    (hS : u.S.length ≤ Nb) (hA : u.A.length ≤ Nb) (hSU : u.SU.length ≤ Nb)
    (hEU : u.EU.length ≤ Nb) (hMM : u.MM.length ≤ Nb) :
    ExecLe osv_wY u.st (osv_ok (osv_dj u.S u.A u.SU u.EU)
      {u with CC := if u.CC = [] then u.MM else u.CC, SU := [], EU := []}.st) (46 * Nb + 50) := by
  by_cases hc : u.CC = []
  · have h1 := hv_ex_copy (a := 9) (b := 16) (by decide) (by decide) (by decide) u.st
      (by simp [hT])
    simp only [osv_st9, osv_st16, osv_u16] at h1
    have h2 := osv_ex_chk {u with CC := u.MM ++ u.CC} Nb hT hX1 hFL hS hA hSU hEU
    refine ((jsv_ex_pk_nil (by simp [hc]) h1).seq_norm h2).cast ?_ (by osv_le)
    simp only [hc, if_true, List.append_nil]
  · have h2 := osv_ex_chk u Nb hT hX1 hFL hS hA hSU hEU
    refine ((jsv_ex_pk_cons (by simp [hc]) (ExecLe.skip _)).seq_norm h2).cast ?_ (by osv_le)
    simp only [hc, if_false]

theorem osv_ex_wX (u : osv_S) (Nb : ℕ) (hT : u.T = []) (hX1 : u.X1 = []) (hFL : u.FL = [])
    (hS : u.S.length ≤ Nb) (hA : u.A.length ≤ Nb) (hSU : u.SU.length ≤ Nb)
    (hEU : u.EU.length ≤ Nb) (hMM : u.MM.length ≤ Nb) :
    ExecLe osv_wX u.st (osv_ok (if u.CC ≠ [] then true else osv_dj u.S u.A u.SU u.EU)
      {u with CC := if u.CC = [] then u.MM else u.CC, SU := [], EU := []}.st) (46 * Nb + 50) := by
  by_cases hc : u.CC = []
  · have h1 := hv_ex_copy (a := 9) (b := 16) (by decide) (by decide) (by decide) u.st
      (by simp [hT])
    simp only [osv_st9, osv_st16, osv_u16] at h1
    have h2 := osv_ex_chk {u with CC := u.MM ++ u.CC} Nb hT hX1 hFL hS hA hSU hEU
    refine (jsv_ex_pk_nil (by simp [hc]) (h1.seq_norm h2)).cast ?_ (by osv_le)
    simp only [hc, if_true, List.append_nil, ne_eq, not_true_eq_false, if_false]
  · have h1 := hv_ex_drain 17 u.st
    simp only [osv_st17, osv_u17] at h1
    have h2 := hv_ex_drain 18 {u with SU := []}.st
    simp only [osv_st18, osv_u18] at h2
    refine (jsv_ex_pk_cons (by simp [hc]) (h1.seq_norm h2)).cast ?_ (by osv_le)
    simp only [hc, if_false, ne_eq, not_false_eq_true, if_true, osv_ok_true]

/-- The empty work stacks of the walk. -/
structure osv_WI (s : osv_S) : Prop where
  hT : s.T = []
  hSU : s.SU = []
  hEU : s.EU = []
  hX1 : s.X1 = []
  hFL : s.FL = []

theorem osv_ex_wb (s : osv_S) (hi : osv_WI s) (Nb : ℕ) (p : Str × Str) (Hl : List (Str × Str))
    (hHC : s.HC = osv_hc (p :: Hl)) (hS : s.S.length ≤ Nb) (hA : s.A.length ≤ Nb)
    (hMM : s.MM.length ≤ Nb) (hHl : s.HC.length ≤ Nb) :
    ExecLe osv_wb s.st
      (osv_ok (if s.AC = [] ∧ s.CC.tail ≠ [] then true else osv_dj s.S s.A p.1 p.2)
        {s with
          HC := osv_hc Hl, AC := s.AC.tail,
          CC := if s.CC.tail = [] then s.MM else s.CC.tail}.st)
      (60 * Nb + 60) := by
  have hl := osv_length_hc p Hl
  rw [hHC] at hHl
  have h1 := exec_seg (src := 14) (dst := 17) (by decide) s.HC s.st rfl
  simp only [hHC, osv_seg_hc, osv_u14, osv_u17, osv_st17, List.reverse_reverse] at h1
  have h2 := exec_seg (src := 14) (dst := 18) (by decide)
    (dbl p.2.reverse ++ true :: true :: osv_hc Hl)
    {s with HC := dbl p.2.reverse ++ true :: true :: osv_hc Hl, SU := p.1 ++ s.SU}.st (by simp)
  simp only [seg_dbl_sep, osv_u14, osv_u18, osv_st18, List.reverse_reverse] at h2
  have h3 := hv_pop3 (k := 16) (c := .skip) (ExecLe.skip (update
    {s with HC := osv_hc Hl, SU := p.1 ++ s.SU, EU := p.2 ++ s.EU}.st 16
    ({s with HC := osv_hc Hl, SU := p.1 ++ s.SU, EU := p.2 ++ s.EU}.st 16).tail))
  simp only [osv_st16, osv_u16] at h3
  have hSU : (p.1 ++ s.SU).length ≤ Nb := by rw [hi.hSU]; simp; omega
  have hEU : (p.2 ++ s.EU).length ≤ Nb := by rw [hi.hEU]; simp; omega
  have h4 : ExecLe (.pop 15 osv_wX osv_wY osv_wY)
      {s with HC := osv_hc Hl, SU := p.1 ++ s.SU, EU := p.2 ++ s.EU, CC := s.CC.tail}.st
      (osv_ok (if s.AC = [] ∧ s.CC.tail ≠ [] then true
          else osv_dj s.S s.A (p.1 ++ s.SU) (p.2 ++ s.EU))
        {s with
          HC := osv_hc Hl, AC := s.AC.tail,
          CC := if s.CC.tail = [] then s.MM else s.CC.tail, SU := [], EU := []}.st)
      (46 * Nb + 50 + 1) := by
    cases hAC : s.AC with
    | nil =>
      have := osv_ex_wX
        {s with
          HC := osv_hc Hl, SU := p.1 ++ s.SU, EU := p.2 ++ s.EU, CC := s.CC.tail, AC := []} Nb
        hi.hT hi.hX1 hi.hFL hS hA hSU hEU hMM
      refine ExecLe.pop_nil (by simp) (this.cast ?_ le_rfl)
      simp only [ne_eq, true_and, List.tail_nil]
    | cons x A' =>
      have := osv_ex_wY
        {s with
          HC := osv_hc Hl, SU := p.1 ++ s.SU, EU := p.2 ++ s.EU, CC := s.CC.tail, AC := A'} Nb
        hi.hT hi.hX1 hi.hFL hS hA hSU hEU hMM
      refine ExecLe.pop_same (b := x) (s := A') (by simp) ?_
      simp only [osv_u15]
      refine this.cast ?_ le_rfl
      simp only [reduceCtorEq, false_and, if_false, List.tail_cons]
  refine (h1.seq_norm (h2.seq_norm ((h3.seq_norm h4)))).cast ?_ ?_
  · rw [hi.hSU, hi.hEU, List.append_nil, List.append_nil]
  · simp only [List.length_append, List.length_cons, osv_length_dbl, List.length_reverse]
    omega

/-! ## The walk -/

theorem osv_ex_wL (Nb : ℕ) : ∀ (Hl : List (Str × Str)) (s : osv_S), osv_WI s →
    s.HC = osv_hc Hl → s.S.length ≤ Nb → s.A.length ≤ Nb → s.MM.length ≤ Nb →
    s.HC.length ≤ Nb →
    ∃ A' C' : Str, A'.length ≤ s.AC.length ∧ C'.length ≤ max s.CC.length s.MM.length ∧
      ExecLe osv_wL s.st
        (osv_ok (osv_walk s.S s.A s.MM s.AC s.CC Hl) {s with HC := [], AC := A', CC := C'}.st)
        ((Hl.length + 1) * (60 * Nb + 62))
  | [], s, _, hHC, _, _, _, _ => ⟨s.AC, s.CC, le_rfl, le_max_left _ _,
      (ExecLe.loop_brk (jsv_ex_pk_nil (by simpa [osv_hc] using hHC) (ExecLe.brk _))).cast
        (by
          rw [osv_walk, osv_ok_true]; congr 1; cases s; simp_all [osv_hc])
        (by simp)⟩
  | p :: Hl, s, hi, hHC, hS, hA, hMM, hHl => by
    have hl := osv_length_hc p Hl
    have hb := osv_ex_wb s hi Nb p Hl hHC hS hA hMM hHl
    have hne : s.st 14 ≠ [] := by
      rw [osv_st14, hHC, osv_hc]; simp
    have hb' := jsv_ex_pk_cons (e := .brk) hne hb
    set C1 := if s.CC.tail = [] then s.MM else s.CC.tail with hC1
    have hi1 : osv_WI {s with HC := osv_hc Hl, AC := s.AC.tail, CC := C1} := by
      obtain ⟨⟩ := hi; constructor <;> assumption
    obtain ⟨A', C', hA', hC', ih⟩ := osv_ex_wL Nb Hl
      {s with HC := osv_hc Hl, AC := s.AC.tail, CC := C1} hi1 rfl hS hA hMM
      (by simp only; rw [hHC] at hHl; omega)
    have hC1l : C1.length ≤ max s.CC.length s.MM.length := by
      rw [hC1]; split_ifs
      · exact le_max_right _ _
      · simp
    refine ⟨A', C', ?_, ?_, ?_⟩
    · simp only at hA'; have : s.AC.tail.length ≤ s.AC.length := by simp
      omega
    · simp only at hC'; omega
    · refine (osv_loop_ok hb' (fun _ => ih)).cast ?_ ?_
      · rw [osv_walk]
      · simp only [List.length_cons]
        rw [show (Hl.length + 1 + 1) * (60 * Nb + 62) = (Hl.length + 1) * (60 * Nb + 62) +
          (60 * Nb + 62) by ring]
        omega

end Pnp.Karp.OpenShop
