import Pnp.Karp.OpenShopVerB

/-!
# OPEN-SHOP SCHEDULING ∈ NP: one task of the main loop

* `osv_ex_dl`: the deadline test `E ≤ D`;
* `osv_ex_wk`: copy the history and the counters, walk (`Pnp/Karp/OpenShopVerB.lean`), clean up;
* `osv_ex_cnt`: advance the counters `P = t % m'`, `B = m' - t % m'`;
* `osv_ex_oB`: one task (read `s t`, add `ℓ t`, test, walk, push the interval, count).
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.JobSeq

/-! ## The deadline test -/

/-- Test `E ≤ D` (stacks `5`, `11`), halt `false` otherwise. -/
def osv_dl : Cmd := .seq (copyVia 5 19 10) (.seq (copyVia 11 20 10) (.seq (.push 21 true)
  (.seq (kv_cmpLoop 19 20 21) (.pop 21 (.halt false) .skip .skip))))

theorem osv_ex_dl (u : osv_S) (Nb : ℕ) (hT : u.T = []) (hX1 : u.X1 = []) (hX2 : u.X2 = [])
    (hFL : u.FL = []) (hA : u.A.length ≤ Nb) (hD : u.D.length ≤ Nb) :
    ExecLe osv_dl u.st (osv_ok (kv_leF true u.A u.D) u.st) (20 * Nb + 20) := by
  have h1 := hv_ex_copy (a := 5) (b := 19) (by decide) (by decide) (by decide) u.st (by simp [hT])
  simp only [osv_st5, osv_st19, osv_u19] at h1
  have h2 := hv_ex_copy (a := 11) (b := 20) (by decide) (by decide) (by decide)
    {u with X1 := u.A ++ u.X1}.st (by simp [hT])
  simp only [osv_st11, osv_st20, osv_u20] at h2
  have h3 := ExecLe.push 21 true {u with X1 := u.A ++ u.X1, X2 := u.D ++ u.X2}.st
  simp only [osv_st21, osv_u21] at h3
  have h4 := jsv_ex_cmp (a := 19) (b := 20) (f := 21) (by decide) (by decide) (by decide)
    u.A u.D true {u with X1 := u.A ++ u.X1, X2 := u.D ++ u.X2, FL := true :: u.FL}.st
    (by simp [hX1]) (by simp [hX2]) (by simp [hFL, CookLevin.fl])
  simp only [osv_u19, osv_u20, osv_u21] at h4
  have h5 : ExecLe (.pop 21 (.halt false) .skip .skip)
      {u with X1 := [], X2 := [], FL := CookLevin.fl (kv_leF true u.A u.D)}.st
      (osv_ok (kv_leF true u.A u.D) u.st) 2 := by
    cases hb : kv_leF true u.A u.D
    · exact ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _)
    · refine ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl]) ?_
      simp only [if_true, osv_u21]
      refine (ExecLe.skip _).cast ?_ le_rfl
      rw [osv_ok_true]; congr 1; cases u; simp_all
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast rfl ?_
  omega

/-! ## The walk with its copies -/

/-- Copy the history and the counters, walk, empty the counters. -/
def osv_wk : Cmd := .seq (copyVia 2 14 10) (.seq (copyVia 12 15 10) (.seq (copyVia 9 16 10)
  (.seq osv_wL (.seq (drain 15) (drain 16)))))

theorem osv_hc_len (Hl : List (Str × Str)) : Hl.length ≤ (osv_hc Hl).length := by
  induction Hl with
  | nil => simp [osv_hc]
  | cons p Hl ih => rw [osv_length_hc]; simp; omega

theorem osv_ex_wk (u : osv_S) (Nb : ℕ) (Hl : List (Str × Str)) (hT : u.T = [])
    (hHC : u.HC = []) (hAC : u.AC = []) (hCC : u.CC = []) (hSU : u.SU = []) (hEU : u.EU = [])
    (hX1 : u.X1 = []) (hFL : u.FL = []) (hH : u.H = osv_hc Hl) (hS : u.S.length ≤ Nb)
    (hA : u.A.length ≤ Nb) (hMM : u.MM.length ≤ Nb) (hHl : u.H.length ≤ Nb)
    (hP : u.P.length ≤ Nb) :
    ExecLe osv_wk u.st (osv_ok (osv_walk u.S u.A u.MM u.P u.MM Hl) u.st)
      ((Hl.length + 1) * (60 * Nb + 62) + 30 * Nb + 30) := by
  have h1 := hv_ex_copy (a := 2) (b := 14) (by decide) (by decide) (by decide) u.st (by simp [hT])
  simp only [osv_st2, osv_st14, osv_u14] at h1
  rw [show u.H ++ u.HC = u.H by simp [hHC]] at h1
  have h2 := hv_ex_copy (a := 12) (b := 15) (by decide) (by decide) (by decide)
    {u with HC := u.H}.st (by simp [hT])
  simp only [osv_st12, osv_st15, osv_u15] at h2
  rw [show u.P ++ u.AC = u.P by simp [hAC]] at h2
  have h3 := hv_ex_copy (a := 9) (b := 16) (by decide) (by decide) (by decide)
    {u with HC := u.H, AC := u.P}.st (by simp [hT])
  simp only [osv_st9, osv_st16, osv_u16] at h3
  rw [show u.MM ++ u.CC = u.MM by simp [hCC]] at h3
  obtain ⟨A', C', hA', hC', h4⟩ := osv_ex_wL Nb Hl {u with HC := u.H, AC := u.P, CC := u.MM}
    ⟨hT, hSU, hEU, hX1, hFL⟩ hH hS hA hMM hHl
  simp only at h4 hA' hC'
  have h5 := hv_ex_drain 15 {u with HC := [], AC := A', CC := C'}.st
  simp only [osv_st15, osv_u15] at h5
  have h6 := hv_ex_drain 16 {u with HC := [], AC := [], CC := C'}.st
  simp only [osv_st16, osv_u16] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (osv_seq_okN h4 (h5.seq_norm h6))))).cast ?_ ?_
  · congr 1; cases u; simp_all
  · have := osv_hc_len Hl
    have h' := hHl
    rw [hH] at h'
    simp only [max_self] at hC'
    omega

/-! ## The counters -/

/-- Advance `P` (stack `12`) and `B` (stack `13`). -/
def osv_cnt : Cmd :=
  .seq (.pop 13 .skip .skip .skip) (jsv_pk 13 (.push 12 true) (.seq (drain 12) (copyVia 9 13 10)))

theorem osv_ex_cnt (u : osv_S) (Nb : ℕ) (hT : u.T = []) (hMM : u.MM.length ≤ Nb)
    (hP : u.P.length ≤ Nb) :
    ExecLe osv_cnt u.st
      (.norm {u with
        P := if u.B.tail = [] then [] else true :: u.P,
        B := if u.B.tail = [] then u.MM else u.B.tail}.st) (10 * Nb + 12) := by
  have h1 := hv_pop3 (k := 13) (c := .skip) (ExecLe.skip (update u.st 13 (u.st 13).tail))
  simp only [osv_st13, osv_u13] at h1
  by_cases hb : u.B.tail = []
  · have h2 := hv_ex_drain 12 {u with B := u.B.tail}.st
    simp only [osv_st12, osv_u12] at h2
    have h3 := hv_ex_copy (a := 9) (b := 13) (by decide) (by decide) (by decide)
      {u with B := u.B.tail, P := []}.st (by simp [hT])
    simp only [osv_st9, osv_st13, osv_u13] at h3
    refine (h1.seq_norm (jsv_ex_pk_nil (by simp [hb]) (h2.seq_norm h3))).cast ?_ (by osv_le)
    simp only [hb, if_true, List.append_nil]
  · have h2 := ExecLe.push 12 true {u with B := u.B.tail}.st
    simp only [osv_st12, osv_u12] at h2
    refine (h1.seq_norm (jsv_ex_pk_cons (by simp [hb]) h2)).cast ?_ (by osv_le)
    simp only [hb, if_false]

/-! ## One task -/

/-- One task: read `s t` into `S` (stack `8`), `E = S + ℓ t` into `A` (stack `5`), test
`E ≤ D`, walk, push `(S, E)` onto the history, advance the counters. -/
def osv_oB : Cmd := .seq (segCmd 0 8) (.seq (copyVia 8 5 10) (.seq sv_addLoop (.seq osv_dl
  (.seq osv_wk (.seq (osv_dpush 5 2) (.seq (osv_dpush 8 2) osv_cnt))))))

/-- The main loop: one task per row. -/
def osv_oL : Cmd := .loop (jsv_pk 3 osv_oB (.halt true))

/-- The empty work stacks of the main loop. -/
structure osv_OI (s : osv_S) : Prop where
  hN : s.N = []
  hA : s.A = []
  hX : s.X = []
  hY : s.Y = []
  hS : s.S = []
  hT : s.T = []
  hHC : s.HC = []
  hAC : s.AC = []
  hCC : s.CC = []
  hSU : s.SU = []
  hEU : s.EU = []
  hX1 : s.X1 = []
  hX2 : s.X2 = []
  hFL : s.FL = []

/-- Cost of one task. -/
def osv_O (Nb : ℕ) : ℕ := (Nb + 1) * (60 * Nb + 62) + 100 * Nb + 120

theorem osv_length_enc_cons (r : List SatSym) (rows : List (List SatSym)) :
    (enc (r :: rows)).length = 2 * r.length + 2 + (enc rows).length := by
  rw [enc_cons, List.length_append, length_flatMap_ic]; simp; omega

theorem osv_E_length (S : Str) (r : List SatSym) :
    (osv_E S r).length ≤ S.length + r.length + 1 := by
  have := sv_addL_length false S (sv_bits r)
  simp only [sv_bits, List.length_map] at this
  exact this

theorem osv_ex_oB (s : osv_S) (hi : osv_OI s) (Nb : ℕ) (r : List SatSym)
    (rows : List (List SatSym)) (hQ : s.Q = enc (r :: rows)) (hsep : sep ∉ r)
    (Hl : List (Str × Str)) (hH : s.H = osv_hc Hl)
    (hb : (osv_hc Hl).length + 4 * s.R.length + 3 * (enc (r :: rows)).length ≤ Nb)
    (hMM : s.MM.length ≤ Nb) (hD : s.D.length ≤ Nb) (hP : s.P.length ≤ Nb) :
    ExecLe osv_oB s.st
      (osv_ok (kv_leF true (osv_E (seg s.R).1.reverse r) s.D &&
          osv_walk (seg s.R).1.reverse (osv_E (seg s.R).1.reverse r) s.MM s.P s.MM Hl)
        {s with
          R := (seg s.R).2, Q := enc rows,
          H := osv_hc (((seg s.R).1.reverse, osv_E (seg s.R).1.reverse r) :: Hl),
          P := if s.B.tail = [] then [] else true :: s.P,
          B := if s.B.tail = [] then s.MM else s.B.tail}.st)
      (osv_O Nb) := by
  have hsl := seg_length s.R
  have hel := osv_length_enc_cons r rows
  have hEl := osv_E_length (seg s.R).1.reverse r
  simp only [List.length_reverse] at hEl
  have h1 := exec_seg (src := 0) (dst := 8) (by decide) s.R s.st rfl
  simp only [osv_u0, osv_u8, osv_st8] at h1
  rw [show (seg s.R).1.reverse ++ s.S = (seg s.R).1.reverse by simp [hi.hS]] at h1
  have h2 := hv_ex_copy (a := 8) (b := 5) (by decide) (by decide) (by decide)
    {s with R := (seg s.R).2, S := (seg s.R).1.reverse}.st (by simp [hi.hT])
  simp only [osv_st8, osv_st5, osv_u5] at h2
  rw [show (seg s.R).1.reverse ++ s.A = (seg s.R).1.reverse by simp [hi.hA]] at h2
  have h3 := osv_ex_add {s with
      R := (seg s.R).2, S := (seg s.R).1.reverse, A := (seg s.R).1.reverse} Nb r (enc rows)
    hsep (by simp [hQ, enc_cons]) hi.hN hi.hX hi.hY (by simp; omega)
  simp only at h3
  have h4 := osv_ex_dl {s with
      R := (seg s.R).2, S := (seg s.R).1.reverse, Q := enc rows,
      A := osv_E (seg s.R).1.reverse r} Nb hi.hT hi.hX1 hi.hX2 hi.hFL
    (by simp only; omega) hD
  have h5 := osv_ex_wk {s with
      R := (seg s.R).2, S := (seg s.R).1.reverse, Q := enc rows,
      A := osv_E (seg s.R).1.reverse r} Nb Hl hi.hT hi.hHC hi.hAC hi.hCC hi.hSU hi.hEU hi.hX1
    hi.hFL hH (by simp only [List.length_reverse]; omega) (by simp only; omega) hMM
    (by simp only; rw [hH]; omega) hP
  simp only at h5
  have h6 := osv_ex_dpush (a := 5) (b := 2) (by decide) {s with
      R := (seg s.R).2, S := (seg s.R).1.reverse, Q := enc rows,
      A := osv_E (seg s.R).1.reverse r}.st
  simp only [osv_st5, osv_st2, osv_u5, osv_u2] at h6
  have h7 := osv_ex_dpush (a := 8) (b := 2) (by decide) {s with
      R := (seg s.R).2, S := (seg s.R).1.reverse, Q := enc rows, A := [],
      H := dbl (osv_E (seg s.R).1.reverse r).reverse ++ true :: true :: s.H}.st
  simp only [osv_st8, osv_st2, osv_u8, osv_u2] at h7
  have h8 := osv_ex_cnt {s with
      R := (seg s.R).2, S := [], Q := enc rows, A := [],
      H := dbl (seg s.R).1.reverse.reverse ++ true :: true ::
        (dbl (osv_E (seg s.R).1.reverse r).reverse ++ true :: true :: s.H)} Nb hi.hT hMM hP
  simp only at h8
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (osv_seq_ok h4 (fun _ => osv_seq_okN h5
    (h6.seq_norm (h7.seq_norm h8))))))).cast ?_ ?_
  · rw [hH]; congr 1
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hi
    cases s; simp_all [osv_hc]
  · have := osv_hc_len Hl
    unfold osv_O
    simp only [List.length_reverse] at *
    have hm : (Hl.length + 1) * (60 * Nb + 62) ≤ (Nb + 1) * (60 * Nb + 62) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end Pnp.Karp.OpenShop
