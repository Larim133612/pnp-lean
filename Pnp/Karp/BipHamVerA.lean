import Pnp.Karp.BipHam
import Pnp.Karp.HamVer

/-!
# Bipartite HAMILTONIAN CYCLE ∈ NP: the colouring check

The verifier for `BHamLang` reads the certificate `y` as the `n²` bits of the HAMILTONIAN
CYCLE certificate (`Pnp/Karp/HamVer.lean`), followed by the colour vector
`C = hv_tk n (y.drop (n * n))` (vertex `u` has colour `C[u]`).  Its extra check `bhv_chk`
runs after the parsing phase, on the stack layout `hv_HS`, and restores that state:

1. save `y` in `S`; count the rows (`N := 1^n`); drop `n²` bits of `R` (`bhv_dropL`);
2. read `C` into `Y`, its complement `D` into `X` (`bhv_notL`);
3. scan the matrix for an edge inside `D` and inside `C` (`hv_scanCore`), halt `false` on a hit;
4. clean up and restore `R := y`.

`bhv_ex_chk`: the check halts `false`, or ends normally in the parsed state, as `bhv_cres`.
-/

namespace Pnp.Karp.BipHam

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Dropping `n²` bits -/

def bhv_B : Cmd := .seq hv_takeN (drain 7)
def bhv_dropL : Cmd := .loop (.pop 5 .brk bhv_B bhv_B)

theorem bhv_ex_B (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) (hY : s.Y = []) :
    ExecLe bhv_B s.st (.norm {s with R := s.R.drop n}.st) (12 * n + 10) := by
  have h1 := hv_ex_takeN n s hN hK hT hY
  have h2 := hv_ex_drain 7 {s with R := s.R.drop n, Y := hv_tk n s.R}.st
  simp only [hv_u7, hv_st7, hv_length_tk] at h2
  refine (h1.seq_norm h2).cast ?_ (by omega)
  congr 1; cases s; simp_all

theorem bhv_ex_dropL (n : ℕ) : ∀ (k : ℕ) (s : hv_HS), s.N = List.replicate n true →
    s.K = [] → s.T = [] → s.Y = [] → s.I = List.replicate k true →
    ExecLe bhv_dropL s.st (.norm {s with I := [], R := s.R.drop (k * n)}.st)
      (k * (12 * n + 11) + 2)
  | 0, s, _, _, _, _, hI => (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI])
      (ExecLe.brk _))).cast (by cases s; simp_all) (by omega)
  | k + 1, s, hN, hK, hT, hY, hI => by
    have hb := bhv_ex_B n {s with I := List.replicate k true} hN hK hT hY
    have ih := bhv_ex_dropL n k {s with I := List.replicate k true, R := s.R.drop n}
      hN hK hT hY rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
      (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast ?_ ?_
    · have e : (s.R.drop n).drop (k * n) = s.R.drop ((k + 1) * n) := by
        rw [List.drop_drop]; congr 1; ring
      rw [← e]
    · simp only [Nat.add_mul, Nat.one_mul]; omega

/-! ## The complement -/

def bhv_notL : Cmd := .loop (.pop 6 .brk (.push 10 true) (.push 10 false))

theorem bhv_ex_notL : ∀ (X : Str) (s : hv_HS), s.X = X →
    ExecLe bhv_notL s.st (.norm {s with X := [], T := (X.map not).reverse ++ s.T}.st)
      (3 * X.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by cases s; simp_all) (by omega)
  | b :: X, s, h => by
    have ih := bhv_ex_notL X {s with X := X, T := (!b) :: s.T} rfl
    have hb : ExecLe (.pop 6 .brk (.push 10 true) (.push 10 false)) s.st
        (.norm {s with X := X, T := (!b) :: s.T}.st) 2 := by
      refine ExecLe.pop_cons (b := b) (s := X) (by simpa using h) ?_
      cases b
      · exact (ExecLe.push 10 true _).cast (by simp) le_rfl
      · exact (ExecLe.push 10 false _).cast (by simp) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp

/-! ## Scans inside one colour class -/

def bhv_scan (a : ℕ) : Cmd := .seq (copyVia a 15 10) (.seq (copyVia a 16 10) hv_scanCore)

theorem bhv_ex_scan6 (rows : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ Nb) :
    ExecLe (bhv_scan 6) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.X rows s.X)}.st)
      (5 * s.M.length + 26 * Nb + hv_Tsc Nb rows + 24) := by
  have h1 := hv_ex_copy (a := 6) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st6, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 6) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := s.X}.st (by simpa)
  simp only [hv_st6, hv_st16, hv_u16] at h2
  have h3 := hv_ex_scanCore rows Nb {s with RF := s.X, CT := s.X ++ s.CT} h hsep hM hQ hCC hG hT
    hH (by simp [hCT]; omega)
  simp only at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  congr 1; cases s; simp_all

theorem bhv_ex_scan7 (rows : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hY : s.Y.length ≤ Nb) :
    ExecLe (bhv_scan 7) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.Y rows s.Y)}.st)
      (5 * s.M.length + 26 * Nb + hv_Tsc Nb rows + 24) := by
  have h1 := hv_ex_copy (a := 7) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 7) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := s.Y}.st (by simpa)
  simp only [hv_st7, hv_st16, hv_u16] at h2
  have h3 := hv_ex_scanCore rows Nb {s with RF := s.Y, CT := s.Y ++ s.CT} h hsep hM hQ hCC hG hT
    hH (by simp [hCT]; omega)
  simp only at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  congr 1; cases s; simp_all

/-! ## The whole check -/

/-- The colour vector of the certificate. -/
def bhv_col (n : ℕ) (y : Str) : Str := hv_tk n (y.drop (n * n))

/-- The answer of the colouring check. -/
def bhv_cres (rows : List (List SatSym)) (y : Str) : Bool :=
  !(hv_goS ((bhv_col rows.length y).map not) rows ((bhv_col rows.length y).map not) ||
    hv_goS (bhv_col rows.length y) rows (bhv_col rows.length y))

def bhv_hc : Cmd := .pop 14 .skip .skip (.halt false)

def bhv_chk : Cmd :=
  .seq (copyVia 0 9 10) (.seq (copyVia 1 3 10) (.seq hv_cntL (.seq (copyVia 4 5 10)
    (.seq bhv_dropL (.seq hv_takeN (.seq (copyVia 7 6 10) (.seq bhv_notL (.seq (move 10 6)
    (.seq (bhv_scan 6) (.seq (bhv_scan 7) (.seq bhv_hc (.seq (drain 6) (.seq (drain 7)
    (.seq (drain 4) (.seq (drain 0) (hv_mvo 9 0))))))))))))))))

/-- Cost of the check. -/
def bhv_Tc (n Lm Ly Ts : ℕ) : ℕ := 12 * Ly + 18 * Lm + n * (12 * n + 11) + 100 * n + 2 * Ts + 100

theorem bhv_ex_chk (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe bhv_chk (hv_s0 y (enc rows)).st
      (if bhv_cres rows y then .norm (hv_s0 y (enc rows)).st else .halt false)
      (bhv_Tc rows.length (enc rows).length y.length (hv_Tsc rows.length rows)) := by
  set n := rows.length
  set M := enc rows
  have h1 := hv_ex_copy (a := 0) (b := 9) (by decide) (by decide) (by decide)
    (hv_s0 y M).st rfl
  simp only [hv_st0, hv_st9, hv_u9, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    {hv_s0 y M with S := y}.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h2
  have h3 := hv_ex_cntL (rows.flatMap (· ++ [sep])) {hv_s0 y M with S := y, Q := M}
    (by simp [M, enc])
  rw [hv_count_sep rows hsep] at h3
  simp only [List.append_nil] at h3
  have h4 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide)
    {hv_s0 y M with S := y, N := List.replicate n true}.st rfl
  simp only [hv_st4, hv_st5, hv_u5, List.append_nil] at h4
  have h5 := bhv_ex_dropL n n
    {hv_s0 y M with S := y, N := List.replicate n true, I := List.replicate n true}
    rfl rfl rfl rfl rfl
  simp only at h5
  have h6 := hv_ex_takeN n
    {hv_s0 y M with S := y, N := List.replicate n true, R := y.drop (n * n)} rfl rfl rfl rfl
  simp only at h6
  set C := bhv_col n y
  have hC : hv_tk n (y.drop (n * n)) = C := rfl
  rw [hC] at h6
  have h7 := hv_ex_copy (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {hv_s0 y M with S := y, N := List.replicate n true, R := (y.drop (n * n)).drop n, Y := C}.st
    rfl
  simp only [hv_st7, hv_st6, hv_u6, List.append_nil] at h7
  have h8 := bhv_ex_notL C
    {hv_s0 y M with S := y, N := List.replicate n true, R := (y.drop (n * n)).drop n, Y := C, X := C} rfl
  simp only [List.append_nil] at h8
  have h9 := exec_move (a := 10) (b := 6) (by decide) _
    {hv_s0 y M with S := y, N := List.replicate n true, R := (y.drop (n * n)).drop n, Y := C, X := [], T := (C.map not).reverse}.st rfl
  simp only [hv_u10, hv_u6, hv_st6, hv_st10, List.reverse_reverse, List.append_nil] at h9
  set D := C.map not
  have hCl : C.length = n := hv_length_tk _ _
  have hDl : D.length = n := by simp [D, hCl]
  set s10 : hv_HS := {hv_s0 y M with S := y, N := List.replicate n true, R := (y.drop (n * n)).drop n, Y := C, X := D}
  have h10 := bhv_ex_scan6 rows n s10 false hsep rfl rfl rfl rfl rfl rfl
    rfl rfl (by show D.length ≤ n; omega)
  have h11 := bhv_ex_scan7 rows n {s10 with H := CookLevin.fl (false || hv_goS D rows D)}
    (false || hv_goS D rows D) hsep rfl rfl rfl rfl rfl rfl rfl rfl (by show C.length ≤ n; omega)
  simp only [s10] at h10 h11
  have hl : (rows.flatMap (· ++ [sep])).length * 2 = M.length := by
    simp only [M, enc, length_flatMap_ic]; ring
  have hR : (List.drop n (List.drop (n * n) y)).length ≤ y.length := by simp
  unfold bhv_cres
  rw [show bhv_col rows.length y = C from rfl]
  cases hb : (hv_goS D rows D || hv_goS C rows C)
  · -- no monochromatic edge
    obtain ⟨hd, hc⟩ := Bool.or_eq_false_iff.mp hb
    rw [hd] at h10 h11
    rw [hc] at h11
    simp only [Bool.or_false, CookLevin.fl, Bool.false_eq_true, ↓reduceIte] at h10 h11
    set s12 : hv_HS := {hv_s0 y M with S := y, N := List.replicate n true, R := (y.drop (n * n)).drop n, Y := C, X := D}
    have h12 : ExecLe bhv_hc s12.st (.norm s12.st) 2 :=
      (ExecLe.pop_nil (by simp [s12]) (ExecLe.skip _)).cast rfl le_rfl
    have h13 := hv_ex_drain 6 s12.st
    simp only [hv_u6, hv_st6] at h13
    have h14 := hv_ex_drain 7 {s12 with X := []}.st
    simp only [hv_u7, hv_st7] at h14
    have h15 := hv_ex_drain 4 {s12 with X := [], Y := []}.st
    simp only [hv_u4, hv_st4] at h15
    have h16 := hv_ex_drain 0 {s12 with X := [], Y := [], N := []}.st
    simp only [hv_u0, hv_st0] at h16
    have h17 := hv_ex_mvo (a := 9) (b := 0) (by decide) (by decide) (by decide)
      {s12 with X := [], Y := [], N := [], R := []}.st (by simp [s12])
    simp only [hv_u9, hv_st9, hv_u0, hv_st0, List.append_nil] at h17
    simp only [s12] at h12 h13 h14 h15 h16 h17
    simp only [Bool.not_false, if_true]
    have t := h16.seq_norm h17
    have t := h15.seq_norm t
    have t := h14.seq_norm t
    have t := h13.seq_norm t
    have t := h12.seq_norm t
    have t := h11.seq_norm t
    have t := h10.seq_norm t
    have t := (ExecLe.of h9).seq_norm t
    have t := h8.seq_norm t
    have t := h7.seq_norm t
    have t := h6.seq_norm t
    have t := h5.seq_norm t
    have t := h4.seq_norm t
    have t := h3.seq_norm t
    have t := h2.seq_norm t
    have t := h1.seq_norm t
    refine t.cast rfl ?_
    simp only [bhv_Tc, hCl, hDl, List.length_replicate, List.length_reverse]
    omega
  · -- a monochromatic edge
    simp only [Bool.or_assoc, Bool.false_or, hb] at h11
    rw [Bool.false_or] at h10
    have h12 : ExecLe bhv_hc {s10 with H := CookLevin.fl true}.st (.halt false) 2 :=
      (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
        (ExecLe.halt false _)).cast rfl le_rfl
    simp only [s10] at h12
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have t12 : ExecLe (.seq bhv_hc (.seq (drain 6) (.seq (drain 7) (.seq (drain 4)
        (.seq (drain 0) (hv_mvo 9 0)))))) _ _ _ := ExecLe.seq_halt h12
    have t := h11.seq_norm t12
    have t := h10.seq_norm t
    have t := (ExecLe.of h9).seq_norm t
    have t := h8.seq_norm t
    have t := h7.seq_norm t
    have t := h6.seq_norm t
    have t := h5.seq_norm t
    have t := h4.seq_norm t
    have t := h3.seq_norm t
    have t := h2.seq_norm t
    have t := h1.seq_norm t
    refine t.cast rfl ?_
    simp only [bhv_Tc, hCl, hDl, List.length_replicate, List.length_reverse]
    omega

end Pnp.Karp.BipHam
