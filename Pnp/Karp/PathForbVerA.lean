import Pnp.Karp.PathForb
import Pnp.Karp.LongestVerPB
import Pnp.Karp.DHamVer

/-!
# PATH WITH FORBIDDEN PAIRS ∈ NP: the verifier program

Adapted from the LONGEST PATH verifier (`Pnp/Karp/LongestVerPA.lean`, `LongestVerPB.lean`).
The instance has rows `hr :: sr :: tr :: rest`, `n = |hr|`; the certificate is
`y = 1^a 0 B_0 B_1 … B_a` with blocks of `n` bits.  The verifier

1. checks that there are at least three rows (`hv_cntL`, `hv_chk3`);
2. strips `hr` into the unary `n` (stack `4`), reads `a` into the iteration counter, reads `B_0`,
   strips `sr` and checks that `B_0` has bit `|sr|`, strips `tr` (`P := |tr|`);
3. runs the main loop: for every block `X = B_i` with the union `S` of the earlier blocks, the
   pair check `pfv_pairC` (no `pos` entry of the forbidden-pair matrix `rest.drop n` joins `S`
   and `X`, in either direction: two row-major scans of the code of `rest` with the row flags
   `0^n ++ S` resp. `0^n ++ X`), then the directed body `dv_body` (permutation check, arc
   `B_i → B_{i+1}` in `rest`); the last block gets the pair check, the permutation check and the
   check of the bit `|tr|`.

`pfv_exec_ver`: the program halts with `pfv_vres (dec z).1 (dec z).2` within `pfv_Tver |z|` steps.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-! ## The pair check -/

/-- Push `|K|` times `false` onto the row flags `RF`. -/
def pfv_fsL : Cmd := .loop (.pop 11 .brk (.push 15 false) (.push 15 false))

theorem pfv_ex_fsL : ∀ (k : ℕ) (s : hv_HS), s.K = List.replicate k true →
    ExecLe pfv_fsL s.st (.norm {s with K := [], RF := List.replicate k false ++ s.RF}.st)
      (2 * k + 2)
  | 0, s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simp [h]) (ExecLe.brk _))).cast
      (by cases s; simp_all) (by omega)
  | k + 1, s, h => by
    have ih := pfv_ex_fsL k {s with K := List.replicate k true, RF := false :: s.RF} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
      (by simp [h, List.replicate_succ]) ((ExecLe.push 15 false _).cast (by simp) le_rfl))
      ih).cast ?_ (by omega)
    simp [List.replicate_succ']

/-- One scan with row flags `0^n ++ (stack a)` and column template `(stack b)`. -/
def pfv_scanS (a b : ℕ) : Cmd :=
  .seq (copyVia a 15 10) (.seq (copyVia 4 11 10) (.seq pfv_fsL
    (.seq (copyVia b 16 10) hv_scanCore)))

theorem pfv_ex_scan96 (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hK : s.K = []) (hN : s.N = List.replicate n true)
    (hX : s.X.length ≤ n) (hS : s.S.length ≤ n) :
    ExecLe (pfv_scanS 9 6) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.X rows (List.replicate n false ++ s.S))}.st)
      (5 * s.M.length + 30 * n + hv_Tsc n rows + 30) := by
  have h1 := hv_ex_copy (a := 9) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st9, hv_st15, hv_u15] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with RF := s.S ++ s.RF}.st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := pfv_ex_fsL n {s with RF := s.S ++ s.RF, K := s.N ++ s.K} (by simp [hN, hK])
  simp only at h3
  have h4 := hv_ex_copy (a := 6) (b := 16) (by decide) (by decide) (by decide)
    {s with K := [], RF := List.replicate n false ++ (s.S ++ s.RF)}.st (by simpa)
  simp only [hv_st6, hv_st16, hv_u16] at h4
  have h5 := hv_ex_scanCore rows n
    {s with K := [], RF := List.replicate n false ++ (s.S ++ s.RF), CT := s.X ++ s.CT} h hsep hM hQ
    hCC hG hT hH (by simpa [hCT] using hX)
  simp only at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hN, hRF]; omega

theorem pfv_ex_scan69 (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hK : s.K = []) (hN : s.N = List.replicate n true)
    (hX : s.X.length ≤ n) (hS : s.S.length ≤ n) :
    ExecLe (pfv_scanS 6 9) s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.S rows (List.replicate n false ++ s.X))}.st)
      (5 * s.M.length + 30 * n + hv_Tsc n rows + 30) := by
  have h1 := hv_ex_copy (a := 6) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st6, hv_st15, hv_u15] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with RF := s.X ++ s.RF}.st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := pfv_ex_fsL n {s with RF := s.X ++ s.RF, K := s.N ++ s.K} (by simp [hN, hK])
  simp only at h3
  have h4 := hv_ex_copy (a := 9) (b := 16) (by decide) (by decide) (by decide)
    {s with K := [], RF := List.replicate n false ++ (s.X ++ s.RF)}.st (by simpa)
  simp only [hv_st9, hv_st16, hv_u16] at h4
  have h5 := hv_ex_scanCore rows n
    {s with K := [], RF := List.replicate n false ++ (s.X ++ s.RF), CT := s.S ++ s.CT} h hsep hM hQ
    hCC hG hT hH (by simpa [hCT] using hS)
  simp only at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hN, hRF]; omega

/-- No `pos` entry of the pair matrix `rows.drop n` joins `S` and `X` (in either direction). -/
def pfv_pairB (rows : List (List SatSym)) (n : ℕ) (X S : Str) : Bool :=
  !(hv_goS X rows (List.replicate n false ++ S) || hv_goS S rows (List.replicate n false ++ X))

def pfv_pairC : Cmd :=
  .seq (pfv_scanS 9 6) (.seq (pfv_scanS 6 9) (.pop 14 .skip (.halt false) (.halt false)))

theorem pfv_ex_pairC (rows : List (List SatSym)) (n : ℕ) (s : hv_HS)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = []) (hRF : s.RF = [])
    (hCT : s.CT = []) (hK : s.K = []) (hN : s.N = List.replicate n true)
    (hX : s.X.length ≤ n) (hS : s.S.length ≤ n) :
    ExecLe pfv_pairC s.st (if pfv_pairB rows n s.X s.S then .norm s.st else .halt false)
      (10 * s.M.length + 60 * n + 2 * hv_Tsc n rows + 62) := by
  have h1 := pfv_ex_scan96 rows n s false hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl])
    hRF hCT hK hN hX hS
  have h2 := pfv_ex_scan69 rows n
    {s with H := CookLevin.fl (false || hv_goS s.X rows (List.replicate n false ++ s.S))}
    (false || hv_goS s.X rows (List.replicate n false ++ s.S)) hsep hM hQ hCC hG hT rfl hRF
    hCT hK hN hX hS
  simp only at h2
  unfold pfv_pairB
  cases hb : (hv_goS s.X rows (List.replicate n false ++ s.S) ||
      hv_goS s.S rows (List.replicate n false ++ s.X))
  · refine (h1.seq_norm (h2.seq_norm (ExecLe.pop_nil ?_ (ExecLe.skip _)))).cast ?_ (by omega)
    · simp [Bool.false_or, hb, CookLevin.fl]
    · simp only [Bool.not_false, if_true]; congr 1; cases s; simp_all [CookLevin.fl]
  · refine (h1.seq_norm (h2.seq_norm (ExecLe.pop_cons (b := true) (s := []) ?_
      (ExecLe.halt false _)))).cast (by simp) (by omega)
    simp [Bool.false_or, hb, CookLevin.fl]

/-! ## One step of the main loop -/

def pfv_body : Cmd := .seq pfv_pairC dv_body

theorem pfv_ex_body (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : hv_Inv rows n s) :
    ExecLe pfv_body s.st
      (if pfv_pairB rows n s.X s.S && (hv_permOk s.X s.S && dv_edgeB rows s.X (hv_tk n s.R)) then
        .norm {s with R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S}.st
      else .halt false) (2 * hv_Tb n s.M.length (hv_Tsc n rows)) := by
  have h1 := pfv_ex_pairC rows n s hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT hi.hH hi.hRF hi.hCT
    hi.hK hi.hN (by rw [hi.hX]) (by rw [hi.hS])
  have h2 := dv_ex_body rows n hsep s hi
  by_cases hp : pfv_pairB rows n s.X s.S = true
  · rw [if_pos hp] at h1
    rw [hp, Bool.true_and]
    refine (h1.seq_norm h2).cast rfl ?_
    simp only [hv_Tb]; omega
  · rw [if_neg hp] at h1
    rw [Bool.eq_false_iff.mpr hp, Bool.false_and, if_neg (by simp)]
    exact (ExecLe.seq_halt h1).cast rfl (by simp only [hv_Tb]; omega)

/-! ## The main loop -/

/-- The last iteration: the pair check, the permutation check and the bit `|P|`; accept. -/
def pfv_finB : Cmd := .seq pfv_pairC lpv_finB

def pfv_mainL : Cmd := .loop (.pop 5 pfv_finB pfv_body pfv_body)

/-- What the main loop computes (`k`: the remaining ordinary iterations, `t`: the last vertex). -/
def pfv_mainF (rows : List (List SatSym)) (n t : ℕ) : ℕ → Str → Str → Str → Bool
  | 0, _, X, S => pfv_pairB rows n X S && (hv_permOk X S && X.getD t false)
  | k + 1, R, X, S => pfv_pairB rows n X S && (hv_permOk X S && dv_edgeB rows X (hv_tk n R)) &&
      pfv_mainF rows n t k (R.drop n) (hv_tk n R) (hv_orV X S)

theorem pfv_ex_finB (rows : List (List SatSym)) (n t : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : hv_Inv rows n s) (hP : s.P = List.replicate t true) :
    ExecLe pfv_finB s.st (.halt (pfv_mainF rows n t 0 s.R s.X s.S))
      (hv_Tb n s.M.length (hv_Tsc n rows) + 19 * n + 3 * t + 21) := by
  have h0 := pfv_ex_pairC rows n s hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT hi.hH hi.hRF hi.hCT
    hi.hK hi.hN (by rw [hi.hX]) (by rw [hi.hS])
  have h1 := hv_ex_permC s hi.hXC hi.hF hi.hT (by rw [hi.hS, hi.hX])
  have hfin : ExecLe lpv_finB s.st (.halt (hv_permOk s.X s.S && s.X.getD t false))
      (12 * s.X.length + 10 + (7 * s.X.length + 3 * t + 10 + 1)) := by
    simp only [lpv_finB]
    cases hc : hv_permOk s.X s.S
    · rw [hc] at h1
      exact (ExecLe.seq_halt h1).cast (by simp) (by omega)
    · rw [hc, if_pos rfl] at h1
      have h2 := lpv_ex_cb t {s with S := hv_orV s.X s.S} hP hi.hXC hi.hT
      simp only at h2
      cases hb : s.X.getD t false
      · rw [hb] at h2
        exact (h1.seq_norm (ExecLe.seq_halt h2)).cast (by simp) (by omega)
      · rw [hb, if_pos rfl] at h2
        exact (h1.seq_norm (h2.seq_norm (ExecLe.halt true _))).cast (by simp) le_rfl
  simp only [pfv_mainF, pfv_finB]
  by_cases hp : pfv_pairB rows n s.X s.S = true
  · rw [if_pos hp] at h0
    rw [hp, Bool.true_and]
    refine (h0.seq_norm hfin).cast rfl ?_
    simp only [hv_Tb, hi.hX]; omega
  · rw [if_neg hp] at h0
    rw [Bool.eq_false_iff.mpr hp, Bool.false_and]
    exact (ExecLe.seq_halt h0).cast rfl (by simp only [hv_Tb]; omega)

theorem pfv_ex_mainL (rows : List (List SatSym)) (n t : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), hv_Inv rows n s → s.I = List.replicate k true →
    s.P = List.replicate t true →
    ExecLe pfv_mainL s.st (.halt (pfv_mainF rows n t k s.R s.X s.S))
      ((k + 1) * (2 * hv_Tb n s.M.length (hv_Tsc n rows) + 1) + 20 * n + 3 * t + 30)
  | 0, s, hi, hI, hP => by
    have hfin := pfv_ex_finB rows n t hsep s hi hP
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) hfin)).cast rfl ?_
    simp only [hv_Tb]; omega
  | k + 1, s, hi, hI, hP => by
    have hb := pfv_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [pfv_mainF]
    by_cases hc : (pfv_pairB rows n s.X s.S &&
        (hv_permOk s.X s.S && dv_edgeB rows s.X (hv_tk n s.R))) = true
    · rw [if_pos hc] at hb
      have hi' : hv_Inv rows n
          {s with I := List.replicate k true, R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S} := by
        obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := pfv_ex_mainL rows n t hsep k _ hi' rfl hP
      simp only at ih
      rw [hc, Bool.true_and]
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast rfl ?_
      simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      rw [Bool.eq_false_iff.mpr hc, Bool.false_and]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

end Pnp.Karp.PathForb
