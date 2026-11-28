import Pnp.Karp.IsoTree
import Pnp.Karp.MaxLeafVer

/-!
# ISOMORPHIC SPANNING TREE ∈ NP: the building blocks of the verifier

The verifier (`Pnp/Karp/IsoTreeVerB.lean`) works on the record `hv_HS` of the HAMILTONIAN CYCLE
verifier (`Pnp/Karp/HamVer.lean`) with the matrix `M = enc rest` (rows `rest` of the instance
`hr :: rest`: the graph `G` in the rows `< n`, the tree `T` in the rows `n, n + 1, …`).

New commands:
* `isv_nL`: unary `n` from the header bits;
* `isv_sh67`, `isv_sh76`: scans with the row flags shifted by `n` (rows of `T`);
  `isv_edgeT` / `isv_negT`: halt `false` unless / if some `T`-edge joins `X` and `Y`;
* `isv_mnC`: `Y := S ∖ Z` (`isv_mn`);
* `isv_lkL`: look up the blocks selected by `XC` in a block list on top of the certificate
  (`isv_lkZ`);
* `isv_fL`: read `n` blocks (the bijection), check them to be a permutation, keep them in `Z`.
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.SubsetSum Pnp.Karp.DegTree

/-! ## Unary `n` from the header -/

def isv_nL : Cmd := .loop (.pop 2 .brk (.push 4 true) (.push 4 true))

theorem isv_ex_nL : ∀ (P : Str) (s : hv_HS), s.P = P →
    ExecLe isv_nL s.st (.norm {s with P := [], N := List.replicate P.length true ++ s.N}.st)
      (2 * P.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by cases s; simp_all) (by simp)
  | b :: P, s, h => by
    have ih := isv_ex_nL P {s with P := P, N := true :: s.N} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := b) (s := P) (by simp [h])
      (by cases b <;> exact (ExecLe.push 4 true _).cast (by simp) le_rfl)) ih).cast ?_
      (by simp; omega)
    simp [List.replicate_succ']

/-! ## Shifted scans -/

def isv_fs15 : Cmd := .loop (.pop 11 .brk (.push 15 false) (.push 15 false))

theorem isv_ex_fs15 : ∀ (k : ℕ) (s : hv_HS), s.K = List.replicate k true →
    ExecLe isv_fs15 s.st (.norm {s with K := [], RF := List.replicate k false ++ s.RF}.st)
      (2 * k + 2)
  | 0, s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simp [h]) (ExecLe.brk _))).cast
      (by cases s; simp_all) (by omega)
  | k + 1, s, h => by
    have ih := isv_ex_fs15 k {s with K := List.replicate k true, RF := false :: s.RF} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
      (by simp [h, List.replicate_succ]) ((ExecLe.push 15 false _).cast (by simp) le_rfl))
      ih).cast ?_ (by omega)
    simp [List.replicate_succ']

def isv_sh67 : Cmd :=
  .seq (copyVia 6 15 10) (.seq (copyVia 4 11 10) (.seq isv_fs15 (.seq (copyVia 7 16 10)
    hv_scanCore)))

def isv_sh76 : Cmd :=
  .seq (copyVia 7 15 10) (.seq (copyVia 4 11 10) (.seq isv_fs15 (.seq (copyVia 6 16 10)
    hv_scanCore)))

/-- Cost of a shifted scan. -/
def isv_Tsh (n Lm Ts : ℕ) : ℕ := 5 * Lm + 40 * n + Ts + 40

theorem isv_ex_sh67 (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hN : s.N = List.replicate n true)
    (hK : s.K = []) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ n) (hY : s.Y.length ≤ n) :
    ExecLe isv_sh67 s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.Y rows (List.replicate n false ++ s.X))}.st)
      (isv_Tsh n s.M.length (hv_Tsc (2 * n) rows)) := by
  have h1 := hv_ex_copy (a := 6) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st6, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with RF := s.X}.st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := isv_ex_fs15 n {s with RF := s.X, K := s.N ++ s.K} (by simp [hN, hK])
  simp only at h3
  have h4 := hv_ex_copy (a := 7) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := List.replicate n false ++ s.X, K := []}.st (by simpa)
  simp only [hv_st7, hv_st16, hv_u16] at h4
  have h5 := hv_ex_scanCore rows (2 * n)
    {s with RF := List.replicate n false ++ s.X, K := [], CT := s.Y ++ s.CT} h hsep hM hQ hCC hG hT
    hH (by simp [hCT]; omega)
  simp only at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hN, isv_Tsh]; omega

theorem isv_ex_sh76 (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hN : s.N = List.replicate n true)
    (hK : s.K = []) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ n) (hY : s.Y.length ≤ n) :
    ExecLe isv_sh76 s.st
      (.norm {s with H := CookLevin.fl (h || hv_goS s.X rows (List.replicate n false ++ s.Y))}.st)
      (isv_Tsh n s.M.length (hv_Tsc (2 * n) rows)) := by
  have h1 := hv_ex_copy (a := 7) (b := 15) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with RF := s.Y}.st (by simpa)
  simp only [hv_st4, hv_st11, hv_u11] at h2
  have h3 := isv_ex_fs15 n {s with RF := s.Y, K := s.N ++ s.K} (by simp [hN, hK])
  simp only at h3
  have h4 := hv_ex_copy (a := 6) (b := 16) (by decide) (by decide) (by decide)
    {s with RF := List.replicate n false ++ s.Y, K := []}.st (by simpa)
  simp only [hv_st6, hv_st16, hv_u16] at h4
  have h5 := hv_ex_scanCore rows (2 * n)
    {s with RF := List.replicate n false ++ s.Y, K := [], CT := s.X ++ s.CT} h hsep hM hQ hCC hG hT
    hH (by simp [hCT]; omega)
  simp only at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hN, isv_Tsh]; omega

/-- Some entry `pos` in a row `n + u` (a row of `T`) joins `X` and `Y`. -/
def isv_eT (rows : List (List SatSym)) (n : ℕ) (X Y : Str) : Bool :=
  hv_goS Y rows (List.replicate n false ++ X) || hv_goS X rows (List.replicate n false ++ Y)

def isv_edgeT : Cmd := .seq (.seq isv_sh67 isv_sh76) (.pop 14 (.halt false) (.halt false) .skip)
def isv_negT : Cmd := .seq (.seq isv_sh67 isv_sh76) (.pop 14 .skip (.halt false) (.halt false))

structure isv_ScI (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hM : s.M = enc rows
  hN : s.N = List.replicate n true
  hK : s.K = []
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hT : s.T = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hX : s.X.length ≤ n
  hY : s.Y.length ≤ n

theorem isv_ex_two (rows : List (List SatSym)) (n : ℕ) (s : hv_HS)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hi : isv_ScI rows n s) :
    ExecLe (.seq isv_sh67 isv_sh76) s.st
      (.norm {s with H := CookLevin.fl (isv_eT rows n s.X s.Y)}.st)
      (2 * isv_Tsh n s.M.length (hv_Tsc (2 * n) rows)) := by
  obtain ⟨hM, hN, hK, hQ, hCC, hG, hT, hH, hRF, hCT, hX, hY⟩ := hi
  have h1 := isv_ex_sh67 rows n s false hsep hM hN hK hQ hCC hG hT (by simp [hH, CookLevin.fl])
    hRF hCT hX hY
  have h2 := isv_ex_sh76 rows n
    {s with H := CookLevin.fl (false || hv_goS s.Y rows (List.replicate n false ++ s.X))} _ hsep
    hM hN hK hQ hCC hG hT rfl hRF hCT hX hY
  simp only at h2
  refine (h1.seq_norm h2).cast ?_ (by omega)
  simp [isv_eT]

theorem isv_ex_edgeT (rows : List (List SatSym)) (n : ℕ) (s : hv_HS)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hi : isv_ScI rows n s) :
    ExecLe isv_edgeT s.st (if isv_eT rows n s.X s.Y then .norm s.st else .halt false)
      (2 * isv_Tsh n s.M.length (hv_Tsc (2 * n) rows) + 2) := by
  have h12 := isv_ex_two rows n s hsep hi
  have hH := hi.hH
  unfold isv_edgeT
  cases hb : isv_eT rows n s.X s.Y
  · rw [hb] at h12
    exact (h12.seq_norm (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _))).cast
      (by simp) (by omega)
  · rw [hb] at h12
    refine (h12.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (ExecLe.skip _))).cast ?_ (by omega)
    simp only [if_true, hv_u14]; congr 1; cases s; simp_all

theorem isv_ex_negT (rows : List (List SatSym)) (n : ℕ) (s : hv_HS)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hi : isv_ScI rows n s) :
    ExecLe isv_negT s.st (if isv_eT rows n s.X s.Y then .halt false else .norm s.st)
      (2 * isv_Tsh n s.M.length (hv_Tsc (2 * n) rows) + 2) := by
  have h12 := isv_ex_two rows n s hsep hi
  have hH := hi.hH
  unfold isv_negT
  cases hb : isv_eT rows n s.X s.Y
  · rw [hb] at h12
    refine (h12.seq_norm (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.skip _))).cast ?_
      (by omega)
    simp only [Bool.false_eq_true, if_false]; congr 1; cases s; simp_all [CookLevin.fl]
  · rw [hb] at h12
    exact (h12.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (ExecLe.halt false _))).cast (by simp) (by omega)

/-! ## Set difference -/

/-- The bits of `S` not set in `D`. -/
def isv_mn : Str → Str → Str
  | [], _ => []
  | x :: X, D => (x && !(D.headD false)) :: isv_mn X D.tail

theorem isv_length_mn : ∀ (X D : Str), (isv_mn X D).length = X.length
  | [], _ => rfl
  | x :: X, D => by simp [isv_mn, isv_length_mn X]

def isv_mnL : Cmd := .loop (.pop 12 .brk
  (.pop 17 (.push 10 false) (.push 10 false) (.push 10 false))
  (.pop 17 (.push 10 true) (.push 10 true) (.push 10 false)))

theorem isv_ex_mnL : ∀ (X : Str) (s : hv_HS), s.XC = X →
    ExecLe isv_mnL s.st
      (.norm {s with XC := [], CC := s.CC.drop X.length, T := (isv_mn X s.CC).reverse ++ s.T}.st)
      (4 * X.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by cases s; simp_all [isv_mn]) (by simp)
  | x :: X, s, h => by
    have hb : ExecLe (if x = true then
        Cmd.pop 17 (.push 10 true) (.push 10 true) (.push 10 false)
        else Cmd.pop 17 (.push 10 false) (.push 10 false) (.push 10 false)) {s with XC := X}.st
        (.norm {s with XC := X, CC := s.CC.tail, T := (x && !(s.CC.headD false)) :: s.T}.st) 2 := by
      cases x
      · refine (hv_pop3 ((ExecLe.push 10 false _).cast ?_ le_rfl)).cast rfl le_rfl
        simp
      · rcases hC : s.CC with _ | ⟨_ | _, C'⟩
        · exact (ExecLe.pop_nil (by simp [hC]) (ExecLe.push 10 true _)).cast
            (by simp [hC]) (by omega)
        · exact (ExecLe.pop_cons (b := false) (s := C') (by simp [hC])
            (ExecLe.push 10 true _)).cast (by simp) (by omega)
        · exact (ExecLe.pop_cons (b := true) (s := C') (by simp [hC])
            (ExecLe.push 10 false _)).cast (by simp) (by omega)
    have ih := isv_ex_mnL X {s with XC := X, CC := s.CC.tail, T := (x && !(s.CC.headD false)) :: s.T} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := x) (s := X) (by simp [h])
      (by simpa using hb)) ih).cast ?_ (by simp; omega)
    simp [isv_mn, List.drop_tail]

def isv_mnC : Cmd :=
  .seq (copyVia 9 12 10) (.seq (copyVia 8 17 10) (.seq isv_mnL (.seq (drain 17) (move 10 7))))

theorem isv_ex_mnC (s : hv_HS) (hXC : s.XC = []) (hCC : s.CC = []) (hT : s.T = [])
    (hY : s.Y = []) :
    ExecLe isv_mnC s.st (.norm {s with Y := isv_mn s.S s.Z}.st)
      (13 * s.S.length + 7 * s.Z.length + 20) := by
  cases s with
  | mk R M P Q N I X Y Z S T K XC F H RF CT CC G => ?_
  simp only at hXC hCC hT hY ⊢
  subst hXC hCC hT hY
  set s : hv_HS := ⟨R, M, P, Q, N, I, X, [], Z, S, [], K, [], F, H, RF, CT, [], G⟩ with hs
  have h1 := hv_ex_copy (a := 9) (b := 12) (by decide) (by decide) (by decide) s.st rfl
  simp only [hv_st9, hv_st12, hv_u12, List.append_nil] at h1
  have h2 := hv_ex_copy (a := 8) (b := 17) (by decide) (by decide) (by decide)
    {s with XC := S}.st rfl
  simp only [hv_st8, hv_st17, hv_u17, List.append_nil] at h2
  have h3 := isv_ex_mnL S {s with XC := S, CC := Z} rfl
  simp only at h3
  have h4 := hv_ex_drain 17 {s with XC := [], CC := Z.drop S.length, T := (isv_mn S Z).reverse}.st
  simp only [hv_st17, hv_u17] at h4
  have h5 := exec_move (a := 10) (b := 7) (by decide) _
    {s with XC := [], CC := [], T := (isv_mn S Z).reverse}.st rfl
  simp only [hv_st10, hv_st7, hv_u10, hv_u7, List.append_nil, List.reverse_reverse] at h5
  simp only [hs, List.append_nil] at h1 h2 h3 h4 h5 ⊢
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (ExecLe.of h5))))).cast rfl ?_
  simp [isv_length_mn]; omega

/-! ## Looking up blocks -/

/-- The blocks of `R` selected by `sel` (in reverse order), on top of `Z`. -/
def isv_lkZ (n : ℕ) : Str → Str → Str → Str
  | [], _, Z => Z
  | b :: sel, R, Z => isv_lkZ n sel (R.drop n) (if b then hv_tk n R ++ Z else Z)

def isv_lkB : Cmd := .pop 12 .brk (.seq hv_takeN (drain 7)) (.seq hv_takeN (hv_mvo 7 8))
def isv_lkL : Cmd := .loop isv_lkB

theorem isv_ex_lkL (n : ℕ) : ∀ (sel : Str) (s : hv_HS), s.XC = sel →
    s.N = List.replicate n true → s.K = [] → s.T = [] → s.Y = [] →
    ExecLe isv_lkL s.st
      (.norm {s with XC := [], R := s.R.drop (sel.length * n), Z := isv_lkZ n sel s.R s.Z}.st)
      (sel.length * (16 * n + 16) + 2)
  | [], s, h, _, _, _, _ => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h)
      (ExecLe.brk _))).cast (by cases s; simp_all [isv_lkZ]) (by simp)
  | b :: sel, s, h, hN, hK, hT, hY => by
    have h1 := hv_ex_takeN n {s with XC := sel} hN hK hT hY
    simp only at h1
    have hb : ExecLe (if b = true then Cmd.seq hv_takeN (hv_mvo 7 8)
        else Cmd.seq hv_takeN (drain 7)) {s with XC := sel}.st
        (.norm {s with XC := sel, R := s.R.drop n, Z := if b then hv_tk n s.R ++ s.Z else s.Z}.st) (16 * n + 15) := by
      cases b
      · have h2 := hv_ex_drain 7 {s with XC := sel, R := s.R.drop n, Y := hv_tk n s.R}.st
        simp only [hv_st7, hv_u7] at h2
        refine (h1.seq_norm h2).cast ?_ (by simp [hv_length_tk]; omega)
        simp only [Bool.false_eq_true, if_false]; congr 1; cases s; simp_all
      · have h2 := hv_ex_mvo (a := 7) (b := 8) (by decide) (by decide) (by decide)
          {s with XC := sel, R := s.R.drop n, Y := hv_tk n s.R}.st (by simpa)
        simp only [hv_st7, hv_st8, hv_u7, hv_u8] at h2
        refine (h1.seq_norm h2).cast ?_ (by simp [hv_length_tk]; omega)
        simp only [if_true]; congr 1; cases s; simp_all
    have ih := isv_ex_lkL n sel {s with XC := sel, R := s.R.drop n, Z := if b then hv_tk n s.R ++ s.Z else s.Z} rfl hN hK hT hY
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := b) (s := sel) (by simp [h])
      (by simpa using hb)) ih).cast ?_
      (by simp only [List.length_cons]; nlinarith)
    simp only [isv_lkZ, List.drop_drop, List.length_cons]
    rw [show n + sel.length * n = (sel.length + 1) * n by ring]

/-! ## Reading the bijection -/

def isv_fB : Cmd := .seq hv_takeN (.seq (hv_mvo 7 6) (.seq hv_permC (move 6 8)))
def isv_fL : Cmd := .loop (.pop 5 .brk isv_fB isv_fB)

/-- The permutation checks of `k` blocks of `n` bits. -/
def isv_fF (n : ℕ) : ℕ → Str → Str → Bool
  | 0, _, _ => true
  | k + 1, R, S => hv_permOk (hv_tk n R) S && isv_fF n k (R.drop n) (hv_orV (hv_tk n R) S)

/-- The seen vector after `k` blocks. -/
def isv_fS (n : ℕ) : ℕ → Str → Str → Str
  | 0, _, S => S
  | k + 1, R, S => isv_fS n k (R.drop n) (hv_orV (hv_tk n R) S)

theorem isv_length_fS (n : ℕ) : ∀ (k : ℕ) (R S : Str), S.length = n → (isv_fS n k R S).length = n
  | 0, _, _, h => h
  | k + 1, R, S, h => isv_length_fS n k _ _ (by simp [hv_length_orV, hv_length_tk])

theorem isv_ex_fB (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) (hY : s.Y = []) (hX : s.X = []) (hXC : s.XC = []) (hF : s.F = [])
    (hS : s.S.length = n) :
    ExecLe isv_fB s.st (if hv_permOk (hv_tk n s.R) s.S then
      .norm {s with R := s.R.drop n, S := hv_orV (hv_tk n s.R) s.S, Z := (hv_tk n s.R).reverse ++ s.Z}.st else .halt false) (30 * n + 30) := by
  cases s with
  | mk R M P Q N I X Y Z S T K XC F H RF CT CC G => ?_
  simp only at hN hK hT hY hX hXC hF hS ⊢
  subst hN hK hT hY hX hXC hF
  set s : hv_HS := ⟨R, M, P, Q, List.replicate n true, I, [], [], Z, S, [], [], [], [], H, RF, CT, CC, G⟩ with hs
  have h1 := hv_ex_takeN n s rfl rfl rfl rfl
  have h2 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s with R := R.drop n, Y := hv_tk n R}.st rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil] at h2
  have h3 := hv_ex_permC {s with R := R.drop n, Y := [], X := hv_tk n R} rfl rfl rfl
    (by simp [s, hS, hv_length_tk])
  simp only at h3
  unfold isv_fB
  by_cases hp : hv_permOk (hv_tk n R) S = true
  · rw [if_pos hp] at h3 ⊢
    have h4 := exec_move (a := 6) (b := 8) (by decide) _
      {s with R := R.drop n, Y := [], X := hv_tk n R, S := hv_orV (hv_tk n R) S}.st rfl
    simp only [hv_st6, hv_st8, hv_u6, hv_u8] at h4
    simp only [hs, List.append_nil] at h1 h2 h3 h4 ⊢
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.of h4)))).cast rfl ?_
    simp [hv_length_tk]; omega
  · rw [if_neg hp] at h3 ⊢
    simp only [hs, List.append_nil] at h1 h2 h3 ⊢
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl
      (by simp [hv_length_tk]; omega)

theorem isv_ex_fL (n : ℕ) : ∀ (k : ℕ) (s : hv_HS), s.I = List.replicate k true →
    s.N = List.replicate n true → s.K = [] → s.T = [] → s.Y = [] → s.X = [] → s.XC = [] →
    s.F = [] → s.S.length = n →
    ExecLe isv_fL s.st (if isv_fF n k s.R s.S then
      .norm {s with I := [], R := s.R.drop (k * n), S := isv_fS n k s.R s.S, Z := (hv_tk (k * n) s.R).reverse ++ s.Z}.st else .halt false) (k * (30 * n + 31) + 2)
  | 0, s, hI, _, _, _, _, _, _, _, _ => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI)
      (ExecLe.brk _))).cast (by simp only [isv_fF, if_true]; cases s; simp_all [isv_fS, hv_tk])
      (by simp)
  | k + 1, s, hI, hN, hK, hT, hY, hX, hXC, hF, hS => by
    have hb := isv_ex_fB n {s with I := List.replicate k true} hN hK hT hY hX hXC hF hS
    simp only at hb
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe isv_fB {s with I := List.replicate k true}.st r T →
        ExecLe (.pop 5 .brk isv_fB isv_fB) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using h)
    by_cases hp : hv_permOk (hv_tk n s.R) s.S = true
    · rw [if_pos hp] at hb
      have e : isv_fF n (k + 1) s.R s.S = isv_fF n k (s.R.drop n) (hv_orV (hv_tk n s.R) s.S) := by
        simp [isv_fF, hp]
      have ih := isv_ex_fL n k {s with I := List.replicate k true, R := s.R.drop n, S := hv_orV (hv_tk n s.R) s.S, Z := (hv_tk n s.R).reverse ++ s.Z} rfl hN hK hT hY hX
        hXC hF (by simp [hv_length_orV, hv_length_tk])
      simp only at ih
      rw [e]
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ (by nlinarith)
      split_ifs
      · congr 1
        simp only [isv_fS, List.drop_drop, Nat.succ_mul, Nat.add_comm (k * n) n,
          dcv_tk_add n (k * n), List.reverse_append, List.append_assoc]
      · rfl
    · rw [if_neg hp] at hb
      have e : isv_fF n (k + 1) s.R s.S = false := by simp [isv_fF, hp]
      rw [e]
      exact (ExecLe.loop_halt (hpre _ _ hb)).cast (by simp) (by nlinarith)


/-! ## Bit counts -/

theorem isv_orV_nil : ∀ X : Str, hv_orV X [] = X
  | [] => rfl
  | x :: X => by simp [hv_orV, isv_orV_nil X]

theorem isv_length_lkZ (n : ℕ) : ∀ (sel R Z : Str),
    (isv_lkZ n sel R Z).length = sel.count true * n + Z.length
  | [], _, _ => by simp [isv_lkZ]
  | b :: sel, R, Z => by
    rw [isv_lkZ, isv_length_lkZ n sel]
    cases b <;> simp [hv_length_tk, List.count_cons] <;> ring

theorem isv_zok_true : ∀ (X S : Str), hv_zok X S true = true → X.count true = 0
  | [], _, _ => rfl
  | false :: X, S, h => by simpa [hv_zok] using isv_zok_true X S.tail h
  | true :: X, S, h => by simp [hv_zok] at h

theorem isv_zok_false : ∀ (X S : Str), hv_zok X S false = true → X.count true ≤ 1
  | [], _, _ => by simp
  | false :: X, S, h => by simpa [hv_zok] using isv_zok_false X S.tail h
  | true :: X, S, h => by
    simp only [hv_zok, Bool.not_false, Bool.and_true, Bool.and_eq_true] at h
    have := isv_zok_true X S.tail h.2
    simp [List.count_cons, this]

theorem isv_anyT_count : ∀ X : Str, hv_anyT X = true → 1 ≤ X.count true
  | [], h => by simp [hv_anyT] at h
  | x :: X, h => by
    cases x
    · simpa [hv_anyT] using isv_anyT_count X (by simpa [hv_anyT] using h)
    · simp [List.count_cons]

theorem isv_permOk_count (X S : Str) (h : hv_permOk X S = true) : X.count true = 1 := by
  simp only [hv_permOk, Bool.and_eq_true] at h
  have := isv_zok_false X S h.1
  have := isv_anyT_count X h.2
  omega

/-! ## The two lookups of a step -/

def isv_lkD : Cmd := .seq (copyVia 8 12 10) (.seq (drain 8) (.seq (copyVia 2 0 10) isv_lkL))
def isv_lkA : Cmd := .seq (copyVia 6 12 10) (.seq (drain 6) (.seq (copyVia 2 0 10) isv_lkL))

theorem isv_drop_F (n : ℕ) (F R : Str) (hF : F.length = n * n) : (F ++ R).drop (n * n) = R := by
  rw [← hF, List.drop_left]

theorem isv_ex_lkD (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) (hY : s.Y = []) (hXC : s.XC = []) (hP : s.P.length = n * n)
    (hZ : s.Z.length = n) :
    ExecLe isv_lkD s.st (.norm {s with Z := isv_lkZ n s.Z (s.P ++ s.R) []}.st)
      (n * (16 * n + 16) + 5 * (n * n) + 7 * n + 12) := by
  cases s with
  | mk R M P Q N I X Y Z S T K XC F H RF CT CC G => ?_
  simp only at hN hK hT hY hXC hP hZ ⊢
  subst hN hK hT hY hXC
  set s : hv_HS := ⟨R, M, P, Q, List.replicate n true, I, X, [], Z, S, [], [], [], F, H, RF, CT, CC, G⟩ with hs
  have h1 := hv_ex_copy (a := 8) (b := 12) (by decide) (by decide) (by decide) s.st rfl
  simp only [hv_st8, hv_st12, hv_u12, List.append_nil] at h1
  have h2 := hv_ex_drain 8 {s with XC := Z}.st
  simp only [hv_st8, hv_u8] at h2
  have h3 := hv_ex_copy (a := 2) (b := 0) (by decide) (by decide) (by decide)
    {s with XC := Z, Z := []}.st rfl
  simp only [hv_st2, hv_st0, hv_u0] at h3
  have h4 := isv_ex_lkL n Z {s with XC := Z, Z := [], R := P ++ R} rfl rfl rfl rfl rfl
  simp only [hZ, isv_drop_F n P R hP] at h4
  simp only [hs, List.append_nil] at h1 h2 h3 h4 ⊢
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
  rw [hZ, hP]; omega

theorem isv_ex_lkA (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) (hY : s.Y = []) (hXC : s.XC = []) (hP : s.P.length = n * n)
    (hX : s.X.length = n) :
    ExecLe isv_lkA s.st (.norm {s with X := [], Z := isv_lkZ n s.X (s.P ++ s.R) s.Z}.st)
      (n * (16 * n + 16) + 5 * (n * n) + 7 * n + 12) := by
  cases s with
  | mk R M P Q N I X Y Z S T K XC F H RF CT CC G => ?_
  simp only at hN hK hT hY hXC hP hX ⊢
  subst hN hK hT hY hXC
  set s : hv_HS := ⟨R, M, P, Q, List.replicate n true, I, X, [], Z, S, [], [], [], F, H, RF, CT, CC, G⟩ with hs
  have h1 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide) s.st rfl
  simp only [hv_st6, hv_st12, hv_u12, List.append_nil] at h1
  have h2 := hv_ex_drain 6 {s with XC := X}.st
  simp only [hv_st6, hv_u6] at h2
  have h3 := hv_ex_copy (a := 2) (b := 0) (by decide) (by decide) (by decide)
    {s with XC := X, X := []}.st rfl
  simp only [hv_st2, hv_st0, hv_u0] at h3
  have h4 := isv_ex_lkL n X {s with XC := X, X := [], R := P ++ R} rfl rfl rfl rfl rfl
  simp only [hX, isv_drop_F n P R hP] at h4
  simp only [hs, List.append_nil] at h1 h2 h3 h4 ⊢
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
  rw [hX, hP]; omega

end Pnp.Karp.IsoTree
