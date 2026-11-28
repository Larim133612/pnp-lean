import Pnp.Karp.DegTree
import Pnp.Karp.HPathVer
import Pnp.Karp.TspVer

/-!
# DEGREE-CONSTRAINED SPANNING TREE ∈ NP: the verifier program

The verifier decides the bit code of an instance `w` (rows `kr :: M`, `K = |kr|`,
`n = |M|`, `Pnp/Karp/DegTree.lean`) and a certificate `y`.  The certificate is read as a block
`B_0` of `n` bits (the root `σ₀`), followed, for each `i = 1, …, n - 1`, by two *slot blocks*
`A_i`, `D_i` of `n K` bits.  Slot `v K + c` (`c < K`) is the `c`-th slot of vertex `v`; the
vertex of a slot block is its compression `dcv_comp` (bit `v` = some bit of chunk `v`).
`A_i` is a slot of `σᵢ`, `D_i` a slot of its parent; all slots must be distinct, which bounds
every degree by `K`.

It reuses the stack layout `hv_HS` and the commands of the HAMILTONIAN CYCLE verifier
(`Pnp/Karp/HamVer.lean`), the check `n = 0` of `Pnp/Karp/HPathVer.lean` and the first-row reader
`tv_frL` of `Pnp/Karp/TspVer.lean`.  Extra stack use: `2` (`P`) a list of length `K`, `8` (`Z`)
the slot seen vector `SS`; `dcv_permC8` is `hv_permC` with stacks `8` and `9` swapped.

Per step (`dcv_body`): read `A` compressing it (`dcv_cmp`: raw bits to `X`, compression to `Y`);
check `A` against `SS` and add it; park the compression in `Q`; the same for `D`
(compression `P_i` stays in `Y`); restore `X` (vertex `σᵢ`); check that `P_i` hits the seen
vector `S` (`dcv_hitC`: the parent is earlier); check `X` against `S` and add it (`hv_permC`);
check the edge `X`–`Y` (`hv_edgeC`).
-/

namespace Pnp.Karp.DegTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Knapsack Pnp.Karp.Tsp Pnp.Karp.SubsetSum

/-! ## Compression of a slot block -/

/-- The first `m` chunks of `K` bits of `R`. -/
def dcv_raw : ℕ → ℕ → Str → Str
  | 0, _, _ => []
  | m + 1, K, R => hv_tk K R ++ dcv_raw m K (R.drop K)

/-- Bit `v`: some bit of chunk `v` (of `K` bits) of `R` is set. -/
def dcv_comp : ℕ → ℕ → Str → Str
  | 0, _, _ => []
  | m + 1, K, R => hv_anyT (hv_tk K R) :: dcv_comp m K (R.drop K)

theorem dcv_length_comp : ∀ (m K : ℕ) (R : Str), (dcv_comp m K R).length = m
  | 0, _, _ => rfl
  | m + 1, K, R => by simp [dcv_comp, dcv_length_comp m]

theorem dcv_tk_add : ∀ (a b : ℕ) (L : Str), hv_tk (a + b) L = hv_tk a L ++ hv_tk b (L.drop a)
  | 0, b, L => by simp [hv_tk]
  | a + 1, b, L => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [hv_tk, dcv_tk_add a b L.tail, List.cons_append, List.drop_succ_cons]
    cases L <;> simp [hv_tk]

theorem dcv_raw_eq : ∀ (m K : ℕ) (R : Str), dcv_raw m K R = hv_tk (m * K) R
  | 0, _, _ => by simp [dcv_raw, hv_tk]
  | m + 1, K, R => by
    rw [dcv_raw, dcv_raw_eq m K, show (m + 1) * K = K + m * K by ring, dcv_tk_add]

def dcv_ib : Cmd := .pop 0 (.push 15 false) (.push 15 false) (.seq (.push 15 true) hv_setH)
def dcv_iL : Cmd := .loop (.pop 13 .brk dcv_ib dcv_ib)
def dcv_fl : Cmd := .pop 14 (.push 16 false) (.push 16 false) (.push 16 true)
def dcv_ob : Cmd := .seq (copyVia 2 13 10) (.seq dcv_iL dcv_fl)
def dcv_oL : Cmd := .loop (.pop 11 .brk dcv_ob dcv_ob)

/-- Read `n` chunks of `K = |P|` bits: raw bits to `X`, their compression to `Y`. -/
def dcv_cmp : Cmd := .seq (copyVia 4 11 10) (.seq dcv_oL (.seq (move 15 6) (move 16 7)))

theorem dcv_ex_ib (s : hv_HS) (h : Bool) (hH : s.H = CookLevin.fl h) :
    ExecLe dcv_ib s.st (.norm {s with R := s.R.tail, RF := s.R.headD false :: s.RF, H := CookLevin.fl (h || s.R.headD false)}.st) 5 := by
  rcases hR : s.R with _ | ⟨b, R'⟩
  · refine (ExecLe.pop_nil (by simp [hR]) (ExecLe.push 15 false _)).cast ?_ (by omega)
    simp only [hv_st15, hv_u15]; congr 1; cases s; simp_all
  · cases b
    · refine (ExecLe.pop_cons (b := false) (s := R') (by simp [hR])
        (ExecLe.push 15 false _)).cast ?_ (by omega)
      simp only [hv_u0, hv_st15, hv_u15, if_false, Bool.false_eq_true]
      congr 1; cases s; simp_all
    · have hs := hv_ex_setH {s with R := R', RF := true :: s.RF} h hH
      refine (ExecLe.pop_cons (b := true) (s := R') (by simp [hR])
        (((ExecLe.push 15 true _).cast (by simp) le_rfl).seq_norm hs)).cast ?_ (by omega)
      simp

theorem dcv_ex_iL : ∀ (L : Str) (s : hv_HS) (h : Bool), s.F = L → s.H = CookLevin.fl h →
    ExecLe dcv_iL s.st (.norm {s with F := [], R := s.R.drop L.length, RF := (hv_tk L.length s.R).reverse ++ s.RF, H := CookLevin.fl (h || hv_anyT (hv_tk L.length s.R))}.st) (7 * L.length + 2)
  | [], s, h, hF, hH => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hF) (ExecLe.brk _))).cast
      (by simp only [List.length_nil, hv_tk, hv_anyT, Bool.or_false, List.drop_zero,
            List.reverse_nil, List.nil_append]; congr 1; cases s; simp_all) (by simp)
  | b :: L, s, h, hF, hH => by
    have hb := dcv_ex_ib {s with F := L} h hH
    have ih := dcv_ex_iL L {s with F := L, R := s.R.tail, RF := s.R.headD false :: s.RF, H := CookLevin.fl (h || s.R.headD false)} (h || s.R.headD false) rfl rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := b) (s := L) (by simp [hF])
      (by simpa using hb)) ih).cast ?_ (by simp; omega)
    simp [hv_tk, List.drop_tail, hv_anyT, Bool.or_assoc]

theorem dcv_ex_ob (s : hv_HS) (hF : s.F = []) (hT : s.T = []) (hH : s.H = []) :
    ExecLe dcv_ob s.st (.norm {s with R := s.R.drop s.P.length, RF := (hv_tk s.P.length s.R).reverse ++ s.RF, CT := hv_anyT (hv_tk s.P.length s.R) :: s.CT}.st) (12 * s.P.length + 10) := by
  have h1 := hv_ex_copy (a := 2) (b := 13) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st2, hv_st13, hv_u13, hF, List.append_nil] at h1
  have h2 := dcv_ex_iL s.P {s with F := s.P} false rfl (by simp [hH, CookLevin.fl])
  simp only [Bool.false_or] at h2
  set a := hv_anyT (hv_tk s.P.length s.R)
  have h3 : ExecLe dcv_fl {s with F := [], R := s.R.drop s.P.length, RF := (hv_tk s.P.length s.R).reverse ++ s.RF, H := CookLevin.fl a}.st
      (.norm {s with R := s.R.drop s.P.length, RF := (hv_tk s.P.length s.R).reverse ++ s.RF, CT := a :: s.CT}.st) 2 := by
    cases ha : a
    · refine (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.push 16 false _)).cast ?_ le_rfl
      simp only [hv_st16, hv_u16]; congr 1; cases s; simp_all [CookLevin.fl]
    · refine (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
        (ExecLe.push 16 true _)).cast ?_ le_rfl
      simp only [hv_u14, hv_st16, hv_u16, if_true]; congr 1; cases s; simp_all
  exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by omega)

theorem dcv_ex_oL : ∀ (m : ℕ) (s : hv_HS), s.K = List.replicate m true → s.F = [] → s.T = [] →
    s.H = [] →
    ExecLe dcv_oL s.st (.norm {s with K := [], R := s.R.drop (m * s.P.length), RF := (dcv_raw m s.P.length s.R).reverse ++ s.RF, CT := (dcv_comp m s.P.length s.R).reverse ++ s.CT}.st) (m * (12 * s.P.length + 11) + 2)
  | 0, s, hK, _, _, _ => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hK) (ExecLe.brk _))).cast
      (by simp only [dcv_raw, dcv_comp, zero_mul, List.drop_zero, List.reverse_nil,
            List.nil_append]; congr 1; cases s; simp_all) (by simp)
  | m + 1, s, hK, hF, hT, hH => by
    have hb := dcv_ex_ob {s with K := List.replicate m true} hF hT hH
    simp only at hb
    have ih := dcv_ex_oL m {s with K := List.replicate m true, R := s.R.drop s.P.length, RF := (hv_tk s.P.length s.R).reverse ++ s.RF, CT := hv_anyT (hv_tk s.P.length s.R) :: s.CT} rfl hF hT hH
    simp only at ih
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate m true)
      (by simp [hK, List.replicate_succ]) (by simpa using hb)) ih).cast ?_ ?_
    · simp only [dcv_raw, dcv_comp, List.drop_drop, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      congr 3; ring
    · simp only [Nat.succ_mul]; omega

theorem dcv_ex_cmp (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hF : s.F = []) (hT : s.T = []) (hH : s.H = []) (hRF : s.RF = []) (hCT : s.CT = [])
    (hX : s.X = []) (hY : s.Y = []) :
    ExecLe dcv_cmp s.st (.norm {s with R := s.R.drop (n * s.P.length), X := hv_tk (n * s.P.length) s.R, Y := dcv_comp n s.P.length s.R}.st)
      (14 * (n * s.P.length) + 18 * n + 12) := by
  cases s with
  | mk R M P Q N I X Y Z S T K XC F H RF CT CC G => ?_
  simp only at hN hK hF hT hH hRF hCT hX hY
  subst hN hK hF hT hH hRF hCT hX hY
  set s0 : hv_HS := ⟨R, M, P, Q, List.replicate n true, I, [], [], Z, S, [], [], XC, [], [], [],
    [], CC, G⟩ with hs0
  have h1 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st4, hv_st11, hv_u11, List.append_nil, s0] at h1
  have h2 := dcv_ex_oL n {s0 with K := List.replicate n true} rfl rfl rfl rfl
  simp only [List.append_nil, s0] at h2
  set s3 : hv_HS := {s0 with R := R.drop (n * P.length), RF := (dcv_raw n P.length R).reverse, CT := (dcv_comp n P.length R).reverse} with hs3
  have h3 := exec_move (a := 15) (b := 6) (by decide) _ s3.st rfl
  simp only [hv_st15, hv_u15, hv_u6, hv_st6, List.reverse_reverse, List.append_nil, s3, s0] at h3
  have h4 := exec_move (a := 16) (b := 7) (by decide) _ {s3 with RF := [], X := dcv_raw n P.length R}.st rfl
  simp only [hv_st16, hv_u16, hv_u7, hv_st7, List.reverse_reverse, List.append_nil, s3, s0] at h4
  refine (h1.seq_norm (h2.seq_norm ((ExecLe.of h3).seq_norm (ExecLe.of h4)))).cast ?_ ?_
  · simp only [dcv_raw_eq, s3, s0]
  · simp only [List.length_reverse, dcv_raw_eq, hv_length_tk, dcv_length_comp,
      List.length_replicate, s0]
    have : n * (12 * P.length + 11) = 12 * (n * P.length) + 11 * n := by ring
    omega

/-! ## The hit check: the parent block meets the seen vector -/

/-- Some position has a `true` bit in both `X` and `S`. -/
def dcv_hit : Str → Str → Bool
  | [], _ => false
  | x :: X, S => (x && S.headD false) || dcv_hit X S.tail

def dcv_hb (x : Bool) : Cmd := .pop 17 .skip .skip (if x then hv_setH else .skip)
def dcv_hL : Cmd := .loop (.pop 12 .brk (dcv_hb false) (dcv_hb true))

/-- Halt `false` unless `Y` and `S` share a `true` bit. -/
def dcv_hitC : Cmd := .seq (copyVia 7 12 10) (.seq (copyVia 9 17 10) (.seq dcv_hL
  (.seq (drain 17) (.pop 14 (.halt false) (.halt false) .skip))))

theorem dcv_ex_hb (x : Bool) (s : hv_HS) (h : Bool) (hH : s.H = CookLevin.fl h) :
    ExecLe (dcv_hb x) s.st
      (.norm {s with CC := s.CC.tail, H := CookLevin.fl (h || (x && s.CC.headD false))}.st) 5 := by
  rcases hC : s.CC with _ | ⟨_ | _, C'⟩
  · exact (ExecLe.pop_nil (by simp [hC]) (ExecLe.skip _)).cast
      (by congr 1; cases s; simp_all) (by omega)
  · exact (ExecLe.pop_cons (b := false) (s := C') (by simp [hC]) (ExecLe.skip _)).cast
      (by simp [← hH]) (by omega)
  · cases x
    · exact (ExecLe.pop_cons (b := true) (s := C') (by simp [hC]) (ExecLe.skip _)).cast
        (by simp [← hH]) (by omega)
    · exact (ExecLe.pop_cons (b := true) (s := C') (by simp [hC])
        (by simpa using hv_ex_setH {s with CC := C'} h hH)).cast (by simp) (by omega)

theorem dcv_hb_if (x : Bool) : (if x then dcv_hb true else dcv_hb false) = dcv_hb x := by
  cases x <;> rfl

theorem dcv_ex_hL : ∀ (X : Str) (s : hv_HS) (h : Bool), s.XC = X → s.H = CookLevin.fl h →
    ExecLe dcv_hL s.st (.norm {s with XC := [], CC := s.CC.drop X.length, H := CookLevin.fl (h || dcv_hit X s.CC)}.st) (6 * X.length + 2)
  | [], s, h, hX, hH => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hX) (ExecLe.brk _))).cast
      (by simp only [dcv_hit, Bool.or_false, List.length_nil, List.drop_zero]
          congr 1; cases s; simp_all) (by simp)
  | x :: X, s, h, hX, hH => by
    have hb := dcv_ex_hb x {s with XC := X} h hH
    have ih := dcv_ex_hL X {s with XC := X, CC := s.CC.tail, H := CookLevin.fl (h || (x && s.CC.headD false))} _ rfl rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := x) (s := X) (by simp [hX])
      (by rw [dcv_hb_if]; simpa using hb)) ih).cast ?_ (by simp; omega)
    simp [dcv_hit, List.drop_tail, Bool.or_assoc]

theorem dcv_ex_hitC (s : hv_HS) (hXC : s.XC = []) (hCC : s.CC = []) (hT : s.T = [])
    (hH : s.H = []) :
    ExecLe dcv_hitC s.st (if dcv_hit s.Y s.S then .norm s.st else .halt false)
      (11 * s.Y.length + 7 * s.S.length + 16) := by
  have h1 := hv_ex_copy (a := 7) (b := 12) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st7, hv_st12, hv_u12, hXC, List.append_nil] at h1
  simp only [hCC] at h1
  have h2 := hv_ex_copy (a := 9) (b := 17) (by decide) (by decide) (by decide)
    {s with XC := s.Y}.st (by simpa)
  simp only [hv_st9, hv_st17, hv_u17, hCC, List.append_nil] at h2
  have h3 := dcv_ex_hL s.Y {s with XC := s.Y, CC := s.S} false rfl (by simp [hH, CookLevin.fl])
  simp only [Bool.false_or] at h3
  have h4 := hv_ex_drain 17 {s with XC := [], CC := s.S.drop s.Y.length, H := CookLevin.fl (dcv_hit s.Y s.S)}.st
  simp only [hv_st17, hv_u17] at h4
  have hl : (s.S.drop s.Y.length).length ≤ s.S.length := by simp
  have h5 : ExecLe (.pop 14 (.halt false) (.halt false) .skip)
      {s with XC := [], CC := [], H := CookLevin.fl (dcv_hit s.Y s.S)}.st
      (if dcv_hit s.Y s.S then .norm s.st else .halt false) 2 := by
    cases hc : dcv_hit s.Y s.S
    · exact ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.halt false _)
    · refine (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
        (ExecLe.skip _)).cast ?_ le_rfl
      simp only [if_true, hv_u14]; congr 1; cases s; simp_all
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast rfl ?_
  simp only [List.length_drop] at *
  omega

/-! ## The permutation check on stack `8` -/

/-- `hv_permC` with stacks `8` and `9` swapped: check `X` against `Z` and add it to `Z`. -/
def dcv_permC8 : Cmd := kv_ren (Equiv.swap 8 9) hv_permC

theorem dcv_swap_st (s : hv_HS) :
    s.st ∘ (Equiv.swap 8 9).symm = {s with S := s.Z, Z := s.S}.st := by
  funext j
  simp only [Function.comp_apply, Equiv.symm_swap]
  by_cases h8 : j = 8
  · subst h8; simp [Equiv.swap_apply_left]
  · by_cases h9 : j = 9
    · subst h9; simp [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h8 h9]
      simp only [hv_HS.st, h8, h9, if_false]

theorem dcv_ex_permC8 (s : hv_HS) (hXC : s.XC = []) (hF : s.F = []) (hT : s.T = [])
    (hZ : s.Z.length ≤ s.X.length) :
    ExecLe dcv_permC8 s.st (if hv_permOk s.X s.Z then .norm {s with Z := hv_orV s.X s.Z}.st
      else .halt false) (12 * s.X.length + 10) := by
  have h := hv_ex_permC {s with S := s.Z, Z := s.S} hXC hF hT hZ
  have h2 := kv_ren_le (Equiv.swap 8 9) h (by decide)
  have k1 : ({s with S := s.Z, Z := s.S} : hv_HS).st ∘ (Equiv.swap 8 9).symm = s.st := by
    rw [dcv_swap_st]
  have k2 : ({s with S := hv_orV s.X s.Z, Z := s.S} : hv_HS).st ∘ (Equiv.swap 8 9).symm =
      ({s with Z := hv_orV s.X s.Z} : hv_HS).st := by
    rw [dcv_swap_st]
  rw [k1] at h2
  refine h2.cast ?_ le_rfl
  simp only
  split_ifs
  · simp only [kv_rmap, k2]
  · rfl


/-! ## One step of the main loop -/

/-- Chaining a check. -/
theorem dcv_chk {c d : Cmd} {σ σ' : ℕ → Str} {b : Bool} {r : Res} {T₁ T₂ : ℕ}
    (h1 : ExecLe c σ (if b then .norm σ' else .halt false) T₁) (h2 : b = true → ExecLe d σ' r T₂) :
    ExecLe (.seq c d) σ (if b then r else .halt false) (T₁ + T₂) := by
  cases b
  · exact (ExecLe.seq_halt h1).mono (by omega)
  · exact h1.seq_norm (h2 rfl)

def dcv_body : Cmd :=
  .seq dcv_cmp (.seq dcv_permC8 (.seq (drain 6) (.seq (hv_mvo 7 3) (.seq dcv_cmp
    (.seq dcv_permC8 (.seq (drain 6) (.seq (hv_mvo 3 6) (.seq dcv_hitC (.seq hv_permC
    (.seq hv_edgeC (.seq (drain 6) (drain 7))))))))))))

/-- The checks of one step (remaining certificate `R`, seen vectors `S`, `SS`). -/
def dcv_ok (M : List (List SatSym)) (n K : ℕ) (R S SS : Str) : Bool :=
  hv_permOk (hv_tk (n * K) R) SS &&
    (hv_permOk (hv_tk (n * K) (R.drop (n * K))) (hv_orV (hv_tk (n * K) R) SS) &&
    (dcv_hit (dcv_comp n K (R.drop (n * K))) S &&
    (hv_permOk (dcv_comp n K R) S &&
    hv_edgeB M (dcv_comp n K R) (dcv_comp n K (R.drop (n * K))))))

/-- The invariant of the main loop. -/
structure dcv_Inv (M : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hM : s.M = enc M
  hK : s.K = []
  hT : s.T = []
  hX : s.X = []
  hY : s.Y = []
  hXC : s.XC = []
  hF : s.F = []
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hS : s.S.length = n
  hZ : s.Z.length ≤ n * s.P.length

theorem dcv_if5 (b1 b2 b3 b4 b5 : Bool) (r : Res) :
    (if b1 then (if b2 then (if b3 then (if b4 then (if b5 then r else .halt false)
      else .halt false) else .halt false) else .halt false) else .halt false) =
    (if (b1 && (b2 && (b3 && (b4 && b5)))) then r else .halt false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-- Cost of the loop body. -/
def dcv_Tb (n K Lm Ts : ℕ) : ℕ := 60 * (n * K) + 200 * n + 10 * Lm + 2 * Ts + 200

theorem dcv_ex_body (M : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ M, sep ∉ r)
    (s : hv_HS) (hi : dcv_Inv M n s) :
    ExecLe dcv_body s.st
      (if dcv_ok M n s.P.length s.R s.S s.Z then
        .norm {s with R := (s.R.drop (n * s.P.length)).drop (n * s.P.length), S := hv_orV (dcv_comp n s.P.length s.R) s.S, Z := hv_orV (hv_tk (n * s.P.length) (s.R.drop (n * s.P.length))) (hv_orV (hv_tk (n * s.P.length) s.R) s.Z)}.st
      else .halt false) (dcv_Tb n s.P.length s.M.length (hv_Tsc n M)) := by
  obtain ⟨hN, hM, hK, hT, hX, hY, hXC, hF, hQ, hCC, hG, hH, hRF, hCT, hS, hZ⟩ := hi
  cases s with
  | mk R0 M0 P0 Q0 N0 I0 X0 Y0 Z0 S0 T0 K0 XC0 F0 H0 RF0 CT0 CC0 G0 => ?_
  simp only at hN hM hK hT hX hY hXC hF hQ hCC hG hH hRF hCT hS hZ ⊢
  subst hN hM hK hT hX hY hXC hF hQ hCC hG hH hRF hCT
  set s : hv_HS := ⟨R0, enc M, P0, [], List.replicate n true, I0, [], [], Z0, S0, [], [], [], [],
    [], [], [], [], []⟩ with hs
  have hS' : s.S.length = n := hS
  have hZ' : s.Z.length ≤ n * s.P.length := hZ
  clear hS hZ
  set K := s.P.length
  set N := n * K
  set R := s.R
  set A := hv_tk N R
  set R1 := R.drop N
  set D := hv_tk N R1
  set CA := dcv_comp n K R
  set CD := dcv_comp n K R1
  have hA : A.length = N := hv_length_tk _ _
  have hD : D.length = N := hv_length_tk _ _
  have hCA : CA.length = n := dcv_length_comp _ _ _
  have hCD : CD.length = n := dcv_length_comp _ _ _
  -- 1. read A
  have h1 := dcv_ex_cmp n s rfl rfl rfl rfl rfl rfl rfl rfl rfl
  try simp only at h1
  -- 2. check A against SS
  have h2 := dcv_ex_permC8 {s with R := R1, X := A, Y := CA} rfl rfl rfl (by simp; omega)
  try simp only at h2
  -- 3. drain X
  have h3 := hv_ex_drain 6 {s with R := R1, X := A, Y := CA, Z := hv_orV A s.Z}.st
  simp only [hv_u6, hv_st6] at h3
  -- 4. park CA in Q
  have h4 := hv_ex_mvo (a := 7) (b := 3) (by decide) (by decide) (by decide)
    {s with R := R1, X := [], Y := CA, Z := hv_orV A s.Z}.st rfl
  simp only [hv_u7, hv_st7, hv_u3, hv_st3] at h4
  -- 5. read D
  have h5 := dcv_ex_cmp n {s with R := R1, X := [], Y := [], Z := hv_orV A s.Z, Q := CA}
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  try simp only at h5
  -- 6. check D against SS
  have h6 := dcv_ex_permC8 {s with R := R1.drop N, X := D, Y := CD, Z := hv_orV A s.Z, Q := CA}
    rfl rfl rfl (by simp [hv_length_orV]; omega)
  try simp only at h6
  -- 7. drain X
  have h7 := hv_ex_drain 6
    {s with R := R1.drop N, X := D, Y := CD, Z := hv_orV D (hv_orV A s.Z), Q := CA}.st
  simp only [hv_u6, hv_st6] at h7
  -- 8. restore X
  have h8 := hv_ex_mvo (a := 3) (b := 6) (by decide) (by decide) (by decide)
    {s with R := R1.drop N, X := [], Y := CD, Z := hv_orV D (hv_orV A s.Z), Q := CA}.st
    rfl
  simp only [hv_u6, hv_st6, hv_u3, hv_st3, List.append_nil] at h8
  set s8 : hv_HS := {s with R := R1.drop N, X := CA, Y := CD, Z := hv_orV D (hv_orV A s.Z), Q := []}
  -- 9. hit check
  have h9 := dcv_ex_hitC s8 rfl rfl rfl rfl
  -- 10. permutation check of the vertex
  have h10 := hv_ex_permC s8 rfl rfl rfl (by simp [s8]; omega)
  -- 11. edge check
  have h11 := hv_ex_edgeC M n {s8 with S := hv_orV CA s.S} hsep rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [s8]; omega) (by simp [s8]; omega)
  simp only [s8] at h9 h10 h11
  -- 12. drains
  have h12 := hv_ex_drain 6 {s8 with S := hv_orV CA s.S}.st
  simp only [hv_u6, hv_st6, s8] at h12
  have h13 := hv_ex_drain 7 {s8 with S := hv_orV CA s.S, X := []}.st
  simp only [hv_u7, hv_st7, s8] at h13
  simp only [hs, s8, List.append_nil] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  have e11 := dcv_chk h11 (fun _ => h12.seq_norm h13)
  have e10 := dcv_chk h10 (fun _ => e11)
  have e9 := dcv_chk h9 (fun _ => e10)
  have e6 := dcv_chk h6 (fun _ => h7.seq_norm (h8.seq_norm e9))
  have e2 := dcv_chk h2 (fun _ => h3.seq_norm (h4.seq_norm (h5.seq_norm e6)))
  refine (h1.seq_norm e2).cast ?_ ?_
  · rw [dcv_if5]; rfl
  · have hN' : N = n * P0.length := rfl
    have hZ'' : (hv_orV A Z0).length = N := by rw [hv_length_orV, hA]
    simp only [dcv_Tb, hA, hD, hCA, hCD, hS', hv_length_orV, hs] at *
    omega

/-! ## The main loop -/

def dcv_mainL : Cmd := .loop (.pop 5 (.halt true) dcv_body dcv_body)

/-- What the main loop computes (`k`: the remaining iterations). -/
def dcv_mainF (M : List (List SatSym)) (n K : ℕ) : ℕ → Str → Str → Str → Bool
  | 0, _, _, _ => true
  | k + 1, R, S, SS => dcv_ok M n K R S SS &&
      dcv_mainF M n K k ((R.drop (n * K)).drop (n * K)) (hv_orV (dcv_comp n K R) S)
        (hv_orV (hv_tk (n * K) (R.drop (n * K))) (hv_orV (hv_tk (n * K) R) SS))

theorem dcv_ex_mainL (M : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ M, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), dcv_Inv M n s → s.I = List.replicate k true →
    ExecLe dcv_mainL s.st (.halt (dcv_mainF M n s.P.length k s.R s.S s.Z))
      ((k + 1) * (dcv_Tb n s.P.length s.M.length (hv_Tsc n M) + 1) + 2)
  | 0, s, hi, hI => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) (ExecLe.halt true _))).cast
      rfl ?_
    omega
  | k + 1, s, hi, hI => by
    have hb := dcv_ex_body M n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [dcv_mainF]
    by_cases hc : dcv_ok M n s.P.length s.R s.S s.Z = true
    · rw [if_pos hc] at hb
      have hi' : dcv_Inv M n {s with I := List.replicate k true, R := (s.R.drop (n * s.P.length)).drop (n * s.P.length), S := hv_orV (dcv_comp n s.P.length s.R) s.S, Z := hv_orV (hv_tk (n * s.P.length) (s.R.drop (n * s.P.length))) (hv_orV (hv_tk (n * s.P.length) s.R) s.Z)} := by
        obtain ⟨⟩ := hi
        constructor <;> simp_all [hv_length_tk, hv_length_orV, dcv_length_comp]
      have ih := dcv_ex_mainL M n hsep k _ hi' rfl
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

/-! ## The whole verifier -/

def dcv_pre : Cmd :=
  .seq (copyVia 1 3 10) (.seq hv_cntL (.seq pv2_chk0 (.seq hv_initI (.seq hv_initS
    (.seq hv_takeN (.seq (hv_mvo 7 6) (.seq hv_permC (drain 6))))))))

def dcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 1) (.seq tv_frL (.seq (move 10 2)
    (.seq dcv_pre dcv_mainL)))))

/-- The answer of the verifier on `(w, y)`. -/
def dcv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: M => decide (M.length = 0) ||
      (hv_permOk (hv_tk M.length y) (List.replicate M.length false) &&
        dcv_mainF M M.length kr.length (M.length - 1) (y.drop M.length)
          (hv_orV (hv_tk M.length y) (List.replicate M.length false)) [])

theorem dcv_ex_run (M : List (List SatSym)) (Kb y : Str) (hsep : ∀ r ∈ M, sep ∉ r) :
    ExecLe (.seq dcv_pre dcv_mainL) {hv_s0 y (enc M) with P := Kb}.st
      (.halt (decide (M.length = 0) ||
        (hv_permOk (hv_tk M.length y) (List.replicate M.length false) &&
          dcv_mainF M M.length Kb.length (M.length - 1) (y.drop M.length)
            (hv_orV (hv_tk M.length y) (List.replicate M.length false)) [])))
      (10 * (enc M).length + 100 * M.length + 100 +
        M.length * (dcv_Tb M.length Kb.length (enc M).length (hv_Tsc M.length M) + 1)) := by
  set n := M.length
  set s0 : hv_HS := {hv_s0 y (enc M) with P := Kb}
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s0] at h1
  have h2 := hv_ex_cntL (M.flatMap (· ++ [sep])) {s0 with Q := enc M} (by simp [enc])
  rw [hv_count_sep M hsep] at h2
  simp only [List.append_nil, s0] at h2
  set s2 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h3 := pv2_ex_chk0 n s2 rfl
  have hlen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  by_cases hn : n = 0
  · rw [if_pos hn] at h3
    refine (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3)))).cast
      (by simp [hn]) ?_
    simp
    omega
  · rw [if_neg hn] at h3
    have h4 := hv_ex_initI n s2 rfl rfl rfl
    have h5 := hv_ex_initS n {s2 with I := List.replicate (n - 1) true} rfl rfl rfl
    simp only at h5
    have h6 := hv_ex_takeN n
      {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ []} rfl rfl rfl rfl
    simp only at h6
    have h8 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
      {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := hv_tk n y}.st rfl
    simp only [hv_st7, hv_st6, hv_u7, hv_u6] at h8
    set s9 : hv_HS := {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := [], X := hv_tk n y ++ []}
    have h9 := hv_ex_permC s9 rfl rfl rfl (by simp [s9, s2, s0, hv_length_tk])
    have h10 := hv_ex_drain 6 {s9 with S := hv_orV s9.X s9.S}.st
    simp only [hv_u6, hv_st6] at h10
    have hi : dcv_Inv M n {s9 with S := hv_orV s9.X s9.S, X := []} := by
      constructor <;> simp [s9, s2, s0, hv_length_tk, hv_length_orV]
    have h11 := dcv_ex_mainL M n hsep (n - 1) _ hi rfl
    simp only [s9, s2, s0, List.append_nil] at h3 h4 h5 h6 h8 h9 h10 h11
    rw [show (n - 1 + 1) = n by omega] at h11
    have e := dcv_chk h9 (fun _ => h10)
    have ep := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (h6.seq_norm (h8.seq_norm e))))))
    refine (dcv_chk ep (fun _ => h11)).cast ?_ ?_
    · cases hb : hv_permOk (hv_tk n y) (List.replicate n false) <;> simp [hn, hb]
    · simp [hv_length_tk]
      omega

/-- Time bound of the verifier. -/
def dcv_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 3

theorem dcv_bound (L W t n S b : ℕ) (h1 : b + S + (n + 1) = t) (h2 : t ≤ W) (h3 : 2 * W ≤ L) :
    3 * L + 4 + (4 * W + 6 + (2 * (2 * t) + 2 + (3 * b + 3 + (2 * b + 2 +
      (10 * (2 * (S + n)) + 100 * n + 100 +
        n * (60 * (n * b) + 200 * n + 10 * (2 * (S + n)) +
          2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 200 + 1)))))) ≤ dcv_Tver L := by
  have hn : n ≤ L := by omega
  have hb : b ≤ L := by omega
  have hS : S ≤ L := by omega
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hnb : n * b ≤ L * L := Nat.mul_le_mul hn hb
  have hX : 60 * (n * b) + 200 * n + 10 * (2 * (S + n)) +
      2 * (10 * S + n * (7 * n + 20) + 2 * n + 8) + 200 + 1 ≤
      74 * (L * L) + 300 * L + 217 := by nlinarith
  have hY := Nat.mul_le_mul hn hX
  unfold dcv_Tver
  nlinarith

theorem dcv_exec_ver (z : Str) :
    ExecLe dcv_ver (init [z]).stk (.halt (dcv_vres (dec z).1 (dec z).2)) (dcv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 1 ((σ₂ 2).reverse ++ σ₂ 1) =
      (hv_s0 y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c (hv_s0 y (enc (clauses w))).st r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 1) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have hsep := sep_not_mem_clauses w
  unfold dcv_vres dcv_ver
  rcases hcw : clauses w with _ | ⟨kr, M⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq tv_frL (.seq (move 10 2) (.seq dcv_pre dcv_mainL)))
        (hv_s0 y (enc [])).st (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [enc]) (ExecLe.halt false _)).cast
        rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    have : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    simp only [htl, dcv_Tver]; omega
  · rw [hcw] at hsum hsep hpre hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hF := tv_ex_fr (enc M) kr (hv_s0 y (enc (kr :: M))) (hsep kr (by simp))
      (by simp [enc_cons])
    simp only [List.append_nil] at hF
    have hM2 := exec_move (a := 10) (b := 2) (by decide) _
      {hv_s0 y (enc (kr :: M)) with M := enc M, T := (sv_bits kr).reverse}.st rfl
    simp only [hv_u10, hv_u2, hv_st10, hv_st2, List.reverse_reverse, List.append_nil] at hM2
    have hR := dcv_ex_run M (sv_bits kr) y (fun r hr => hsep r (by simp [hr]))
    have hKl : (sv_bits kr).length = kr.length := by simp [sv_bits]
    rw [hKl] at hR
    refine (hpre _ _ _ (hF.seq_norm ((ExecLe.of hM2).seq_norm hR))).cast rfl ?_
    have hen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
      simp only [enc, length_flatMap_ic]; rw [sum_length_le]
    rw [hv_Tsc_eq]
    simp only [dcv_Tb, htl, hen, sv_bits, List.length_map, List.length_reverse]
    have hb := dcv_bound z.length w.length (trunc w).length M.length (M.map List.length).sum
      kr.length (by omega) hw (by omega)
    exact hb

theorem dcv_Tver_le (n : ℕ) : dcv_Tver n ≤ tb 13 n := by
  unfold dcv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 13 = (n + 2) ^ 10 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.DegTree
