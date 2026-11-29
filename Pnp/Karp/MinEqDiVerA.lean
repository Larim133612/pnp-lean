import Pnp.Karp.MinEqDi
import Pnp.Karp.DHamVer
import Pnp.Karp.SubIsoVer
import Pnp.Karp.LongestVerP

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP: checking one path

The verifier keeps the matrix of the chosen arc set `B` on stack `1` (as the code `enc Brows`),
so that the directed loop body `dv_body` (`Pnp/Karp/DHamVer.lean`) checks arcs of `B`.
For an arc `(a, b)` of the digraph (in unary on the stacks `P` and `Z`) `mdv_path` reads a path
from the certificate: a unary number `k` (`1^k 0`), then `k + 1` blocks of `n` bits; it checks
bit `a` of the first block, runs `k` times `dv_body` (one-hot, simple, an arc of `B` to the next
block), checks the last block (one-hot, not seen) and its bit `b`.  The "seen" vector `S` is
reset for every path.

* `mdv_inF`, `mdv_pathF`: what the program computes;
* `mdv_ex_path`: the program `mdv_path` halts with `false` or terminates as `mdv_pathF` says.
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

/-! ## The inner loop -/

/-- The inner loop: `k` steps of `dv_body` (`none`: some check failed). -/
def mdv_inF (rows : List (List SatSym)) (n : ℕ) : ℕ → Str → Str → Str → Option (Str × Str × Str)
  | 0, R, X, S => some (R, X, S)
  | k + 1, R, X, S =>
    if (hv_permOk X S && dv_edgeB rows X (hv_tk n R)) = true then
      mdv_inF rows n k (R.drop n) (hv_tk n R) (hv_orV X S)
    else none

/-- The result of the inner loop as a result of the program. -/
def mdv_inRes (s : hv_HS) : Option (Str × Str × Str) → Res
  | some (R, X, S) => .norm {s with I := [], R := R, X := X, S := S}.st
  | none => .halt false

def mdv_inL : Cmd := .loop (.pop 5 .brk dv_body dv_body)

theorem mdv_ex_inL (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), hv_Inv rows n s → s.I = List.replicate k true →
    ExecLe mdv_inL s.st (mdv_inRes s (mdv_inF rows n k s.R s.X s.S))
      ((k + 1) * (hv_Tb n s.M.length (hv_Tsc n rows) + 2))
  | 0, s, hi, hI => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast ?_
      (by omega)
    simp only [mdv_inF, mdv_inRes]
    congr 1; cases s; simp_all
  | k + 1, s, hi, hI => by
    have hb := dv_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [mdv_inF]
    by_cases hc : (hv_permOk s.X s.S && dv_edgeB rows s.X (hv_tk n s.R)) = true
    · rw [if_pos hc] at hb
      rw [if_pos hc]
      have hi' : hv_Inv rows n
          {s with I := List.replicate k true, R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S} := by
        obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := mdv_ex_inL rows n hsep k _ hi' rfl
      simp only at ih
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast ?_ ?_
      · rcases mdv_inF rows n k (s.R.drop n) (hv_tk n s.R) (hv_orV s.X s.S) with
          _ | ⟨R', X', S'⟩ <;> rfl
      · simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      rw [if_neg hc]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

theorem mdv_inF_len (rows : List (List SatSym)) (n : ℕ) : ∀ (k : ℕ) (R X S R2 X2 S2 : Str),
    X.length = n → S.length = n → mdv_inF rows n k R X S = some (R2, X2, S2) →
    X2.length = n ∧ S2.length = n
  | 0, R, X, S, R2, X2, S2, hX, hS, h => by
    simp only [mdv_inF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h; exact ⟨hX, hS⟩
  | k + 1, R, X, S, R2, X2, S2, hX, hS, h => by
    simp only [mdv_inF] at h
    split_ifs at h
    exact mdv_inF_len rows n k _ _ _ R2 X2 S2 (hv_length_tk _ _)
      (by rw [hv_length_orV, hX]) h

theorem mdv_inF_R (rows : List (List SatSym)) (n : ℕ) : ∀ (k : ℕ) (R X S R2 X2 S2 : Str),
    mdv_inF rows n k R X S = some (R2, X2, S2) → R2.length ≤ R.length
  | 0, R, X, S, R2, X2, S2, h => by
    simp only [mdv_inF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; exact le_rfl
  | k + 1, R, X, S, R2, X2, S2, h => by
    simp only [mdv_inF] at h
    split_ifs at h
    have := mdv_inF_R rows n k _ _ _ R2 X2 S2 h
    simp at this; omega

/-! ## One path -/

/-- What `mdv_path` computes: the rest of the certificate. -/
def mdv_pathF (rows : List (List SatSym)) (n a b : ℕ) (R : Str) : Option Str :=
  if (hv_tk n (lpv_rest R)).getD a false = true then
    match mdv_inF rows n (lpv_lead R) ((lpv_rest R).drop n) (hv_tk n (lpv_rest R))
      (List.replicate n false) with
    | some (R2, X2, S2) =>
      if (hv_permOk X2 S2 && X2.getD b false) = true then some R2 else none
    | none => none
  else none

def mdv_pRes (s : hv_HS) : Option Str → Res
  | some R => .norm {s with R := R, P := [], Z := []}.st
  | none => .halt false

/-- The invariant between two paths. -/
structure mdv_PI (rows : List (List SatSym)) (n : ℕ) (s : hv_HS) : Prop where
  hN : s.N = List.replicate n true
  hM : s.M = enc rows
  hK : s.K = []
  hT : s.T = []
  hY : s.Y = []
  hXC : s.XC = []
  hF : s.F = []
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hH : s.H = []
  hRF : s.RF = []
  hCT : s.CT = []
  hI : s.I = []
  hX : s.X = []
  hS : s.S = []

def mdv_path : Cmd :=
  .seq hv_initS (.seq lpv_pfL (.seq hv_takeN (.seq (hv_mvo 7 6) (.seq lpv_cb
    (.seq mdv_inL (.seq hv_permC (.seq (hv_mvo 8 2) (.seq lpv_cb
      (.seq (drain 6) (drain 9))))))))))

/-- Cost of one path (`ld`: the unary number of the path, `Lr`: the certificate length). -/
def mdv_Tp (n Lm Ts ld Lr a b : ℕ) : ℕ :=
  2 * Lr + (ld + 1) * (hv_Tb n Lm Ts + 2) + 60 * n + 3 * a + 7 * b + 70

theorem mdv_ex_path (rows : List (List SatSym)) (n a b : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : mdv_PI rows n s) (hP : s.P = List.replicate a true)
    (hZ : s.Z = List.replicate b true) :
    ExecLe mdv_path s.st (mdv_pRes s (mdv_pathF rows n a b s.R))
      (mdv_Tp n s.M.length (hv_Tsc n rows) (lpv_lead s.R) s.R.length a b) := by
  set R0 := s.R
  set ld := lpv_lead R0
  set R1 := lpv_rest R0
  set X0 := hv_tk n R1
  have h0 := hv_ex_initS n s hi.hN hi.hK hi.hT
  rw [hi.hS, List.append_nil] at h0
  set sA : hv_HS := {s with S := List.replicate n false}
  have h1 := lpv_ex_pfL R0 sA rfl
  rw [show sA.I = [] from hi.hI, List.append_nil] at h1
  have h3 := hv_ex_takeN n {sA with R := R1, I := List.replicate ld true} hi.hN hi.hK hi.hT
    hi.hY
  simp only at h3
  have h4 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {sA with R := R1.drop n, I := List.replicate ld true, Y := X0}.st (by simpa using hi.hT)
  simp only [hv_u6, hv_st6, hv_u7, hv_st7] at h4
  set s4 : hv_HS := {sA with R := R1.drop n, I := List.replicate ld true, Y := [], X := X0}
  have h4' : ExecLe (hv_mvo 7 6) {sA with R := R1.drop n, I := List.replicate ld true, Y := X0}.st
      (.norm s4.st) (4 * n + 4) :=
    h4.cast (by simp [s4, sA, hi.hX]) (by simp [X0, hv_length_tk])
  have h5 := lpv_ex_cb a s4 hP hi.hXC hi.hT
  have e7 : s4.X.length = n := by simp [s4, X0, hv_length_tk]
  rw [e7] at h5
  have hTb : hv_Tb n s.M.length (hv_Tsc n rows) + 2 ≥ 1 := by omega
  have hld : ld ≤ R0.length := lpv_lead_le R0
  unfold mdv_pathF mdv_path
  by_cases hx : X0.getD a false = true
  swap
  · rw [if_neg hx] at h5
    rw [if_neg hx]
    refine (h0.seq_norm (h1.seq_norm (h3.seq_norm (h4'.seq_norm (ExecLe.seq_halt h5))))).cast
      rfl ?_
    unfold mdv_Tp; nlinarith
  rw [if_pos hx] at h5
  rw [if_pos hx]
  set s5 : hv_HS := {s4 with P := []}
  have hi5 : hv_Inv rows n s5 := by
    obtain ⟨⟩ := hi; constructor <;> simp_all [s5, s4, sA, X0, hv_length_tk]
  have h6 := mdv_ex_inL rows n hsep ld s5 hi5 rfl
  have eM : s5.M.length = s.M.length := rfl
  rw [eM] at h6
  have hs5 : s5.R = R1.drop n ∧ s5.X = X0 ∧ s5.S = List.replicate n false := ⟨rfl, rfl, rfl⟩
  rw [hs5.1, hs5.2.1, hs5.2.2] at h6
  rcases hF : mdv_inF rows n ld (R1.drop n) X0 (List.replicate n false) with _ | ⟨R2, X2, S2⟩
  · rw [hF] at h6
    refine (h0.seq_norm (h1.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
      (ExecLe.seq_halt h6)))))).cast rfl ?_
    unfold mdv_Tp; nlinarith
  rw [hF] at h6
  dsimp only
  simp only [mdv_inRes] at h6
  obtain ⟨hX2, hS2⟩ := mdv_inF_len rows n ld (R1.drop n) X0 _ R2 X2 S2
    (by simp [X0, hv_length_tk]) (by simp) hF
  set s6 : hv_HS := {s5 with I := [], R := R2, X := X2, S := S2}
  have h7 := hv_ex_permC s6 hi.hXC hi.hF hi.hT (by simp [s6, hX2, hS2])
  have e6 : s6.X = X2 ∧ s6.S = S2 := ⟨rfl, rfl⟩
  rw [e6.1, e6.2, hX2] at h7
  by_cases hp : hv_permOk X2 S2 = true
  swap
  · rw [if_neg hp] at h7
    rw [show (hv_permOk X2 S2 && X2.getD b false) = false by simp [hp]]
    refine (h0.seq_norm (h1.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
      (h6.seq_norm (ExecLe.seq_halt h7))))))).cast rfl ?_
    unfold mdv_Tp; nlinarith
  rw [if_pos hp] at h7
  set s7 : hv_HS := {s6 with S := hv_orV X2 S2}
  have h8 := hv_ex_mvo (a := 8) (b := 2) (by decide) (by decide) (by decide) s7.st
    (by simpa using hi.hT)
  simp only [hv_u8, hv_st8, hv_u2, hv_st2] at h8
  set s8 : hv_HS := {s7 with Z := [], P := List.replicate b true}
  have h8' : ExecLe (hv_mvo 8 2) s7.st (.norm s8.st) (4 * b + 4) :=
    h8.cast (by simp [s8, s7, s6, s5, s4, sA, hZ]) (by simp [s7, s6, s5, s4, sA, hZ])
  have h9 := lpv_ex_cb b s8 rfl hi.hXC hi.hT
  have e8 : s8.X = X2 := rfl
  rw [e8, hX2] at h9
  by_cases hb : X2.getD b false = true
  swap
  · rw [if_neg hb] at h9
    rw [show (hv_permOk X2 S2 && X2.getD b false) = false by
      rw [Bool.eq_false_iff.mpr hb, Bool.and_false]]
    refine (h0.seq_norm (h1.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
      (h6.seq_norm (h7.seq_norm (h8'.seq_norm (ExecLe.seq_halt h9))))))))).cast rfl ?_
    unfold mdv_Tp; nlinarith
  rw [if_pos hb] at h9
  rw [show (hv_permOk X2 S2 && X2.getD b false) = true by rw [hp, hb]; rfl, if_pos rfl]
  have h10 := hv_ex_drain 6 {s8 with P := []}.st
  simp only [hv_u6, hv_st6] at h10
  have h11 := hv_ex_drain 9 {s8 with P := [], X := []}.st
  simp only [hv_u9, hv_st9] at h11
  have hSl : (hv_orV X2 S2).length = n := by rw [hv_length_orV, hX2]
  refine (h0.seq_norm (h1.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
    (h6.seq_norm (h7.seq_norm (h8'.seq_norm (h9.seq_norm (h10.seq_norm h11)))))))))).cast ?_ ?_
  · simp only [mdv_pRes, s8, s7, s6, s5, s4, sA]
    rw [hi.hI, hi.hX, hi.hY, hi.hS]
  · simp only [s8, s7, s6, hX2, hSl]
    unfold mdv_Tp; nlinarith

end Pnp.Karp.MinEqDi
