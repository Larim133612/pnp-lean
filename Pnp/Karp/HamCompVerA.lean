import Pnp.Karp.HamComp
import Pnp.Karp.HamVer

/-!
# HAMILTONIAN COMPLETION ∈ NP: the verifier, part A (budget, edge check, main loop)

The verifier is the HAMILTONIAN CYCLE verifier `hv_ver` (`Pnp/Karp/HamVer.lean`) run on the
rows after the first, with a budget: stack `2` (the field `P` of `hv_HS`, unused by `hv_ver`
after parsing) holds `|kr|` (the first row) in unary, read off by `hcx_kL`.  The edge check
`hcx_edgeC` no longer rejects a missing edge: it consumes one unit of budget instead, and
rejects only when the budget is exhausted.
-/

namespace Pnp.Karp.HamComp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Reading the budget -/

/-- Move the first row of the matrix code (stack `1`) to the unary budget on stack `2`. -/
def hcx_kL : Cmd :=
  .loop (.pop 1 .brk (.pop 1 (.halt false) .brk (.push 2 true))
    (.pop 1 (.halt false) (.push 2 true) (.push 2 true)))

theorem hcx_ex_kL : ∀ (r : List SatSym) (Rest : Str) (s : hv_HS), sep ∉ r →
    s.M = (r ++ [sep]).flatMap ic ++ Rest →
    ExecLe hcx_kL s.st
      (.norm {s with M := Rest, P := List.replicate r.length true ++ s.P}.st) (3 * r.length + 3)
  | [], Rest, s, _, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Rest)
      (by simp [h, ic]) (ExecLe.pop_cons (b := false) (s := Rest) (by simp)
        (ExecLe.brk _)))).cast ?_ (by simp)
    simp
  | x :: r, Rest, s, hr, h => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have ih := hcx_ex_kL r Rest {s with M := (r ++ [sep]).flatMap ic ++ Rest, P := true :: s.P}
      hr' rfl
    have e : {({s with M := (r ++ [sep]).flatMap ic ++ Rest, P := true :: s.P} : hv_HS) with
        M := Rest, P := List.replicate r.length true ++ true :: s.P} =
        {s with M := Rest, P := List.replicate (x :: r).length true ++ s.P} := by
      simp [List.replicate_succ']
    rw [e] at ih
    cases x with
    | sep => exact absurd rfl hx
    | zero =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false)
        (s := true :: ((r ++ [sep]).flatMap ic ++ Rest)) (by simp [h, ic])
        (ExecLe.pop_cons (b := true) (s := (r ++ [sep]).flatMap ic ++ Rest) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast rfl (by simp; omega)
    | pos =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true)
        (s := false :: ((r ++ [sep]).flatMap ic ++ Rest)) (by simp [h, ic])
        (ExecLe.pop_cons (b := false) (s := (r ++ [sep]).flatMap ic ++ Rest) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast rfl (by simp; omega)
    | neg =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true)
        (s := true :: ((r ++ [sep]).flatMap ic ++ Rest)) (by simp [h, ic])
        (ExecLe.pop_cons (b := true) (s := (r ++ [sep]).flatMap ic ++ Rest) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast rfl (by simp; omega)

theorem hcx_ex_kL_nil (s : hv_HS) (h : s.M = []) : ExecLe hcx_kL s.st (.norm s.st) 2 :=
  ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))

/-! ## The edge check with budget -/

/-- Consume one unit of budget, or reject. -/
def hcx_dec : Cmd := .pop 2 (.halt false) .skip .skip

def hcx_edgeC : Cmd :=
  .seq (hv_scanP 6 7) (.seq (hv_scanP 7 6) (.pop 14 hcx_dec hcx_dec .skip))

theorem hcx_ex_dec (s : hv_HS) (b : ℕ) (hP : s.P = List.replicate b true) :
    ExecLe hcx_dec s.st (if 0 < b then .norm {s with P := List.replicate (b - 1) true}.st
      else .halt false) 2 := by
  rcases b with _ | b
  · exact (ExecLe.pop_nil (by simpa using hP) (ExecLe.halt false _)).cast (by simp) (by omega)
  · rw [if_pos (by omega), Nat.add_sub_cancel]
    exact (ExecLe.pop_cons (b := true) (s := List.replicate b true)
      (by simp [hP, List.replicate_succ]) ((ExecLe.skip _).cast (by simp) le_rfl)).cast rfl
      (by omega)

theorem hcx_ex_edgeC (rows : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (b : ℕ)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hQ : s.Q = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = []) (hRF : s.RF = [])
    (hCT : s.CT = []) (hX : s.X.length ≤ Nb) (hY : s.Y.length ≤ Nb)
    (hP : s.P = List.replicate b true) :
    ExecLe hcx_edgeC s.st (if hv_edgeB rows s.X s.Y then .norm s.st
      else if 0 < b then .norm {s with P := List.replicate (b - 1) true}.st else .halt false)
      (10 * s.M.length + 52 * Nb + 2 * hv_Tsc Nb rows + 52) := by
  have h1 := hv_ex_scan67 rows Nb s false hsep hM hQ hCC hG hT (by simp [hH, CookLevin.fl])
    hRF hCT hX hY
  have h2 := hv_ex_scan76 rows Nb {s with H := CookLevin.fl (false || hv_goS s.Y rows s.X)}
    (false || hv_goS s.Y rows s.X) hsep hM hQ hCC hG hT rfl hRF hCT hX hY
  simp only at h2
  unfold hv_edgeB
  cases hb : (hv_goS s.Y rows s.X || hv_goS s.X rows s.Y)
  · have hs : ({({s with H := CookLevin.fl (false || hv_goS s.Y rows s.X)} : hv_HS) with
        H := CookLevin.fl ((false || hv_goS s.Y rows s.X) || hv_goS s.X rows s.Y)}) = s := by
      rw [Bool.false_or, hb]; cases s; simp_all [CookLevin.fl]
    rw [hs] at h2
    have h3 := hcx_ex_dec s b hP
    simp only [Bool.false_eq_true, if_false]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [if_neg (by omega)] at h3 ⊢
      refine (h1.seq_norm (h2.seq_norm (ExecLe.pop_nil (by simp [hH]) h3))).cast ?_ (by omega)
      rfl
    · rw [if_pos hb0] at h3 ⊢
      exact (h1.seq_norm (h2.seq_norm (ExecLe.pop_nil (by simp [hH]) h3))).cast rfl (by omega)
  · refine (h1.seq_norm (h2.seq_norm (ExecLe.pop_cons (b := true) (s := []) ?_
      (ExecLe.skip _)))).cast ?_ (by omega)
    · simp [Bool.false_or, hb, CookLevin.fl]
    · simp only [if_true]; congr 1; cases s; simp_all

/-! ## One step of the main loop -/

/-- The edge from `X` to `Y` is present, or one unit of budget is left. -/
def hcx_ok (rows : List (List SatSym)) (X Y : Str) (b : ℕ) : Bool :=
  hv_edgeB rows X Y || decide (0 < b)

/-- The budget after the step from `X` to `Y`. -/
def hcx_nb (rows : List (List SatSym)) (X Y : Str) (b : ℕ) : ℕ :=
  if hv_edgeB rows X Y then b else b - 1

/-- Read the next block, check the current block and the edge (or pay for it), shift. -/
def hcx_body : Cmd :=
  .seq hv_takeN (.seq hv_permC (.seq hcx_edgeC (.seq (drain 6) (hv_mvo 7 6))))

theorem hcx_ex_body (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (hi : hv_Inv rows n s) (b : ℕ) (hP : s.P = List.replicate b true) :
    ExecLe hcx_body s.st
      (if hv_permOk s.X s.S && hcx_ok rows s.X (hv_tk n s.R) b then
        .norm {s with R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S, P := List.replicate (hcx_nb rows s.X (hv_tk n s.R) b) true}.st
      else .halt false) (hv_Tb n s.M.length (hv_Tsc n rows)) := by
  have h1 := hv_ex_takeN n s hi.hN hi.hK hi.hT hi.hY
  have h2 := hv_ex_permC {s with R := s.R.drop n, Y := hv_tk n s.R} hi.hXC hi.hF hi.hT
    (by simp [hi.hX, hi.hS])
  simp only at h2
  have h3 := hcx_ex_edgeC rows n
    {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S} b hsep hi.hM hi.hQ hi.hCC
    hi.hG hi.hT hi.hH hi.hRF hi.hCT (by simp [hi.hX]) (by simp [hv_length_tk]) hP
  simp only at h3
  have hTb : 10 * n + 8 + (12 * s.X.length + 10 + (10 * s.M.length + 52 * n + 2 * hv_Tsc n rows +
      52 + (2 * s.X.length + 2 + (4 * (hv_tk n s.R).length + 4)))) ≤
      hv_Tb n s.M.length (hv_Tsc n rows) := by
    simp only [hv_Tb, hv_length_tk, hi.hX]; omega
  by_cases hp : hv_permOk s.X s.S = true
  · rw [if_pos hp] at h2
    by_cases he : hv_edgeB rows s.X (hv_tk n s.R) = true
    · rw [if_pos he] at h3
      rw [if_pos (by simp [hp, he, hcx_ok])]
      have h4 := hv_ex_drain 6 {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S}.st
      simp only [hv_u6, hv_st6] at h4
      have h5 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
        {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, X := []}.st
        (by simpa using hi.hT)
      simp only [hv_u6, hv_st6, hv_u7, hv_st7, List.append_nil] at h5
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ hTb
      have hY := hi.hY
      congr 1; cases s; simp_all [hcx_nb]
    · rw [if_neg he] at h3
      by_cases hb : 0 < b
      · rw [if_pos hb] at h3
        rw [if_pos (by simp [hp, hb, hcx_ok])]
        have h4 := hv_ex_drain 6 {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, P := List.replicate (b - 1) true}.st
        simp only [hv_u6, hv_st6] at h4
        have h5 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
          {s with R := s.R.drop n, Y := hv_tk n s.R, S := hv_orV s.X s.S, P := List.replicate (b - 1) true, X := []}.st (by simpa using hi.hT)
        simp only [hv_u6, hv_st6, hv_u7, hv_st7, List.append_nil] at h5
        refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ hTb
        have hY := hi.hY
        congr 1; cases s; simp_all [hcx_nb]
      · rw [if_neg hb] at h3
        rw [if_neg (by simp [hp, he, hb, hcx_ok])]
        exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl (by omega)
  · rw [if_neg hp] at h2
    rw [if_neg (by simp [hp])]
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-! ## The main loop -/

/-- The last iteration: check the last block against the copy `Z` of `B_0`. -/
def hcx_finB : Cmd := .seq (drain 0) (.seq (hv_mvo 8 0) (.seq hcx_body (.halt true)))

def hcx_mainL : Cmd := .loop (.pop 5 hcx_finB hcx_body hcx_body)

/-- What the main loop computes (`k`: the remaining ordinary iterations, `b`: the budget). -/
def hcx_mainF (rows : List (List SatSym)) (n : ℕ) (Z : Str) : ℕ → Str → Str → Str → ℕ → Bool
  | 0, _, X, S, b => hv_permOk X S && hcx_ok rows X (hv_tk n Z) b
  | k + 1, R, X, S, b => hv_permOk X S && hcx_ok rows X (hv_tk n R) b &&
      hcx_mainF rows n Z k (R.drop n) (hv_tk n R) (hv_orV X S) (hcx_nb rows X (hv_tk n R) b)

theorem hcx_ex_mainL (rows : List (List SatSym)) (n Lr : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS) (b : ℕ), hv_Inv rows n s → s.P = List.replicate b true →
    s.I = List.replicate k true → s.R.length ≤ Lr → s.Z.length = n →
    ExecLe hcx_mainL s.st (.halt (hcx_mainF rows n s.Z k s.R s.X s.S b))
      ((k + 1) * (hv_Tb n s.M.length (hv_Tsc n rows) + 1) + 2 * Lr + 4 * n + 10)
  | 0, s, b, hi, hP, hI, hR, hZ => by
    have h1 := hv_ex_drain 0 s.st
    simp only [hv_u0, hv_st0] at h1
    have h2 := hv_ex_mvo (a := 8) (b := 0) (by decide) (by decide) (by decide)
      {s with R := []}.st (by simpa using hi.hT)
    simp only [hv_u0, hv_st0, hv_u8, hv_st8, List.append_nil] at h2
    have hi' : hv_Inv rows n {s with R := s.Z, Z := []} := by
      obtain ⟨⟩ := hi; constructor <;> assumption
    have h3 := hcx_ex_body rows n hsep _ hi' b hP
    simp only at h3
    have hfin : ExecLe hcx_finB s.st (.halt (hcx_mainF rows n s.Z 0 s.R s.X s.S b))
        (2 * s.R.length + 2 + (4 * s.Z.length + 4 + (hv_Tb n s.M.length (hv_Tsc n rows) + 1))) := by
      simp only [hcx_mainF, hcx_finB]
      by_cases hc : (hv_permOk s.X s.S && hcx_ok rows s.X (hv_tk n s.Z) b) = true
      · rw [if_pos hc] at h3
        exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.halt true _)))).cast (by simp [hc])
          le_rfl
      · rw [if_neg hc] at h3
        exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast
          (by simp only [Bool.not_eq_true] at hc; rw [hc]) (by omega)
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) hfin)).cast rfl ?_
    simp only [hZ]; omega
  | k + 1, s, b, hi, hP, hI, hR, hZ => by
    have hb := hcx_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption) b hP
    simp only at hb
    simp only [hcx_mainF]
    by_cases hc : (hv_permOk s.X s.S && hcx_ok rows s.X (hv_tk n s.R) b) = true
    · rw [if_pos hc] at hb
      have hi' : hv_Inv rows n
          {s with I := List.replicate k true, R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S, P := List.replicate (hcx_nb rows s.X (hv_tk n s.R) b) true} := by
        obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := hcx_ex_mainL rows n Lr hsep k _ _ hi' rfl rfl (by simp; omega) hZ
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

end Pnp.Karp.HamComp
