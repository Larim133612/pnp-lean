import Pnp.Karp.Longest
import Pnp.Karp.HPathNP

/-!
# LONGEST PATH ∈ NP: the verifier program

Adapted from the HAMILTONIAN PATH verifier (`Pnp/Karp/HPathVer.lean`).  The instance has rows
`kr :: sr :: tr :: G`; the certificate is `y = 1^a 0 B_0 B_1 … B_a` with blocks of `n = |G|`
bits.  The verifier counts `n = |rows| - 3`, reads `a` (the unary prefix) into the iteration
counter, reads `B_0`, strips the rows `kr`, `sr`, `tr` from the matrix code (checking `|kr| ≤ a`
and that `B_0` has bit `|sr|`), runs the main loop of `hv_body` (permutation and edge checks)
`a` times, and finally checks the last block (permutation check, bit `|tr|`).

Stack `2` (`P`, unused by the Hamiltonian machinery) holds the unary numbers `|kr|`, `|sr|`,
`|tr|` in turn.
-/

namespace Pnp.Karp.Longest

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Stripping the first row of the matrix code into `P` -/

def lpv_stB : Cmd :=
  .pop 1 .brk (.pop 1 .brk .brk (.push 2 true)) (.pop 1 .brk (.push 2 true) (.push 2 true))

def lpv_strip : Cmd := .loop lpv_stB

theorem lpv_ex_stripR : ∀ (r : List SatSym) (rest : Str) (s : hv_HS), sep ∉ r →
    s.M = r.flatMap ic ++ (false :: false :: rest) →
    ExecLe lpv_strip s.st
      (.norm {s with M := rest, P := List.replicate r.length true ++ s.P}.st) (3 * r.length + 3)
  | [], rest, s, _, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: rest) (by simp [h])
      (ExecLe.pop_cons (b := false) (s := rest) (by simp) (ExecLe.brk _)))).cast ?_ (by omega)
    simp
  | x :: r, rest, s, hx, h => by
    have hr : sep ∉ r := fun hm => hx (List.mem_cons_of_mem _ hm)
    have ih := lpv_ex_stripR r rest
      { s with M := r.flatMap ic ++ (false :: false :: rest), P := true :: s.P } hr rfl
    simp only at ih
    have e : List.replicate (x :: r).length true ++ s.P =
        List.replicate r.length true ++ true :: s.P := by
      simp [List.replicate_succ']
    rw [e]
    cases x with
    | sep => exact absurd (List.mem_cons_self) hx
    | zero =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false)
        (s := true :: (r.flatMap ic ++ (false :: false :: rest))) (by simp [h, ic])
        (ExecLe.pop_cons (b := true) (s := r.flatMap ic ++ (false :: false :: rest)) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast rfl (by simp; omega)
    | pos =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true)
        (s := false :: (r.flatMap ic ++ (false :: false :: rest))) (by simp [h, ic])
        (ExecLe.pop_cons (b := false) (s := r.flatMap ic ++ (false :: false :: rest)) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast rfl (by simp; omega)
    | neg =>
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true)
        (s := true :: (r.flatMap ic ++ (false :: false :: rest))) (by simp [h, ic])
        (ExecLe.pop_cons (b := true) (s := r.flatMap ic ++ (false :: false :: rest)) (by simp)
          ((ExecLe.push 2 true _).cast (by simp) le_rfl))) ih).cast rfl (by simp; omega)

theorem lpv_ex_strip (rows : List (List SatSym)) (hsep : ∀ r ∈ rows, sep ∉ r) (s : hv_HS)
    (h : s.M = enc rows) :
    ExecLe lpv_strip s.st
      (.norm {s with M := enc rows.tail, P := List.replicate (rows.headD []).length true ++ s.P}.st)
      (3 * (rows.headD []).length + 3) := by
  cases rows with
  | nil =>
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [h, enc]) (ExecLe.brk _))).cast ?_
      (by omega)
    congr 1; cases s; simp_all [enc]
  | cons r rows =>
    have := lpv_ex_stripR r (enc rows) s (hsep r (by simp))
      (by simp [h, enc, List.flatMap_cons, List.flatMap_append, ic])
    exact this

/-! ## `N := N - 3` -/

theorem lpv_ex_p1 (m : ℕ) (s : hv_HS) (hN : s.N = List.replicate m true) :
    ExecLe (.pop 4 .skip .skip .skip) s.st (.norm {s with N := List.replicate (m - 1) true}.st)
      2 :=
  (hv_pop3 (ExecLe.skip _)).cast (by simp [hN, List.tail_replicate]) le_rfl

def lpv_m3 : Cmd := .seq (.pop 4 .skip .skip .skip) (.seq (.pop 4 .skip .skip .skip)
  (.pop 4 .skip .skip .skip))

theorem lpv_ex_m3 (m : ℕ) (s : hv_HS) (hN : s.N = List.replicate m true) :
    ExecLe lpv_m3 s.st (.norm {s with N := List.replicate (m - 3) true}.st) 6 := by
  have h1 := lpv_ex_p1 m s hN
  have h2 := lpv_ex_p1 (m - 1) {s with N := List.replicate (m - 1) true} rfl
  have h3 := lpv_ex_p1 (m - 1 - 1) {s with N := List.replicate (m - 1 - 1) true} rfl
  simp only at h2 h3
  exact (h1.seq_norm (h2.seq_norm h3)).cast (by rw [show m - 1 - 1 - 1 = m - 3 by omega])
    le_rfl

/-! ## The unary prefix of the certificate -/

/-- The number of leading `true` bits. -/
def lpv_lead : Str → ℕ
  | true :: R => lpv_lead R + 1
  | _ => 0

/-- What follows the leading `true` bits and one more bit. -/
def lpv_rest : Str → Str
  | true :: R => lpv_rest R
  | false :: R => R
  | [] => []

theorem lpv_lead_le : ∀ R : Str, lpv_lead R ≤ R.length
  | [] => le_rfl
  | false :: _ => by simp [lpv_lead]
  | true :: R => by simp [lpv_lead]; exact lpv_lead_le R

theorem lpv_rest_le : ∀ R : Str, (lpv_rest R).length ≤ R.length
  | [] => le_rfl
  | false :: _ => by simp [lpv_rest]
  | true :: R => by simp [lpv_rest]; have := lpv_rest_le R; omega

def lpv_pfL : Cmd := .loop (.pop 0 .brk .brk (.push 5 true))

theorem lpv_ex_pfL : ∀ (R : Str) (s : hv_HS), s.R = R →
    ExecLe lpv_pfL s.st
      (.norm {s with R := lpv_rest R, I := List.replicate (lpv_lead R) true ++ s.I}.st)
      (2 * R.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [lpv_rest, lpv_lead]) (by omega)
  | false :: R, s, h => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := R)
      (by simpa using h) (ExecLe.brk _))).cast (by simp [lpv_rest, lpv_lead]) (by simp)
  | true :: R, s, h => by
    have ih := lpv_ex_pfL R {s with R := R, I := true :: s.I} rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := R) (by simpa using h)
      ((ExecLe.push 5 true _).cast (by simp) le_rfl)) ih).cast ?_ (by simp; omega)
    simp [lpv_rest, lpv_lead, List.replicate_succ']

/-! ## The check `|P| ≤ |I|` -/

def lpv_cmpL : Cmd :=
  .loop (.pop 2 .brk (.pop 11 (.halt false) .skip .skip) (.pop 11 (.halt false) .skip .skip))

theorem lpv_ex_cmpL : ∀ (p m : ℕ) (s : hv_HS), s.P = List.replicate p true →
    s.K = List.replicate m true →
    ExecLe lpv_cmpL s.st (if p ≤ m then .norm {s with P := [], K := List.replicate (m - p) true}.st
      else .halt false) (3 * p + 2)
  | 0, m, s, hP, hK => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hP)
      (ExecLe.brk _))).cast (by congr 1; cases s; simp_all) (by omega)
  | p + 1, 0, s, hP, hK => (ExecLe.loop_halt (ExecLe.pop_cons (b := true)
      (s := List.replicate p true) (by simp [hP, List.replicate_succ])
      (ExecLe.pop_nil (by simpa using hK) (ExecLe.halt false _)))).cast (by simp) (by omega)
  | p + 1, m + 1, s, hP, hK => by
    have ih := lpv_ex_cmpL p m {s with P := List.replicate p true, K := List.replicate m true}
      rfl rfl
    simp only at ih
    have hst : ExecLe (.pop 2 .brk (.pop 11 (.halt false) .skip .skip)
        (.pop 11 (.halt false) .skip .skip)) s.st
        (.norm {s with P := List.replicate p true, K := List.replicate m true}.st) 3 :=
      (ExecLe.pop_cons (b := true) (s := List.replicate p true)
        (by simp [hP, List.replicate_succ]) (ExecLe.pop_cons (b := true)
          (s := List.replicate m true) (by simp [hK, List.replicate_succ])
          ((ExecLe.skip _).cast (by simp) le_rfl)))
    by_cases hpm : p ≤ m
    · rw [if_pos hpm] at ih; rw [if_pos (by omega)]
      exact (ExecLe.loop_norm hst ih).cast (by simp) (by omega)
    · rw [if_neg hpm] at ih; rw [if_neg (by omega)]
      exact (ExecLe.loop_norm hst ih).cast rfl (by omega)

def lpv_cmp : Cmd := .seq (copyVia 5 11 10) (.seq lpv_cmpL (drain 11))

theorem lpv_ex_cmp (p a : ℕ) (s : hv_HS) (hP : s.P = List.replicate p true)
    (hI : s.I = List.replicate a true) (hK : s.K = []) (hT : s.T = []) :
    ExecLe lpv_cmp s.st (if p ≤ a then .norm {s with P := []}.st else .halt false)
      (8 * a + 3 * p + 10) := by
  have h1 := hv_ex_copy (a := 5) (b := 11) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st5, hv_st11, hv_u11, hK, List.append_nil] at h1
  have h2 := lpv_ex_cmpL p a {s with K := s.I} hP hI
  simp only at h2
  by_cases hpa : p ≤ a
  · rw [if_pos hpa] at h2 ⊢
    have h3 := hv_ex_drain 11 {s with P := [], K := List.replicate (a - p) true}.st
    simp only [hv_u11, hv_st11] at h3
    have h4 := h1.seq_norm (h2.seq_norm h3)
    refine h4.cast ?_ ?_
    · congr 1; cases s; simp_all
    · simp [hI]; omega
  · rw [if_neg hpa] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by simp [hI]; omega)

/-! ## The check `X[|P|] = true` -/

def lpv_cbL : Cmd := .loop (.pop 2 .brk (.pop 12 .skip .skip .skip) (.pop 12 .skip .skip .skip))

theorem lpv_ex_cbL : ∀ (p : ℕ) (s : hv_HS), s.P = List.replicate p true →
    ExecLe lpv_cbL s.st (.norm {s with P := [], XC := s.XC.drop p}.st) (3 * p + 2)
  | 0, s, hP => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hP) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | p + 1, s, hP => by
    have ih := lpv_ex_cbL p {s with P := List.replicate p true, XC := s.XC.tail} rfl
    simp only at ih
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate p true)
      (by simp [hP, List.replicate_succ]) ((hv_pop3 (ExecLe.skip _)).cast (by simp) le_rfl))
      ih).cast ?_ (by omega)
    simp [List.drop_tail]

def lpv_cbF : Cmd := .pop 12 (.halt false) (.halt false) .skip

def lpv_cb : Cmd := .seq (copyVia 6 12 10) (.seq lpv_cbL (.seq lpv_cbF (drain 12)))

theorem lpv_ex_cb (p : ℕ) (s : hv_HS) (hP : s.P = List.replicate p true) (hXC : s.XC = [])
    (hT : s.T = []) :
    ExecLe lpv_cb s.st (if s.X.getD p false then .norm {s with P := []}.st else .halt false)
      (7 * s.X.length + 3 * p + 10) := by
  have h1 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st6, hv_st12, hv_u12, hXC, List.append_nil] at h1
  have h2 := lpv_ex_cbL p {s with XC := s.X} hP
  simp only at h2
  have hg : s.X[p]? = (s.X.drop p).head? := by rw [List.head?_drop]
  rcases hd : s.X.drop p with _ | ⟨b, L⟩
  · have e : s.X.getD p false = false := by
      simp [List.getD_eq_getElem?_getD, hg, hd]
    rw [e]
    rw [hd] at h2
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt (ExecLe.pop_nil (by simp)
      (ExecLe.halt false _))))).cast (by simp) (by simp; omega)
  · have e : s.X.getD p false = b := by
      simp [List.getD_eq_getElem?_getD, hg, hd]
    rw [e]
    rw [hd] at h2
    have hL : L.length ≤ s.X.length := by
      have := congrArg List.length hd; simp at this; omega
    cases b
    · exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt (ExecLe.pop_cons (b := false) (s := L)
        (by simp) (ExecLe.halt false _))))).cast (by simp) (by simp; omega)
    · have h4 := hv_ex_drain 12 {s with P := [], XC := L}.st
      simp only [hv_u12, hv_st12] at h4
      refine (h1.seq_norm (h2.seq_norm ((ExecLe.pop_cons (b := true) (s := L) (by simp)
        ((ExecLe.skip _).cast (by simp) le_rfl)).seq_norm h4))).cast ?_ (by simp; omega)
      simp only [if_true]; congr 1; cases s; simp_all

/-! ## The main loop -/

/-- The last iteration: the permutation check and the bit `|P|` of the last block; accept. -/
def lpv_finB : Cmd := .seq hv_permC (.seq lpv_cb (.halt true))

def lpv_mainL : Cmd := .loop (.pop 5 lpv_finB hv_body hv_body)

/-- What the main loop computes (`k`: the remaining ordinary iterations, `t`: the last vertex). -/
def lpv_mainF (rows : List (List SatSym)) (n t : ℕ) : ℕ → Str → Str → Str → Bool
  | 0, _, X, S => hv_permOk X S && X.getD t false
  | k + 1, R, X, S => hv_permOk X S && hv_edgeB rows X (hv_tk n R) &&
      lpv_mainF rows n t k (R.drop n) (hv_tk n R) (hv_orV X S)

theorem lpv_ex_mainL (rows : List (List SatSym)) (n t : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), hv_Inv rows n s → s.I = List.replicate k true →
    s.P = List.replicate t true →
    ExecLe lpv_mainL s.st (.halt (lpv_mainF rows n t k s.R s.X s.S))
      ((k + 1) * (hv_Tb n s.M.length (hv_Tsc n rows) + 1) + 20 * n + 3 * t + 30)
  | 0, s, hi, hI, hP => by
    have h1 := hv_ex_permC s hi.hXC hi.hF hi.hT (by rw [hi.hS, hi.hX])
    have hfin : ExecLe lpv_finB s.st (.halt (lpv_mainF rows n t 0 s.R s.X s.S))
        (12 * s.X.length + 10 + (7 * s.X.length + 3 * t + 10 + 1)) := by
      simp only [lpv_mainF, lpv_finB]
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
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hI) hfin)).cast rfl ?_
    simp only [hi.hX, hv_Tb]; omega
  | k + 1, s, hi, hI, hP => by
    have hb := hv_ex_body rows n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [lpv_mainF]
    by_cases hc : (hv_permOk s.X s.S && hv_edgeB rows s.X (hv_tk n s.R)) = true
    · rw [if_pos hc] at hb
      have hi' : hv_Inv rows n
          {s with I := List.replicate k true, R := s.R.drop n, X := hv_tk n s.R, S := hv_orV s.X s.S} := by
        obtain ⟨⟩ := hi; constructor <;> simp_all [hv_length_tk, hv_length_orV]
      have ih := lpv_ex_mainL rows n t hsep k _ hi' rfl hP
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

end Pnp.Karp.Longest
