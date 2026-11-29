import Pnp.Karp.Between
import Pnp.Karp.HamNP

/-!
# BETWEENNESS ∈ NP: semantics and the small commands of the verifier

The certificate `y : List Bool` is read as segments `true^{v} false`: the value of element `a`
is `btv_val y a`, the number of leading `true`s after skipping `a` segments (`btv_sk`).

The verifier uses the record `hv_HS` of the HAMILTONIAN CYCLE verifier: `0` the certificate `R`
(kept), `1` the code `M` of the rows, `3` a working copy `Q` of the certificate, `4` the unary
`n`, `5` a copy `I` of `n`, `6` the current element `X` (unary), `7`, `8`, `9`, `11` the values
(`Y`, `Z`, `S`, `K`), `10` the temporary, `13` the comparison flag `F`.

* `btv_rd`: read a row into `X` (unary), or halt with `b` if there is no row left;
* `btv_look`: halt `false` unless `X < n`, else replace `X` by its value on `Y`;
* `btv_cmp`: compare two unary stacks, empty them, continue by the outcome;
* `btv_btw`: the betweenness test of the values `S, Z / K, Y`.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Segments of the certificate -/

/-- Drop the first segment (up to and including the first `false`). -/
def btv_sk : Str → Str
  | [] => []
  | false :: y => y
  | true :: y => btv_sk y

/-- The number of leading `true`s. -/
def btv_hd : Str → ℕ
  | true :: y => btv_hd y + 1
  | _ => 0

/-- The value of element `a`: the length of segment `a`. -/
def btv_val (y : Str) (a : ℕ) : ℕ := btv_hd (btv_sk^[a] y)

/-- The betweenness test on values. -/
def btv_bw (p q r : ℕ) : Bool := decide ((p < q ∧ q < r) ∨ (r < q ∧ q < p))

theorem btv_length_sk : ∀ W : Str, (btv_sk W).length ≤ W.length
  | [] => le_rfl
  | false :: y => by simp [btv_sk]
  | true :: y => by have := btv_length_sk y; simp [btv_sk]; omega

theorem btv_hd_le : ∀ W : Str, btv_hd W ≤ W.length
  | [] => by simp [btv_hd]
  | false :: y => by simp [btv_hd]
  | true :: y => by have := btv_hd_le y; simp [btv_hd]; omega

theorem btv_length_skn (y : Str) : ∀ a : ℕ, (btv_sk^[a] y).length ≤ y.length
  | 0 => le_rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply']
    exact (btv_length_sk _).trans (btv_length_skn y a)

theorem btv_val_le (y : Str) (a : ℕ) : btv_val y a ≤ y.length :=
  (btv_hd_le _).trans (btv_length_skn y a)

/-! ## Reading a row -/

/-- Read the next row of `M` into `X` (unary); halt with `e` if there is no row. -/
def btv_rd (b : Bool) : Cmd :=
  .loop (.pop 1 (.halt b) (.pop 1 (.halt false) .brk (.push 6 true))
    (.pop 1 (.halt false) (.push 6 true) (.push 6 true)))

theorem btv_ex_rd_nil (b : Bool) (s : hv_HS) (hM : s.M = []) :
    ExecLe (btv_rd b) s.st (.halt b) 2 :=
  ExecLe.loop_halt (ExecLe.pop_nil (by simp [hM]) (ExecLe.halt b _))

theorem btv_ex_rd (b : Bool) (Q : Str) : ∀ (r : List SatSym) (s : hv_HS), sep ∉ r →
    s.M = r.flatMap ic ++ false :: false :: Q →
    ExecLe (btv_rd b) s.st
      (.norm {s with M := Q, X := List.replicate r.length true ++ s.X}.st) (3 * r.length + 3)
  | [], s, _, hM => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hM])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.brk _)))).cast ?_ (by simp)
    simp
  | x :: r, s, hr, hM => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set M1 := r.flatMap ic ++ false :: false :: Q
    have ih := btv_ex_rd b Q r {s with M := M1, X := true :: s.X} hr' rfl
    have hb : ExecLe (.pop 1 (.halt b) (.pop 1 (.halt false) .brk (.push 6 true))
        (.pop 1 (.halt false) (.push 6 true) (.push 6 true))) s.st
        (.norm {s with M := M1, X := true :: s.X}.st) 3 := by
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        exact ExecLe.pop_cons (b := false) (s := true :: M1)
          (by simp [hM, ic, M1]) (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            ((ExecLe.push 6 true _).cast (by simp) le_rfl))
      | pos =>
        exact ExecLe.pop_cons (b := true) (s := false :: M1)
          (by simp [hM, ic, M1]) (ExecLe.pop_cons (b := false) (s := M1) (by simp)
            ((ExecLe.push 6 true _).cast (by simp) le_rfl))
      | neg =>
        exact ExecLe.pop_cons (b := true) (s := true :: M1)
          (by simp [hM, ic, M1]) (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            ((ExecLe.push 6 true _).cast (by simp) le_rfl))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [List.replicate_succ']

/-! ## Looking up a value -/

/-- Skip one segment of `Q`. -/
def btv_skS : Cmd := .loop (.pop 3 .brk .brk .skip)

theorem btv_ex_skS : ∀ (W : Str) (s : hv_HS), s.Q = W →
    ExecLe btv_skS s.st (.norm {s with Q := btv_sk W}.st) (2 * W.length + 2)
  | [], s, hQ => (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hQ]) (ExecLe.brk _))).cast
      (by congr 1; simp [btv_sk, ← hQ]) (by simp)
  | false :: W, s, hQ => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := W)
      (by simp [hQ]) (ExecLe.brk _))).cast (by simp [btv_sk]) (by simp)
  | true :: W, s, hQ => by
    have ih := btv_ex_skS W {s with Q := W} rfl
    have hs : ExecLe .skip (update s.st 3 W) (.norm {s with Q := W}.st) 1 :=
      (ExecLe.skip _).cast (by simp) le_rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := W) (by simp [hQ]) hs)
      ih).cast (by simp [btv_sk]) (by simp; omega)

def btv_skB : Cmd := .pop 5 (.halt false) btv_skS btv_skS

/-- Skip `X` segments of `Q`, counting down `I` (halt `false` if `I` runs out). -/
def btv_skL : Cmd := .loop (.pop 6 .brk btv_skB btv_skB)

theorem btv_ex_skL (L : ℕ) : ∀ (a m : ℕ) (W : Str) (s : hv_HS), s.X = List.replicate a true →
    s.I = List.replicate m true → s.Q = W → W.length ≤ L →
    ExecLe btv_skL s.st (if a ≤ m then
      .norm {s with X := [], I := List.replicate (m - a) true, Q := btv_sk^[a] W}.st
      else .halt false) (a * (2 * L + 6) + 2)
  | 0, m, W, s, hX, hI, hQ, _ => by
    rw [if_pos (Nat.zero_le _)]
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hX]) (ExecLe.brk _))).cast ?_ (by simp)
    congr 1; cases s; simp_all
  | a + 1, 0, W, s, hX, hI, hQ, _ => by
    rw [if_neg (by omega)]
    refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate a true)
      (by simp [hX, List.replicate_succ]) (ExecLe.pop_nil (by simp [hI])
        (ExecLe.halt false _)))).cast rfl (by nlinarith)
  | a + 1, m + 1, W, s, hX, hI, hQ, hW => by
    have h1 := btv_ex_skS W {s with X := List.replicate a true, I := List.replicate m true}
      (by simp [hQ])
    have hb : ExecLe (.pop 6 .brk btv_skB btv_skB) s.st
        (.norm {s with X := List.replicate a true, I := List.replicate m true, Q := btv_sk W}.st) (2 * L + 6) :=
      (ExecLe.pop_cons (b := true) (s := List.replicate a true)
        (by simp [hX, List.replicate_succ]) (ExecLe.pop_cons (b := true)
          (s := List.replicate m true) (by simp [hI, List.replicate_succ])
          (by simpa using h1))).cast rfl (by omega)
    have ih := btv_ex_skL L a m (btv_sk W) {s with X := List.replicate a true, I := List.replicate m true, Q := btv_sk W} rfl rfl rfl ((btv_length_sk W).trans hW)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.add_mul]; omega)
    by_cases ha : a ≤ m
    · rw [if_pos ha, if_pos (by omega)]
      simp [Function.iterate_succ_apply]
    · rw [if_neg ha, if_neg (by omega)]

/-- Count the leading `true`s of `Q` onto `Y`. -/
def btv_hdL : Cmd := .loop (.pop 3 .brk .brk (.push 7 true))

theorem btv_ex_hdL : ∀ (W : Str) (s : hv_HS), s.Q = W →
    ExecLe btv_hdL s.st
      (.norm {s with Q := btv_sk W, Y := List.replicate (btv_hd W) true ++ s.Y}.st)
      (2 * W.length + 2)
  | [], s, hQ => (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hQ]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [btv_sk, btv_hd]) (by simp)
  | false :: W, s, hQ => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := W)
      (by simp [hQ]) (ExecLe.brk _))).cast (by simp [btv_sk, btv_hd]) (by simp)
  | true :: W, s, hQ => by
    have ih := btv_ex_hdL W {s with Q := W, Y := true :: s.Y} rfl
    have hs : ExecLe (.push 7 true) (update s.st 3 W) (.norm {s with Q := W, Y := true :: s.Y}.st) 1 :=
      (ExecLe.push 7 true _).cast (by simp) le_rfl
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := W) (by simp [hQ]) hs)
      ih).cast ?_ (by simp; omega)
    simp [btv_sk, btv_hd, List.replicate_succ']

/-- Look up the value of `X` (halt `false` unless `X < n`). -/
def btv_look : Cmd :=
  .seq (copyVia 0 3 10) (.seq (copyVia 4 5 10) (.seq btv_skL
    (.seq (.pop 5 (.halt false) (drain 5) (drain 5)) (.seq btv_hdL (drain 3)))))

/-- Cost bound of a lookup. -/
def btv_Tlk (L : ℕ) : ℕ := L * (2 * L + 6) + 16 * L + 20

theorem btv_ex_look (L a n : ℕ) (s : hv_HS) (hX : s.X = List.replicate a true)
    (hN : s.N = List.replicate n true) (hQ : s.Q = []) (hI : s.I = []) (hT : s.T = [])
    (hY : s.Y = []) (hy : s.R.length ≤ L) (hn : n ≤ L) (ha : a ≤ L) :
    ExecLe btv_look s.st (if a < n then
      .norm {s with X := [], Y := List.replicate (btv_val s.R a) true}.st else .halt false)
      (btv_Tlk L) := by
  set s1 := {s with Q := s.R}
  have h1 : ExecLe (copyVia 0 3 10) s.st (.norm s1.st) (5 * s.R.length + 4) :=
    (hv_ex_copy (a := 0) (b := 3) (by decide) (by decide) (by decide) s.st (by simp [hT])).cast
      (by simp [s1, hQ]) (by simp)
  set s2 := {s1 with I := List.replicate n true}
  have h2 : ExecLe (copyVia 4 5 10) s1.st (.norm s2.st) (5 * n + 4) :=
    (hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s1.st
      (by simp [s1, hT])).cast (by simp [s1, s2, hN, hI]) (by simp [s1, hN])
  have h3 := btv_ex_skL L a n s.R s2 (by simp [s2, s1, hX]) rfl (by simp [s2, s1]) hy
  have hR : (btv_sk^[a] s.R).length ≤ L := (btv_length_skn _ _).trans hy
  by_cases han : a < n
  · rw [if_pos (by omega)] at h3
    rw [if_pos han]
    set s3 := {s2 with X := [], I := List.replicate (n - a) true, Q := btv_sk^[a] s.R}
    obtain ⟨k, hk⟩ : ∃ k, n - a = k + 1 := ⟨n - a - 1, by omega⟩
    have h4 := hv_ex_drain 5 (update s3.st 5 (List.replicate k true))
    simp only [hv_u5, update_self] at h4
    have h4' : ExecLe (.pop 5 (.halt false) (drain 5) (drain 5)) s3.st
        (.norm {s3 with I := []}.st) (2 * L + 3) :=
      (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [s3, hk, List.replicate_succ]) (by simpa using h4)).cast
        (by simp [s3]) (by simp; omega)
    have h5 := btv_ex_hdL (btv_sk^[a] s.R) {s3 with I := []} rfl
    have h6 := hv_ex_drain 3 {s3 with I := [], Q := btv_sk (btv_sk^[a] s.R), Y := List.replicate (btv_hd (btv_sk^[a] s.R)) true ++ s3.Y}.st
    simp only [hv_u3, hv_st3] at h6
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
    · simp [s3, s2, s1, btv_val, hY, hQ, hI]
    · have := btv_length_sk (btv_sk^[a] s.R)
      have : a * (2 * L + 6) ≤ L * (2 * L + 6) := Nat.mul_le_mul_right _ ha
      unfold btv_Tlk; omega
  · rw [if_neg han]
    have h4 : ExecLe (.seq btv_skL (.seq (.pop 5 (.halt false) (drain 5) (drain 5))
        (.seq btv_hdL (drain 3)))) s2.st (.halt false) (a * (2 * L + 6) + 4) := by
      by_cases ha' : a ≤ n
      · rw [if_pos ha'] at h3
        have hz : n - a = 0 := by omega
        refine (h3.seq_norm (ExecLe.seq_halt (ExecLe.pop_nil (by simp [hz])
          (ExecLe.halt false _)))).cast rfl (by omega)
      · rw [if_neg ha'] at h3
        exact (ExecLe.seq_halt h3).mono (by omega)
    refine (h1.seq_norm (h2.seq_norm h4)).cast rfl ?_
    have : a * (2 * L + 6) ≤ L * (2 * L + 6) := Nat.mul_le_mul_right _ ha
    unfold btv_Tlk; omega

end Pnp.Karp.Between
