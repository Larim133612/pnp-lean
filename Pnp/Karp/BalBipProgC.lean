import Pnp.Karp.BalBipProgB

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH program, part 3: counting and arithmetic

Registers of this phase (`apv`): `5` = `k`, `6` = `n`, `7` = `Q`, `8` = `K`, `9` = `K + k`,
`19` = `c`, `20` = loop counter, `21` = temporary.

* `bcp_ex_arith`: from `k`, `n`, compute `c = k (k - 1) / 2` (as `0 + 1 + … + (k - 1)`),
  `Q = n - k - c`, `K = c + Q` and `K + k`;
* `bcp_ex_main`: on the code of `kr ++ sep :: rows.flatMap (· ++ [sep])` (stack `4`), count `k`
  (`sip_cnt`), keep the rows on stack `3`, count `n` (`mb_cntSep`), the arithmetic, the header
  `zero^K sep`, and the output rows (`bcp_ex_outRows`).
-/

namespace Pnp.Karp.BalBip

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso Pnp.Karp.MinCutB

/-! ## Registers -/

/-- The register map of the arithmetic phase: `5` = `k`, `6` = `n`, `7` = `q`, `8` = `K`,
`9` = `m`, `19` = `c`, `20` = loop counter, `21` = `t`; all other registers are empty. -/
def apv (k n q K m c s t : ℕ) : ℕ → ℕ := fun j =>
  if j = 5 then k else if j = 6 then n else if j = 7 then q else if j = 8 then K else if j = 9 then m else if j = 19 then c else if j = 20 then s else if j = 21 then t else 0

section ARegs
variable {k n q K m c s t : ℕ}
@[simp] theorem apv_5 : apv k n q K m c s t 5 = k := rfl
@[simp] theorem apv_6 : apv k n q K m c s t 6 = n := rfl
@[simp] theorem apv_7 : apv k n q K m c s t 7 = q := rfl
@[simp] theorem apv_8 : apv k n q K m c s t 8 = K := rfl
@[simp] theorem apv_9 : apv k n q K m c s t 9 = m := rfl
@[simp] theorem apv_19 : apv k n q K m c s t 19 = c := rfl
@[simp] theorem apv_20 : apv k n q K m c s t 20 = s := rfl
@[simp] theorem apv_21 : apv k n q K m c s t 21 = t := rfl
@[simp] theorem apv_10 : apv k n q K m c s t 10 = 0 := rfl
@[simp] theorem apv_11 : apv k n q K m c s t 11 = 0 := rfl
@[simp] theorem apv_12 : apv k n q K m c s t 12 = 0 := rfl
@[simp] theorem apv_13 : apv k n q K m c s t 13 = 0 := rfl
@[simp] theorem apv_14 : apv k n q K m c s t 14 = 0 := rfl
@[simp] theorem apv_15 : apv k n q K m c s t 15 = 0 := rfl
@[simp] theorem apv_16 : apv k n q K m c s t 16 = 0 := rfl
@[simp] theorem apv_17 : apv k n q K m c s t 17 = 0 := rfl
@[simp] theorem apv_18 : apv k n q K m c s t 18 = 0 := rfl
@[simp] theorem apv_u5 (x : ℕ) : update (apv k n q K m c s t) 5 x = apv x n q K m c s t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u6 (x : ℕ) : update (apv k n q K m c s t) 6 x = apv k x q K m c s t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u7 (x : ℕ) : update (apv k n q K m c s t) 7 x = apv k n x K m c s t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u8 (x : ℕ) : update (apv k n q K m c s t) 8 x = apv k n q x m c s t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u9 (x : ℕ) : update (apv k n q K m c s t) 9 x = apv k n q K x c s t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u19 (x : ℕ) : update (apv k n q K m c s t) 19 x = apv k n q K m x s t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u20 (x : ℕ) : update (apv k n q K m c s t) 20 x = apv k n q K m c x t := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
@[simp] theorem apv_u21 (x : ℕ) : update (apv k n q K m c s t) 21 x = apv k n q K m c s x := by
  funext j; simp only [apv, update_apply]; split_ifs <;> simp_all
end ARegs

theorem apv_zero : (fun _ : ℕ => (0 : ℕ)) = apv 0 0 0 0 0 0 0 0 := by
  funext j; simp only [apv]; split_ifs <;> rfl

theorem apv_bpv (q m : ℕ) : apv 0 0 q 0 m 0 0 0 = bpv q m 0 0 0 0 0 0 0 := by
  funext j
  by_cases h7 : j = 7
  · subst h7; rfl
  by_cases h9 : j = 9
  · subst h9; rfl
  have e1 : apv 0 0 q 0 m 0 0 0 j = 0 := by
    unfold apv; split_ifs <;> rfl
  have e2 : bpv q m 0 0 0 0 0 0 0 j = 0 := by
    unfold bpv; split_ifs <;> rfl
  rw [e1, e2]

/-! ## Arithmetic -/

theorem bcp_c_succ (j : ℕ) : bcp_c (j + 1) = bcp_c j + j := by
  unfold bcp_c
  rw [Nat.add_sub_cancel]
  have h : (j + 1) * j = j * (j - 1) + j * 2 := by
    rcases j with _ | j
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

def bcp_cB : Cmd := .seq (copyVia 21 19 11) (.push 21 true)

def bcp_dec : Cmd := .pop 7 .skip .skip .skip

theorem bcp_ex_dec {W O Q o : Str} (v : ℕ → ℕ) :
    ExecLe bcp_dec (st2 W O Q o v) (.norm (st2 W O Q o (update v 7 (v 7 - 1)))) 2 := by
  rcases h : v 7 with _ | x
  · refine (bcp_pop_nil (by norm_num) h (ExecLe.skip _)).cast ?_ le_rfl
    rw [Nat.zero_sub, ← h, update_eq_self]
  · exact (bcp_pop_cons (x := x) (by norm_num) h (ExecLe.skip _)).cast (by simp) le_rfl

def bcp_arith : Cmd :=
  .seq (copyVia 5 20 11) (.seq (sip_rep 20 bcp_cB) (.seq (drain 21) (.seq (copyVia 6 7 11)
    (.seq (copyVia 5 20 11) (.seq (sip_rep 20 bcp_dec) (.seq (copyVia 19 20 11)
      (.seq (sip_rep 20 bcp_dec) (.seq (copyVia 19 8 11) (.seq (copyVia 7 8 11)
        (.seq (copyVia 8 9 11) (copyVia 5 9 11)))))))))))

/-- The cost of `bcp_arith`. -/
def bcp_TA (k n c q K : ℕ) : ℕ :=
  k * (5 * k + 6) + 25 * k + 15 * c + 5 * n + 5 * q + 5 * K + 60

theorem bcp_ex_arith {W O o : Str} (k n : ℕ) :
    ExecLe bcp_arith (st2 W O [] o (apv k n 0 0 0 0 0 0))
      (.norm (st2 W O [] o (apv k n (n - k - bcp_c k) (bcp_c k + (n - k - bcp_c k))
        (bcp_c k + (n - k - bcp_c k) + k) (bcp_c k) 0 0)))
      (bcp_TA k n (bcp_c k) (n - k - bcp_c k) (bcp_c k + (n - k - bcp_c k))) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 5) (b := 20) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o (apv k n 0 0 0 0 0 0) rfl
  simp only [apv_20, apv_5, apv_u20, Nat.zero_add] at q1
  have q2 := mb_ex_repU (r := 20) bcp_cB k
    (fun j => st2 W O [] o (apv k n 0 0 0 (bcp_c j) (k - j) j)) (5 * k + 5)
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), apv_u20]
      have c1 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 21) (b := 19) (by norm_num)
        (by norm_num) (by decide) (by decide) (by decide) o
        (apv k n 0 0 0 (bcp_c j) (k - j - 1) j) rfl
      simp only [apv_19, apv_21, apv_u19] at c1
      have c2 := ex_push_reg (W := W) (O := O) (Q := []) (r := 21) (by norm_num) o
        (apv k n 0 0 0 (bcp_c j + j) (k - j - 1) j)
      simp only [apv_21, apv_u21] at c2
      refine (c1.seq_norm c2).cast ?_ (by omega)
      rw [bcp_c_succ, show k - j - 1 = k - (j + 1) by omega])
  simp only [Nat.sub_zero, Nat.sub_self] at q2
  have e0 : bcp_c 0 = 0 := rfl
  rw [e0] at q2
  have q3 := ex_drain_reg (W := W) (O := O) (Q := []) (r := 21) (by norm_num) o
    (apv k n 0 0 0 (bcp_c k) 0 k)
  simp only [apv_21, apv_u21] at q3
  have q4 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 6) (b := 7) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o (apv k n 0 0 0 (bcp_c k) 0 0) rfl
  simp only [apv_7, apv_6, apv_u7, Nat.zero_add] at q4
  have q5 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 5) (b := 20) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o (apv k n n 0 0 (bcp_c k) 0 0) rfl
  simp only [apv_20, apv_5, apv_u20, Nat.zero_add] at q5
  have q6 := mb_ex_repU (r := 20) bcp_dec k
    (fun j => st2 W O [] o (apv k n (n - j) 0 0 (bcp_c k) (k - j) 0)) 2
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), apv_u20]
      refine (bcp_ex_dec (W := W) (O := O) (Q := []) (o := o) _).cast ?_ le_rfl
      simp only [apv_7, apv_u7]
      rw [show n - j - 1 = n - (j + 1) by omega, show k - j - 1 = k - (j + 1) by omega])
  simp only [Nat.sub_zero, Nat.sub_self] at q6
  have q7 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 19) (b := 20) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o (apv k n (n - k) 0 0 (bcp_c k) 0 0) rfl
  simp only [apv_20, apv_19, apv_u20, Nat.zero_add] at q7
  have q8 := mb_ex_repU (r := 20) bcp_dec (bcp_c k)
    (fun j => st2 W O [] o (apv k n (n - k - j) 0 0 (bcp_c k) (bcp_c k - j) 0)) 2
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), apv_u20]
      refine (bcp_ex_dec (W := W) (O := O) (Q := []) (o := o) _).cast ?_ le_rfl
      simp only [apv_7, apv_u7]
      rw [show n - k - j - 1 = n - k - (j + 1) by omega,
        show bcp_c k - j - 1 = bcp_c k - (j + 1) by omega])
  simp only [Nat.sub_zero, Nat.sub_self] at q8
  have q9 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 19) (b := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o
    (apv k n (n - k - bcp_c k) 0 0 (bcp_c k) 0 0) rfl
  simp only [apv_8, apv_19, apv_u8, Nat.zero_add] at q9
  have q10 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 7) (b := 8) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o
    (apv k n (n - k - bcp_c k) (bcp_c k) 0 (bcp_c k) 0 0) rfl
  simp only [apv_8, apv_7, apv_u8] at q10
  have q11 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 8) (b := 9) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o
    (apv k n (n - k - bcp_c k) (bcp_c k + (n - k - bcp_c k)) 0 (bcp_c k) 0 0) rfl
  simp only [apv_8, apv_9, apv_u9, Nat.zero_add] at q11
  have q12 := ex_copy_reg (W := W) (O := O) (Q := []) (a := 5) (b := 9) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) o
    (apv k n (n - k - bcp_c k) (bcp_c k + (n - k - bcp_c k)) (bcp_c k + (n - k - bcp_c k))
      (bcp_c k) 0 0) rfl
  simp only [apv_5, apv_9, apv_u9] at q12
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm (q11.seq_norm q12))))))))))).cast
    rfl ?_
  unfold bcp_TA
  have : k * (5 * k + 5 + 1) = k * (5 * k + 6) := rfl
  omega

/-! ## The main phase -/

theorem bcp_ex_copy43 {W O Q o : Str} (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (copyVia 4 3 11) (st2 W O Q o v) (.norm (st2 W (Q ++ O) Q o v)) (5 * Q.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _
    (by rw [st2_reg (by norm_num), hv]; rfl))).cast ?_ (by simp)
  rw [st2_3, st2_4, upd2_3]

def bcp_clean : Cmd := .seq (drain 5) (.seq (drain 6) (.seq (drain 8) (drain 19)))

def bcp_main : Cmd :=
  .seq sip_cnt (.seq (copyVia 4 3 11) (.seq mb_cntSep (.seq bcp_arith
    (.seq (mb_line 8 18 zero) (.seq bcp_clean bcp_outRows)))))

/-- The cost of the main phase. -/
def bcp_TM (k n S : ℕ) : ℕ :=
  3 * k + 3 + (10 * S + 4) + (3 * S + 2) +
    bcp_TA k n (bcp_c k) (n - k - bcp_c k) (bcp_c k + (n - k - bcp_c k)) +
    (9 * (bcp_c k + (n - k - bcp_c k)) + 9) +
    (2 * k + 2 + (2 * n + 2 + (2 * (bcp_c k + (n - k - bcp_c k)) + 2 + (2 * bcp_c k + 2)))) +
    ((bcp_c k + (n - k - bcp_c k) + k) * (bcp_TR n S (bcp_c k + (n - k - bcp_c k) + k)
      (n - k - bcp_c k) + 1) + 2)

theorem bcp_ex_main (W : Str) (kr : List SatSym) (rows : List (List SatSym)) (hsk : sep ∉ kr)
    (hs : ∀ r ∈ rows, sep ∉ r) :
    ExecLe bcp_main
      (st2 W [] ((kr ++ sep :: rows.flatMap (· ++ [sep])).flatMap ic) (rv []) (fun _ => 0))
      (.norm (st2 W ((rows.flatMap (· ++ [sep])).flatMap ic) []
        (rv ([] ++ List.replicate (bcp_c kr.length + (rows.length - kr.length -
          bcp_c kr.length)) zero ++ [sep] ++ (List.range (bcp_c kr.length + (rows.length -
            kr.length - bcp_c kr.length) + kr.length)).flatMap (fun u => bcp_out u 0 rows ++
              List.replicate (rows.length - kr.length - bcp_c kr.length) pos ++ [sep])))
        (bpv (rows.length - kr.length - bcp_c kr.length) 0 (bcp_c kr.length +
          (rows.length - kr.length - bcp_c kr.length) + kr.length) 0 0 0 0 0 0)))
      (bcp_TM kr.length rows.length (rows.flatMap (· ++ [sep])).length) := by
  unfold bcp_TM
  set R := rows.flatMap (· ++ [sep])
  set k := kr.length
  set n := rows.length
  set c := bcp_c k
  set q := n - k - c
  have m1 := sip_ex_cnt (W := W) (O := []) (rv []) R kr (apv 0 0 0 0 0 0 0 0) hsk
  simp only [apv_5, apv_u5, Nat.zero_add] at m1
  rw [← apv_zero] at m1
  have m2 := bcp_ex_copy43 (W := W) (O := []) (Q := R.flatMap ic) (o := rv [])
    (apv k 0 0 0 0 0 0 0) rfl
  rw [List.append_nil] at m2
  have m3 := mb_ex_cntSep W (R.flatMap ic) (rv []) R (apv k 0 0 0 0 0 0 0)
  simp only [apv_6, apv_u6, Nat.zero_add] at m3
  rw [mb_nsep_rows rows hs] at m3
  have m4 := bcp_ex_arith (W := W) (O := R.flatMap ic) (o := rv []) k n
  have m5 := mb_ex_line (W := W) (O := R.flatMap ic) (Q := []) (a := 8) (t := 18) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) zero
    (apv k n q (c + q) (c + q + k) c 0 0) rfl rfl []
  simp only [apv_8] at m5
  set E1 := [] ++ List.replicate (c + q) zero ++ [sep]
  have d1 := ex_drain_reg (W := W) (O := R.flatMap ic) (Q := []) (r := 5) (by norm_num) (rv E1)
    (apv k n q (c + q) (c + q + k) c 0 0)
  simp only [apv_5, apv_u5] at d1
  have d2 := ex_drain_reg (W := W) (O := R.flatMap ic) (Q := []) (r := 6) (by norm_num) (rv E1)
    (apv 0 n q (c + q) (c + q + k) c 0 0)
  simp only [apv_6, apv_u6] at d2
  have d3 := ex_drain_reg (W := W) (O := R.flatMap ic) (Q := []) (r := 8) (by norm_num) (rv E1)
    (apv 0 0 q (c + q) (c + q + k) c 0 0)
  simp only [apv_8, apv_u8] at d3
  have d4 := ex_drain_reg (W := W) (O := R.flatMap ic) (Q := []) (r := 19) (by norm_num) (rv E1)
    (apv 0 0 q 0 (c + q + k) c 0 0)
  simp only [apv_19, apv_u19] at d4
  rw [apv_bpv] at d4
  have m6 := bcp_ex_outRows (W := W) rows hs E1 q (c + q + k)
  have hl : (R.flatMap ic).length = 2 * R.length := length_flatMap_ic _
  have hR : (kr ++ sep :: R).length = k + 1 + R.length := by simp [k]; omega
  refine (m1.seq_norm (m2.seq_norm (m3.seq_norm (m4.seq_norm (m5.seq_norm
    ((d1.seq_norm (d2.seq_norm (d3.seq_norm d4))).seq_norm m6)))))).cast rfl ?_
  rw [hl]
  simp only [R, k, n, c, q] at *
  omega

end Pnp.Karp.BalBip
