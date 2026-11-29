import Pnp.Karp.TFISVerA
import Pnp.Karp.IndSetNP

/-!
# Triangle-free INDEPENDENT SET ∈ NP: the triangle check inside the INDEPENDENT SET verifier

`tfv_TRI` runs between the first row and the main loop of the INDEPENDENT SET verifier
(`Pnp/Karp/IndSetVer.lean`): from the state `st1 y (enc rows) [] [] K 0 false` it stashes the
unary `K` on `P`, copies the rows to `M`, counts them (`hv_cntL`), runs the triangle check
`tfv_tri` (`Pnp/Karp/TFISVerA.lean`) and restores the state.

* `tfv_ex_TRI`: halt `false` unless `tfv_triB rows |rows|`, otherwise the state is unchanged;
* `tfv_TT_le`: its cost is `O((L + 2)^5)`.
-/

namespace Pnp.Karp.TFIS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp

def tfv_TRI : Cmd :=
  .seq (move 4 2) (.seq (copyVia 3 1 10) (.seq hv_cntL (.seq tfv_tri (.seq (drain 4)
    (.seq (hv_mvo 1 3) (move 2 4))))))

/-- Cost of `tfv_TRI`. -/
def tfv_TT (K : ℕ) (rows : List (List SatSym)) : ℕ :=
  (2 * K + 2) + (5 * (enc rows).length + 4) + (3 * (rows.flatMap (· ++ [sep])).length + 2) +
    tfv_Ttri rows.length rows (enc rows).length + (2 * rows.length + 2) +
    (4 * (enc rows).length + 4) + (2 * K + 2)

theorem tfv_st1_eq (y Q : Str) (K : ℕ) :
    st1 y Q [] [] K 0 false = ({hv_s0 y [] with Q := Q, N := List.replicate K true} : hv_HS).st := by
  funext j
  by_cases hj : j < 19
  · interval_cases j <;> simp [st1, hv_HS.st, CookLevin.fl]
  · rw [hv_st_big _ _ (by omega)]
    simp [st1, show j ≠ 0 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
      show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega, show j ≠ 9 by omega]

theorem tfv_ex_TRI (y : Str) (rows : List (List SatSym)) (K : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe tfv_TRI (st1 y (enc rows) [] [] K 0 false)
      (if tfv_triB rows rows.length then .norm (st1 y (enc rows) [] [] K 0 false)
        else .halt false) (tfv_TT K rows) := by
  set n := rows.length
  rw [tfv_st1_eq]
  have h1 : ExecLe (move 4 2) ({hv_s0 y [] with Q := enc rows, N := List.replicate K true} :
      hv_HS).st (.norm ({hv_s0 y [] with Q := enc rows, P := List.replicate K true} : hv_HS).st)
      (2 * K + 2) :=
    (ExecLe.of (exec_move (a := 4) (b := 2) (by decide) _ _ rfl)).cast
      (by rw [hv_u4, hv_u2]; simp) (by simp)
  have h2 : ExecLe (copyVia 3 1 10)
      ({hv_s0 y [] with Q := enc rows, P := List.replicate K true} : hv_HS).st
      (.norm ({hv_s0 y (enc rows) with Q := enc rows, P := List.replicate K true} : hv_HS).st)
      (5 * (enc rows).length + 4) :=
    (hv_ex_copy (a := 3) (b := 1) (by decide) (by decide) (by decide) _ rfl).cast
      (by rw [hv_u1]; simp) (by simp)
  have h3 : ExecLe hv_cntL
      ({hv_s0 y (enc rows) with Q := enc rows, P := List.replicate K true} : hv_HS).st
      (.norm ({hv_s0 y (enc rows) with P := List.replicate K true, N := List.replicate n true} :
        hv_HS).st) (3 * (rows.flatMap (· ++ [sep])).length + 2) :=
    (hv_ex_cntL (rows.flatMap (· ++ [sep])) _ (by simp [enc])).cast
      (by rw [hv_count_sep rows hsep]; simp [n]) le_rfl
  have h4 := tfv_ex_tri rows n hsep
    ({hv_s0 y (enc rows) with P := List.replicate K true, N := List.replicate n true} : hv_HS)
    (by constructor <;> rfl) rfl rfl rfl rfl rfl rfl rfl
  have h5 : ExecLe (drain 4)
      ({hv_s0 y (enc rows) with P := List.replicate K true, N := List.replicate n true} : hv_HS).st
      (.norm ({hv_s0 y (enc rows) with P := List.replicate K true} : hv_HS).st) (2 * n + 2) :=
    (hv_ex_drain 4 _).cast (by rw [hv_u4]) (by simp)
  have h6 : ExecLe (hv_mvo 1 3) ({hv_s0 y (enc rows) with P := List.replicate K true} : hv_HS).st
      (.norm ({hv_s0 y [] with Q := enc rows, P := List.replicate K true} : hv_HS).st)
      (4 * (enc rows).length + 4) :=
    (hv_ex_mvo (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by rw [hv_u1, hv_u3]; simp) (by simp)
  have h7 : ExecLe (move 2 4) ({hv_s0 y [] with Q := enc rows, P := List.replicate K true} :
      hv_HS).st (.norm ({hv_s0 y [] with Q := enc rows, N := List.replicate K true} : hv_HS).st)
      (2 * K + 2) :=
    (ExecLe.of (exec_move (a := 2) (b := 4) (by decide) _ _ rfl)).cast
      (by rw [hv_u2, hv_u4]; simp) (by simp)
  unfold tfv_TRI
  by_cases ht : tfv_triB rows n = true
  · rw [if_pos ht] at h4
    rw [if_pos ht]
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (h6.seq_norm h7)))))).cast rfl ?_
    unfold tfv_TT; simp only [n]; omega
  · rw [if_neg ht] at h4
    rw [if_neg ht]
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).cast rfl ?_
    unfold tfv_TT; simp only [n]; omega

/-! ## The cost of the triangle check -/

theorem tfv_loopB (n Q T c k : ℕ) (hn : n ≤ Q) (hQ : 2 ≤ Q) (hk : 1 ≤ k) (hT : T ≤ c * Q ^ k) :
    n * (T + 2) + 7 * n + 12 ≤ (c + 10) * Q ^ (k + 1) := by
  have hB : Q ^ (k + 1) = Q * Q ^ k := by ring
  have hQk : Q ^ 2 ≤ Q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm : n * (T + 2) ≤ Q * (c * Q ^ k + 2) := Nat.mul_le_mul hn (by omega)
  have e : Q * (c * Q ^ k + 2) = c * Q ^ (k + 1) + 2 * Q := by rw [hB]; ring
  have hq : 9 * Q + 12 ≤ 10 * Q ^ 2 := by nlinarith
  rw [add_mul]
  omega

theorem tfv_TT_le (K : ℕ) (rows : List (List SatSym)) (Q : ℕ) (hQ : 2 ≤ Q)
    (hK : K ≤ Q) (hn : rows.length ≤ Q) (hS : (rows.map List.length).sum ≤ Q)
    (hL : (enc rows).length ≤ 2 * Q) :
    tfv_TT K rows ≤ 400 * Q ^ 5 := by
  unfold tfv_TT
  set n := rows.length
  set Lm := (enc rows).length
  have hl : Lm = 2 * (rows.flatMap (· ++ [sep])).length := by
    simp only [Lm, enc, length_flatMap_ic]
  have hTsc : hv_Tsc n rows ≤ 25 * Q ^ 2 := by
    rw [hv_Tsc_eq]
    have := Nat.mul_le_mul hn (show 7 * n + 20 ≤ 7 * Q + 20 by omega)
    nlinarith
  have hTb : tfv_Tb n rows Lm ≤ 350 * Q ^ 2 := by
    unfold tfv_Tb tfv_Tst tfv_Tp; nlinarith
  have hTin : tfv_Tin n rows Lm ≤ 360 * Q ^ 3 :=
    tfv_loopB n Q _ 350 2 hn hQ (by omega) hTb
  have hTmid : tfv_Tmid n rows Lm ≤ 370 * Q ^ 4 :=
    tfv_loopB n Q _ 360 3 hn hQ (by omega) hTin
  have hTtri : tfv_Ttri n rows Lm ≤ 380 * Q ^ 5 :=
    tfv_loopB n Q _ 370 4 hn hQ (by omega) hTmid
  have he : (rows.flatMap (· ++ [sep])).length ≤ Q := by
    have h := hL; simp only [Lm, enc, length_flatMap_ic] at h; omega
  have h4 : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ 4
  have h15 : 16 * Q ≤ Q ^ 5 := by
    have e5 : Q ^ 5 = Q * Q ^ 4 := by ring
    rw [e5]; norm_num at h4; nlinarith
  omega

end Pnp.Karp.TFIS
