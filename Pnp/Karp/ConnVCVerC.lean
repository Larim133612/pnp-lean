import Pnp.Karp.ConnVCVerB

/-!
# CONNECTED VERTEX COVER ∈ NP: the two subroutine calls

`cvv_ver` runs `cvv_pre` (`Pnp/Karp/ConnVCVerB.lean`), calls the VERTEX COVER verifier
`verCmdI true` on `cvv_Z1 w y` (stack `10`), then moves `cvv_Z2 w y` to the stack `cvv_O`, above
every stack the first call may have touched, and calls the STEINER TREE verifier `stv_ver` there.

* `cvv_exec_ver`: the program halts with `cvv_vres (dec z).1 (dec z).2` within `cvv_T |z|` steps;
* `cvv_T_le`: `cvv_T n ≤ tb 30 n`.
-/

namespace Pnp.Karp.ConnVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The VERTEX COVER verifier. -/
abbrev cvv_q1 : Prog := toProg (Pnp.Karp.IndSet.verCmdI true)

/-- The STEINER TREE verifier. -/
abbrev cvv_q2 : Prog := toProg Pnp.Karp.Steiner.stv_ver

/-- The offset of the second call. -/
def cvv_O : ℕ := 10 + Official.nW cvv_q1

/-- The verifier. -/
def cvv_ver : Cmd :=
  .seq cvv_pre (.call cvv_q1 10 (.halt false)
    (.seq (move 9 cvv_O) (.call cvv_q2 cvv_O (.halt false) (.halt true))))

/-- Time bound of the verifier. -/
def cvv_T (L : ℕ) : ℕ :=
  cvv_Tpre L + (tb 6 (12 * L + 12) + ((2 * (12 * L + 12) + 2) +
    (Pnp.Karp.Ham.hv_Tver (12 * L + 12) + 1)))

theorem cvv_length_Z1 (z : Str) : (cvv_Z1 (dec z).1 (dec z).2).length ≤ 12 * z.length + 12 := by
  have hl := dec_length z
  have h1 := cvv_ev_length (dec z).2
  have h2 := cvv_length_ec (dec z).1
  simp only [cvv_Z1, List.length_append, List.length_cons]
  omega

theorem cvv_length_Z2 (z : Str) : (cvv_Z2 (dec z).1 (dec z).2).length ≤ 12 * z.length + 12 := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h1 := cvv_ev_length y
  have h2 := cvv_od_length y
  have h3 := cvv_length_ec w
  have h4 := cvv_length_d1 w
  have h5 := cvv_length_hd (cvv_d1 w)
  have h6 := cvv_length_tl (cvv_d1 w)
  have h7 := cvv_length_ec ((cvv_ev y).map cvv_f)
  have h8 := cvv_length_ec (List.replicate (w.flatMap ec).length pos)
  simp only [List.length_map, List.length_replicate] at h7 h8
  simp only [cvv_Z2, cvv_w2, List.flatMap_append, List.flatMap_cons, List.length_append,
    List.length_cons, ec, List.length_nil]
  omega

theorem cvv_hv_mono {a b : ℕ} (h : a ≤ b) : Pnp.Karp.Ham.hv_Tver a ≤ Pnp.Karp.Ham.hv_Tver b := by
  unfold Pnp.Karp.Ham.hv_Tver
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

theorem cvv_exec_ver (z : Str) :
    ExecLe cvv_ver (init [z]).stk (.halt (cvv_vres (dec z).1 (dec z).2)) (cvv_T z.length) := by
  have hZ1 := cvv_length_Z1 z
  have hZ2 := cvv_length_Z2 z
  set w := (dec z).1
  set y := (dec z).2
  have hP := cvv_ex_pre z
  set σP := cvv_st [] [] [] [] [] [] [] [] (cvv_Z2 w y).reverse (cvv_Z1 w y)
  have hv : view σP 10 = (init [cvv_Z1 w y]).stk :=
    Pnp.Karp.IndDom.idv_view (by simp [σP]) (fun j hj => cvv_st_big hj)
  have hT1 : Pnp.Karp.IndSet.TverI (cvv_Z1 w y).length ≤ tb 6 (12 * z.length + 12) :=
    (Pnp.Karp.IndSet.TverI_le _).trans (Nat.pow_le_pow_left (by omega) 6)
  have hr1 := ((Pnp.Karp.IndSet.exec_verCmdI true (cvv_Z1 w y)).mono hT1).runFor_toProg
  have hd1 : dec (cvv_Z1 w y) = (w, cvv_ev y) := dec_code _ _
  rw [hd1, ← hv] at hr1
  have hO : 11 ≤ cvv_O := by have := Official.one_le_nW cvv_q1; unfold cvv_O; omega
  have hcall := Pnp.Karp.IndDom.idv_callLe (cf := .halt false)
    (ct := .seq (move 9 cvv_O) (.call cvv_q2 cvv_O (.halt false) (.halt true)))
    (r := .halt (cvv_vres w y))
    (T' := (2 * (12 * z.length + 12) + 2) + (Pnp.Karp.Ham.hv_Tver (12 * z.length + 12) + 1))
    hr1 (fun τ hτ => by
      unfold cvv_vres
      cases hb : Pnp.Karp.IndSet.vresI true (w, cvv_ev y).1 (w, cvv_ev y).2
      · exact (ExecLe.halt false _).cast (by simp) (by omega)
      · simp only [if_true, Bool.true_and]
        set σ3 := lift σP 10 τ
        have e9 : σ3 9 = (cvv_Z2 w y).reverse := by simp [σ3, lift, σP]
        have eh : ∀ j, cvv_O ≤ j → σ3 j = [] := by
          intro j hj
          simp only [σ3, lift, if_neg (show ¬ j < 10 by omega)]
          rw [hτ _ (by unfold cvv_O cvv_q1 at hj; omega)]
          exact cvv_st_big (by omega)
        have hM := exec_move (a := 9) (b := cvv_O) (by omega) _ σ3 e9
        rw [eh _ le_rfl, List.append_nil, List.reverse_reverse] at hM
        have hv2 : view (update (update σ3 9 []) cvv_O (cvv_Z2 w y)) cvv_O =
            (init [cvv_Z2 w y]).stk :=
          Pnp.Karp.IndDom.idv_view (by simp) fun j hj => by
            rw [update_of_ne (by omega), update_of_ne (by omega)]; exact eh j (by omega)
        have hr2 := ((Pnp.Karp.Steiner.stv_exec_ver (cvv_Z2 w y)).mono
          (cvv_hv_mono hZ2)).runFor_toProg
        have hd2 : dec (cvv_Z2 w y) = (cvv_w2 w y, cvv_od y) := dec_code _ _
        rw [hd2, ← hv2] at hr2
        refine ((ExecLe.of hM).seq_norm (Pnp.Karp.IndDom.idv_callLe (T' := 1) hr2 fun τ' _ => ?_)).cast
          rfl ?_
        · cases Pnp.Karp.Steiner.stv_vres (cvv_w2 w y) (cvv_od y)
          · exact ExecLe.halt _ _
          · exact ExecLe.halt _ _
        · simp only [List.length_reverse]
          omega)
  exact (hP.seq_norm hcall).cast rfl (by unfold cvv_T; omega)

theorem cvv_T_le (n : ℕ) : cvv_T n ≤ tb 30 n := by
  unfold cvv_T cvv_Tpre Pnp.Karp.Ham.hv_Tver tb
  have hb : 12 * n + 12 + 2 ≤ (n + 2) ^ 4 := by
    have : (n + 2) ^ 4 = (n + 2) * (n + 2) * ((n + 2) * (n + 2)) := by ring
    have a1 : 4 * n + 4 ≤ (n + 2) * (n + 2) := by nlinarith
    have a2 : 4 ≤ (n + 2) * (n + 2) := by nlinarith
    rw [this]; nlinarith
  have h6 : (12 * n + 12 + 2) ^ 6 ≤ (n + 2) ^ 24 := by
    calc (12 * n + 12 + 2) ^ 6 ≤ ((n + 2) ^ 4) ^ 6 := Nat.pow_le_pow_left hb 6
      _ = (n + 2) ^ 24 := by ring
  have h3 : (12 * n + 12 + 2) ^ 3 ≤ (n + 2) ^ 12 := by
    calc (12 * n + 12 + 2) ^ 3 ≤ ((n + 2) ^ 4) ^ 3 := Nat.pow_le_pow_left hb 3
      _ = (n + 2) ^ 12 := by ring
  have h8 : 256 ≤ (n + 2) ^ 8 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n + 2 by omega) 8; simpa using this
  have h1 : n + 2 ≤ (n + 2) ^ 24 := Nat.le_self_pow (by omega) _
  have h12 : (n + 2) ^ 12 ≤ (n + 2) ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
  have h24 : (n + 2) ^ 24 ≤ (n + 2) ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
  have e30 : (n + 2) ^ 30 = (n + 2) ^ 22 * (n + 2) ^ 8 := by ring
  have e28 : (n + 2) ^ 30 = (n + 2) ^ 28 * (n + 2) ^ 2 := by ring
  have h2 : 4 ≤ (n + 2) ^ 2 := by nlinarith
  have hA : 256 * (n + 2) ^ 22 ≤ (n + 2) ^ 30 := by rw [e30]; nlinarith
  have hB : 4 * (n + 2) ^ 28 ≤ (n + 2) ^ 30 := by rw [e28]; nlinarith
  have hC : 200 * (12 * n + 12 + 2) ^ 3 ≤ 200 * (n + 2) ^ 22 := by nlinarith
  nlinarith

end Pnp.Karp.ConnVC
