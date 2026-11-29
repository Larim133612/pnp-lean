import Pnp.Karp.IndDom
import Pnp.Karp.DomSetVer
import Pnp.Karp.IndSetVer

/-!
# INDEPENDENT DOMINATING SET ∈ NP: the verifier program

The verifier runs two existing verifiers on the input `z = code w ++ [false, false] ++ y` as
subroutines (`Cmd.call`):

1. the INDEPENDENT SET verifier `verCmdI false` (`Pnp/Karp/IndSetVer.lean`) on the word
   `idv_tf z`, obtained from `z` by deleting the code of the first row (the budget row) of `w`:
   with budget `0` it checks exactly that the certificate set is independent (and has no bits
   beyond the vertices);
2. the DOMINATING SET verifier `dsv_ver` (`Pnp/Karp/DomSetVer.lean`) on `z` itself, at an offset
   above every stack the first call may have touched.

`idv_exec_ver`: the program halts with `idv_res z` within `idv_T |z|` steps.
-/

namespace Pnp.Karp.IndDom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.DomSet

/-! ## Deleting the first row -/

/-- Delete the symbols of the first row (up to, not including, its `sep`). -/
def idv_dr : List SatSym → List SatSym
  | [] => []
  | sep :: w => sep :: w
  | _ :: w => idv_dr w

/-- The bit-level version of `idv_dr` on external codes. -/
def idv_tf : Str → Str
  | false :: b :: r => false :: b :: r
  | true :: false :: r => idv_tf r
  | true :: true :: _ :: r => idv_tf r
  | _ => []

theorem idv_tf_length : ∀ z : Str, (idv_tf z).length ≤ z.length
  | [] => by simp [idv_tf]
  | [b] => by cases b <;> simp [idv_tf]
  | false :: b :: r => by simp [idv_tf]
  | true :: false :: r => by have := idv_tf_length r; simp [idv_tf]; omega
  | [true, true] => by simp [idv_tf]
  | true :: true :: b :: r => by have := idv_tf_length r; simp [idv_tf]; omega

theorem idv_tf_code (y : Str) : ∀ w : List SatSym,
    idv_tf (w.flatMap ec ++ false :: false :: y) = (idv_dr w).flatMap ec ++ false :: false :: y
  | [] => by simp [idv_tf, idv_dr]
  | sep :: w => by simp [idv_tf, idv_dr, ec]
  | zero :: w => by simpa [idv_tf, idv_dr, ec] using idv_tf_code y w
  | pos :: w => by simpa [idv_tf, idv_dr, ec] using idv_tf_code y w
  | neg :: w => by simpa [idv_tf, idv_dr, ec] using idv_tf_code y w

theorem idv_clauses_dr : ∀ (w cur : List SatSym) (kr : List SatSym) (rows : List (List SatSym)),
    clausesAux w cur = kr :: rows → clauses (idv_dr w) = [] :: rows
  | [], _, _, _, h => by simp [clausesAux] at h
  | sep :: w, cur, kr, rows, h => by
    simp only [clausesAux, List.cons.injEq] at h
    simp [idv_dr, clauses, clausesAux, h.2]
  | zero :: w, cur, kr, rows, h => idv_clauses_dr w _ kr rows (by simpa [clausesAux] using h)
  | pos :: w, cur, kr, rows, h => idv_clauses_dr w _ kr rows (by simpa [clausesAux] using h)
  | neg :: w, cur, kr, rows, h => idv_clauses_dr w _ kr rows (by simpa [clausesAux] using h)

/-! ## The deletion loop -/

/-- Loop body: drop a symbol code of stack `k`, or (at a code `[false, b]`) restore it and stop. -/
def idv_tB (k : ℕ) : Cmd :=
  .pop k .brk
    (.pop k .brk (.seq (.push k false) (.seq (.push k false) .brk))
      (.seq (.push k true) (.seq (.push k false) .brk)))
    (.pop k .brk .skip (.pop k .brk .skip .skip))

theorem idv_ex_tL (k : ℕ) : ∀ (z : Str) (σ : ℕ → Str), σ k = z →
    ExecLe (.loop (idv_tB k)) σ (.norm (update σ k (idv_tf z))) (2 * z.length + 6)
  | [], σ, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk σ))).cast ?_ (by simp)
    rw [show idv_tf [] = [] from rfl, ← h, update_eq_self]
  | [false], σ, h => by
    have e : ExecLe (idv_tB k) σ (.brk (update σ k [])) 3 :=
      ExecLe.pop_cons h (ExecLe.pop_nil (by simp) (ExecLe.brk _))
    exact (ExecLe.loop_brk e).cast rfl (by simp)
  | false :: false :: r, σ, h => by
    have e : ExecLe (idv_tB k) σ (.brk (update σ k (false :: false :: r))) 5 :=
      (ExecLe.pop_cons (b := false) (s := false :: r) h (ExecLe.pop_cons (b := false) (s := r) (by simp)
        ((ExecLe.push _ _ _).seq_norm ((ExecLe.push _ _ _).seq_norm (ExecLe.brk _))))).cast
        (by simp) le_rfl
    exact (ExecLe.loop_brk e).cast rfl (by simp)
  | false :: true :: r, σ, h => by
    have e : ExecLe (idv_tB k) σ (.brk (update σ k (false :: true :: r))) 5 :=
      (ExecLe.pop_cons (b := false) (s := true :: r) h (ExecLe.pop_cons (b := true) (s := r) (by simp)
        ((ExecLe.push _ _ _).seq_norm ((ExecLe.push _ _ _).seq_norm (ExecLe.brk _))))).cast
        (by simp) le_rfl
    exact (ExecLe.loop_brk e).cast rfl (by simp)
  | [true], σ, h => by
    have e : ExecLe (idv_tB k) σ (.brk (update σ k [])) 3 :=
      ExecLe.pop_cons h (ExecLe.pop_nil (by simp) (ExecLe.brk _))
    exact (ExecLe.loop_brk e).cast rfl (by simp)
  | true :: false :: r, σ, h => by
    have ih := idv_ex_tL k r (update (update σ k (false :: r)) k r) (by simp)
    have e : ExecLe (idv_tB k) σ (.norm (update (update σ k (false :: r)) k r)) 3 :=
      ExecLe.pop_cons (b := true) (s := false :: r) h (ExecLe.pop_cons (b := false) (s := r) (by simp) (ExecLe.skip _))
    exact (ExecLe.loop_norm e ih).cast (by simp [show idv_tf (true :: false :: r) = idv_tf r
      from rfl]) (by simp; omega)
  | [true, true], σ, h => by
    have e : ExecLe (idv_tB k) σ (.brk (update (update σ k [true]) k [])) 4 :=
      ExecLe.pop_cons (b := true) (s := [true]) h (ExecLe.pop_cons (b := true) (s := [])
        (by simp) (ExecLe.pop_nil (by simp) (ExecLe.brk _)))
    exact (ExecLe.loop_brk e).cast (by simp [show idv_tf [true, true] = [] from rfl])
      (by simp)
  | true :: true :: b :: r, σ, h => by
    have ih := idv_ex_tL k r (update (update (update σ k (true :: b :: r)) k (b :: r)) k r)
      (by simp)
    have e : ExecLe (idv_tB k) σ
        (.norm (update (update (update σ k (true :: b :: r)) k (b :: r)) k r)) 4 :=
      ExecLe.pop_cons (b := true) (s := true :: b :: r) h (ExecLe.pop_cons (b := true)
        (s := b :: r) (by simp) (ExecLe.pop_same (b := b) (s := r) (by simp) (ExecLe.skip _)))
    exact (ExecLe.loop_norm e ih).cast (by simp [show idv_tf (true :: true :: b :: r) =
      idv_tf r from rfl]) (by simp; omega)

/-! ## The verifier -/

open Pnp.Karp.IndSet in
/-- The INDEPENDENT SET verifier (independence check). -/
abbrev idv_q1 : Prog := toProg (verCmdI false)

/-- The offset of the second call, above every stack of the first call. -/
def idv_O : ℕ := 2 + Official.nW idv_q1

/-- The verifier: copy `z` to stack `2`, delete its first row, check independence there, then
copy `z` to stack `idv_O` and run the DOMINATING SET verifier there. -/
def idv_ver : Cmd :=
  .seq (copyVia 0 2 1) (.seq (.loop (idv_tB 2)) (.call idv_q1 2 (.halt false)
    (.seq (copyVia 0 idv_O 1) (.call (toProg dsv_ver) idv_O (.halt false) (.halt true)))))

open Pnp.Karp.IndSet in
/-- The answer of the verifier on the input `z`. -/
def idv_res (z : Str) : Bool :=
  vresI false (dec (idv_tf z)).1 (dec (idv_tf z)).2 && dsv_vres (dec z).1 (dec z).2

/-- Time bound of the verifier. -/
def idv_T (n : ℕ) : ℕ := 12 * n + 16 + tb 6 n + dsv_Tver n

/-- A call within a time bound, as `ExecLe`. -/
theorem idv_callLe {q : Prog} {o : ℕ} {cf ct : Cmd} {σ : ℕ → Str} {b : Bool} {T T' : ℕ}
    {r : Res} (h : runFor ∅ q T (.run ⟨0, view σ o⟩) = .done b)
    (hc : ∀ τ : ℕ → Str, (∀ j, Official.nW q ≤ j → τ j = σ (o + j)) →
      ExecLe (if b then ct else cf) (lift σ o τ) r T') :
    ExecLe (.call q o cf ct) σ r (T + T') := by
  obtain ⟨t, τ, ht, h1, -, hcall⟩ := Exec.call_of_runFor (cf := cf) (ct := ct) h
  obtain ⟨t', ht', e⟩ := hc τ h1
  exact ⟨_, by omega, hcall e⟩

theorem idv_view {σ : ℕ → Str} {o : ℕ} {x : Str} (h0 : σ o = x)
    (h : ∀ j, o < j → σ j = []) : view σ o = (init [x]).stk := by
  funext j
  rcases j with _ | j
  · simpa [view, init] using h0
  · simp only [view, init, List.getD_cons_succ, List.getD_nil]
    exact h _ (by omega)

open Pnp.Karp.IndSet in
theorem idv_exec_ver (z : Str) :
    ExecLe idv_ver (init [z]).stk (.halt (idv_res z)) (idv_T z.length) := by
  set σ₀ := (init [z]).stk
  have h0 : σ₀ 0 = z := rfl
  have he : ∀ j, j ≠ 0 → σ₀ j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [σ₀, init]
  have hC := exec_copyVia (a := 0) (b := 2) (t := 1) (by decide) (by decide) (by decide) σ₀
    (he 1 (by decide))
  rw [h0, he 2 (by decide), List.append_nil] at hC
  set σ₁ := update σ₀ 2 z
  have hL := idv_ex_tL 2 z σ₁ (by simp [σ₁])
  set σ₂ := update σ₁ 2 (idv_tf z)
  have hv : view σ₂ 2 = (init [idv_tf z]).stk :=
    idv_view (by simp [σ₂]) fun j hj => by
      simp only [σ₂, σ₁, update_apply, if_neg (show j ≠ 2 by omega)]; exact he j (by omega)
  have hr1 := (exec_verCmdI false (idv_tf z)).runFor_toProg
  rw [← hv] at hr1
  have hO : 3 ≤ idv_O := by have := Official.one_le_nW idv_q1; unfold idv_O; omega
  have hT1 : TverI (idv_tf z).length ≤ tb 6 z.length :=
    (TverI_le _).trans (Nat.pow_le_pow_left (by have := idv_tf_length z; omega) 6)
  have hcall := idv_callLe (cf := .halt false)
    (ct := .seq (copyVia 0 idv_O 1) (.call (toProg dsv_ver) idv_O (.halt false) (.halt true)))
    (r := .halt (idv_res z)) (T' := 5 * z.length + 4 + (dsv_Tver z.length + 1)) hr1
    (fun τ hτ => by
      unfold idv_res
      cases hb : vresI false (dec (idv_tf z)).1 (dec (idv_tf z)).2
      · exact (ExecLe.halt false _).cast (by simp) (by omega)
      · simp only [if_true, Bool.true_and]
        set σ₃ := lift σ₂ 2 τ
        have e0 : σ₃ 0 = z := by simp [σ₃, lift, σ₂, σ₁, h0]
        have e1 : σ₃ 1 = [] := by simp [σ₃, lift, σ₂, σ₁, he 1]
        have eh : ∀ j, idv_O ≤ j → σ₃ j = [] := by
          intro j hj
          simp only [σ₃, lift, if_neg (show ¬ j < 2 by omega)]
          rw [hτ _ (by unfold idv_O idv_q1 at hj; omega)]
          simp only [σ₂, σ₁, update_apply, if_neg (show 2 + (j - 2) ≠ 2 by omega)]
          exact he _ (by omega)
        have hC2 := exec_copyVia (a := 0) (b := idv_O) (t := 1) (by omega) (by decide)
          (by omega) σ₃ e1
        rw [e0, eh _ le_rfl, List.append_nil] at hC2
        have hv2 : view (update σ₃ idv_O z) idv_O = (init [z]).stk :=
          idv_view (by simp) fun j hj => by
            rw [update_of_ne (by omega)]; exact eh j (by omega)
        have hr2 := (dsv_exec_ver z).runFor_toProg
        rw [← hv2] at hr2
        refine (ExecLe.of hC2).seq_norm (idv_callLe hr2 fun τ' _ => ?_)
        cases dsv_vres (dec z).1 (dec z).2
        · exact ExecLe.halt _ _
        · exact ExecLe.halt _ _)
  refine (ExecLe.of hC).seq_norm (hL.seq_norm hcall) |>.cast rfl ?_
  unfold idv_T
  omega

theorem idv_T_le (n : ℕ) : idv_T n ≤ tb 11 n := by
  have h7 := dsv_Tver_le n
  unfold idv_T tb at *
  have h67 : (n + 2) ^ 6 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n + 2 ≤ (n + 2) ^ 6 := Nat.le_self_pow (by omega) _
  have h4 : 16 ≤ (n + 2) ^ 4 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n + 2 by omega) 4; simpa using this
  have e : (n + 2) ^ 11 = (n + 2) ^ 7 * (n + 2) ^ 4 := by ring
  have : 16 * (n + 2) ^ 7 ≤ (n + 2) ^ 7 * (n + 2) ^ 4 := by nlinarith
  omega

end Pnp.Karp.IndDom
