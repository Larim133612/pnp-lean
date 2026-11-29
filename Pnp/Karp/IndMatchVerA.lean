import Pnp.Karp.TFISVerB
import Pnp.Karp.IndMatch

/-!
# INDUCED MATCHING ∈ NP: generic loops of the verifier

In the stack layout `hv_HS` of the HAMILTONIAN CYCLE verifier (`Pnp/Karp/HamVer.lean`):

* `imv_dsL`: a zip loop over two bit lists on `I` (`5`) and `X` (`6`), halting `false` at a
  common `true` bit (`imv_dsB`: the two sets are disjoint);
* `imv_sfC v c f B`: run `B` with the one-hot code of `b` on stack `f` for every set bit `b`
  of the bit list on stack `v` (counter, a copy of that list, on `c`; `imv_all`);
* `imv_trip p q r`: for all `u` in the set on `p`, `x` in the set on `r`, `v` in the set on
  `q`, pairwise distinct, not both `u — v` and `u — x` (`imv_ok`, the body built from the
  triangle-check pieces `tfv_ne`, `tfv_tst` of `Pnp/Karp/TFISVerA.lean`).
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp Pnp.Karp.TFIS

/-! ## Disjointness -/

def imv_dsBody : Cmd := .pop 5 .brk (.pop 6 .skip .skip .skip) (.pop 6 .skip .skip (.halt false))

def imv_dsL : Cmd := .loop imv_dsBody

/-- No common `true` bit. -/
def imv_dsB : Str → Str → Bool
  | [], _ => true
  | a :: A, B => !(a && B.headD false) && imv_dsB A B.tail

theorem imv_ex_dsL : ∀ (A B : Str) (σ : ℕ → Str), σ 5 = A → σ 6 = B →
    ExecLe imv_dsL σ (if imv_dsB A B then .norm (update (update σ 5 []) 6 (B.drop A.length))
      else .halt false) (4 * A.length + 2)
  | [], B, σ, h5, h6 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h5 (ExecLe.brk _))).cast ?_ (by simp)
    simp only [imv_dsB, if_true, List.length_nil, List.drop_zero]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | a :: A, B, σ, h5, h6 => by
    have ih := imv_ex_dsL A B.tail (update (update σ 5 A) 6 B.tail) (by simp) (by simp)
    have e : update (update (update (update σ 5 A) 6 B.tail) 5 []) 6 (B.tail.drop A.length) =
        update (update σ 5 []) 6 (B.drop (a :: A).length) := by
      rw [List.drop_tail]
      funext j; simp only [update_apply]; split_ifs <;> simp_all [Nat.add_comm]
    rw [e] at ih
    have h6' : update σ 5 A 6 = B := by simp [h6]
    cases a
    · have h1 : ExecLe imv_dsBody σ (.norm (update (update σ 5 A) 6 B.tail)) 3 :=
        ExecLe.pop_cons (b := false) (s := A) h5 (by
          simp only [Bool.false_eq_true, if_false]
          exact hv_pop3 ((ExecLe.skip _).cast (by rw [h6']) le_rfl))
      refine (ExecLe.loop_norm h1 ih).cast (by simp [imv_dsB]) (by simp; omega)
    · rcases B with _ | ⟨b, B⟩
      · have h1 : ExecLe imv_dsBody σ (.norm (update (update σ 5 A) 6 [])) 3 :=
          ExecLe.pop_cons (b := true) (s := A) h5 (by
            simp only [if_true]
            refine ExecLe.pop_nil h6' ((ExecLe.skip _).cast ?_ le_rfl)
            congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all)
        refine (ExecLe.loop_norm h1 ih).cast (by simp [imv_dsB]) (by simp; omega)
      · cases b
        · have h1 : ExecLe imv_dsBody σ (.norm (update (update σ 5 A) 6 B)) 3 :=
            ExecLe.pop_cons (b := true) (s := A) h5 (by
              simp only [if_true]
              exact ExecLe.pop_cons (b := false) (s := B) h6' ((ExecLe.skip _).cast
                (by simp) le_rfl))
          refine (ExecLe.loop_norm h1 ih).cast (by simp [imv_dsB]) (by simp; omega)
        · have h1 : ExecLe imv_dsBody σ (.halt false) 3 :=
            ExecLe.pop_cons (b := true) (s := A) h5 (by
              simp only [if_true]
              exact ExecLe.pop_cons (b := true) (s := B) h6' ((ExecLe.halt _ _).cast
                (by simp) le_rfl))
          exact (ExecLe.loop_halt h1).cast (by simp [imv_dsB]) (by simp; omega)

theorem imv_dsB_iff : ∀ (A B : Str), imv_dsB A B = true ↔
    ∀ i, A.getD i false = true → B.getD i false = false
  | [], B => by simp [imv_dsB]
  | a :: A, B => by
    rw [imv_dsB, Bool.and_eq_true, imv_dsB_iff A B.tail]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · cases B <;> simp_all
      · have := h i (by simpa using hi)
        cases B <;> simp_all
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0; cases a <;> cases B <;> simp_all
      · have := h (i + 1) (by simpa using hi); cases B <;> simp_all

/-! ## A loop over the set bits of a list -/

def imv_sfL (c f : ℕ) (B : Cmd) : Cmd :=
  .loop (.pop c .brk (.push f false) (.seq B (.push f false)))

def imv_sfC (v c f : ℕ) (B : Cmd) : Cmd :=
  .seq (.push f true) (.seq (copyVia v c 10) (.seq (imv_sfL c f B) (drain f)))

/-- `P b` for every set bit `b` (positions from `b₀`). -/
def imv_all (P : ℕ → Bool) : ℕ → Str → Bool
  | _, [] => true
  | b, x :: V => (!x || P b) && imv_all P (b + 1) V

theorem imv_all_iff (P : ℕ → Bool) : ∀ (V : Str) (b : ℕ),
    imv_all P b V = true ↔ ∀ i, V.getD i false = true → P (b + i) = true
  | [], b => by simp [imv_all]
  | x :: V, b => by
    rw [imv_all, Bool.and_eq_true, imv_all_iff P V (b + 1)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · simp_all
      · have := h i (by simpa using hi); rwa [show b + 1 + i = b + (i + 1) by ring] at this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0; cases x <;> simp_all
      · have := h (i + 1) (by simpa using hi); rwa [show b + 1 + i = b + (i + 1) by ring]

theorem imv_ex_sfL (c f : ℕ) (hcf : c ≠ f) (B : Cmd) (τ : ℕ → Str) (P : ℕ → Bool) (Tb Nb : ℕ)
    (hB : ∀ b V, b < Nb → ExecLe B (update (update τ f (mtv_oh b)) c V)
      (if P b then .norm (update (update τ f (mtv_oh b)) c V) else .halt false) Tb) :
    ∀ (V : Str) (b : ℕ), b + V.length ≤ Nb → ExecLe (imv_sfL c f B)
      (update (update τ f (mtv_oh b)) c V)
      (if imv_all P b V then .norm (update (update τ f (mtv_oh (b + V.length))) c [])
        else .halt false) (V.length * (Tb + 3) + 2)
  | [], b, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast ?_ (by omega)
    simp [imv_all]
  | x :: V, b, hk => by
    have hc : update (update τ f (mtv_oh b)) c (x :: V) c = x :: V := by simp
    have hu : update (update (update τ f (mtv_oh b)) c (x :: V)) c V =
        update (update τ f (mtv_oh b)) c V := by simp
    have hb := hB b V (by simp at hk; omega)
    have ih := imv_ex_sfL c f hcf B τ P Tb Nb hB V (b + 1) (by simp at hk; omega)
    have hp := ExecLe.push f false (update (update τ f (mtv_oh b)) c V)
    have e : update (update (update τ f (mtv_oh b)) c V) f
        (false :: update (update τ f (mtv_oh b)) c V f) =
        update (update τ f (mtv_oh (b + 1))) c V := by
      rw [update_of_ne (Ne.symm hcf), update_self, mtv_oh_succ, mtv_upd τ c f hcf]
    rw [e] at hp
    rw [show b + (x :: V).length = b + 1 + V.length by simp; omega]
    simp only [imv_all]
    cases x
    · simp only [Bool.not_false, Bool.true_or, Bool.true_and]
      refine (ExecLe.loop_norm (ExecLe.pop_cons hc (by rw [hu]; exact hp)) ih).cast
        rfl (by simp; nlinarith)
    · simp only [Bool.not_true, Bool.false_or]
      cases hP : P b
      · rw [hP] at hb
        simp only [Bool.false_and, Bool.false_eq_true, if_false]
        refine (ExecLe.loop_halt (ExecLe.pop_cons hc (by
          rw [hu]; exact ExecLe.seq_halt hb))).cast rfl (by simp; nlinarith)
      · rw [hP, if_pos rfl] at hb
        simp only [Bool.true_and]
        refine (ExecLe.loop_norm (ExecLe.pop_cons hc (by rw [hu]; exact hb.seq_norm hp))
          ih).cast rfl (by simp; nlinarith)

theorem imv_ex_sfC (v c f : ℕ) (hcf : c ≠ f) (hc10 : c ≠ 10) (hf10 : f ≠ 10) (hvc : v ≠ c)
    (hvf : v ≠ f) (hv10 : v ≠ 10) (B : Cmd) (σ : ℕ → Str) (P : ℕ → Bool) (Tb Nb : ℕ)
    (hT : σ 10 = []) (hf : σ f = []) (hc : σ c = []) (hV : (σ v).length ≤ Nb)
    (hB : ∀ b V, b < Nb → ExecLe B (update (update σ f (mtv_oh b)) c V)
      (if P b then .norm (update (update σ f (mtv_oh b)) c V) else .halt false) Tb) :
    ExecLe (imv_sfC v c f B) σ (if imv_all P 0 (σ v) then .norm σ else .halt false)
      ((σ v).length * (Tb + 3) + 7 * (σ v).length + 12) := by
  have h1 := ExecLe.push f true σ
  rw [hf, show [true] = mtv_oh 0 from rfl] at h1
  have h2 := hv_ex_copy (a := v) (b := c) hvc hv10 hc10
    (update σ f (mtv_oh 0)) (by rw [update_of_ne (Ne.symm hf10), hT])
  rw [update_of_ne hvf, update_of_ne hcf, hc, List.append_nil] at h2
  have h3 := imv_ex_sfL c f hcf B σ P Tb Nb hB (σ v) 0 (by omega)
  simp only [Nat.zero_add] at h3
  have e : update (update (update σ f (mtv_oh (σ v).length)) c []) f [] = σ := by
    funext j; simp only [update_apply]; split_ifs <;> simp_all
  cases hP : imv_all P 0 (σ v)
  · rw [hP] at h3
    simp only [Bool.false_eq_true, if_false] at h3 ⊢
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl (by nlinarith)
  · rw [hP, if_pos rfl] at h3
    have h4 := hv_ex_drain f (update (update σ f (mtv_oh (σ v).length)) c [])
    rw [e, update_of_ne (Ne.symm hcf), update_self, mtv_length_oh] at h4
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
    nlinarith

end Pnp.Karp.IndMatch
