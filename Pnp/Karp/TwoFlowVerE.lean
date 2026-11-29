import Pnp.Karp.TwoFlowVerD

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP: what the verifier checks

For the rows `s₁ :: t₁ :: s₂ :: t₂ :: r₁ :: r₂ :: M` (`n = |M|`) and the certificate `y`, bit
`tcv_fb y n u x c = y_{2 (n u + x) + c}` is the flow of commodity `c + 1` on `u → x`.

* `tcv_Am_getD`, `tcv_rbad_iff`: the arc bits and the capacity check as index statements;
* `tcv_inC_eq`, `tcv_outC_eq`: the counters at the vertex `v` are the numbers of set bits in
  column `v` and row `v`;
* `tcv_mk_headD`, `tcv_mk_nil`: the markers (`v = t`, and `t < n`);
* `tcv_ok_iff`: the verifier accepts iff no entry is bad, every vertex passes `tcv_chkP`, and a
  sink `t ≥ n` has requirement `0`.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.GraphPart Pnp.Karp.Longest Classical

/-- Bit `c` of the entry `(u, x)` of the certificate. -/
def tcv_fb (y : Str) (n u x c : ℕ) : Bool := y.getD (2 * (n * u + x) + c) false

theorem tcv_headDS (r : List SatSym) : r.headD zero = r.getD 0 zero := by cases r <;> rfl

theorem tcv_getD_tailS (r : List SatSym) (x : ℕ) : r.tail.getD x zero = r.getD (x + 1) zero := by
  cases r <;> simp

theorem tcv_pb_getD : ∀ (k : ℕ) (r : List SatSym) (x : ℕ),
    (tcv_pb k r).getD x false = decide (x < k ∧ r.getD x zero = pos)
  | 0, r, x => by simp [tcv_pb]
  | k + 1, r, x => by
    rcases x with _ | x
    · simp only [tcv_pb, List.getD_cons_zero, tcv_headDS, Nat.zero_lt_succ, true_and]
    · simp only [tcv_pb, List.getD_cons_succ, tcv_pb_getD k r.tail x, tcv_getD_tailS]
      simp

theorem tcv_fpb_getD (k : ℕ) : ∀ (M : List (List SatSym)) (u x : ℕ), x < k → u < M.length →
    (M.flatMap (tcv_pb k)).getD (k * u + x) false = decide ((M.getD u []).getD x zero = pos)
  | [], u, x, _, hu => by simp at hu
  | r :: M, u, x, hx, hu => by
    rw [List.flatMap_cons]
    rcases u with _ | u
    · rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by rw [tcv_pb_length]; exact hx),
        tcv_pb_getD]
      simp [hx]
    · rw [List.getD_append_right _ _ _ _ (by rw [tcv_pb_length]; nlinarith)]
      have e : k * (u + 1) + x - (tcv_pb k r).length = k * u + x := by
        rw [tcv_pb_length, Nat.mul_succ]; omega
      rw [e, tcv_fpb_getD k M u x hx (by simpa using hu)]
      simp

theorem tcv_Am_getD (M : List (List SatSym)) (u x : ℕ) (hu : u < M.length) (hx : x < M.length) :
    (tcv_Am M).getD (M.length * u + x) false = decide (entR M u x = pos) :=
  tcv_fpb_getD _ M u x hx hu

theorem tcv_drop_getD (y : Str) (n u x c : ℕ) :
    (y.drop (2 * n * u)).getD (2 * x + c) false = tcv_fb y n u x c := by
  rw [gpv_getD_drop]; unfold tcv_fb; congr 1; ring

theorem tcv_rbad_iff (y A : Str) (n : ℕ) :
    tcv_rbad y A n n ↔ ∃ u < n, ∃ x < n,
      tcv_bad (tcv_fb y n u x 0) (tcv_fb y n u x 1) (A.getD (n * u + x) false) = true := by
  unfold tcv_rbad tcv_bx
  have e0 : ∀ u x, (y.drop (2 * n * u)).getD (2 * x) false = tcv_fb y n u x 0 := fun u x => by
    have := tcv_drop_getD y n u x 0; simpa using this
  simp only [e0, tcv_drop_getD]
  simp only [gpv_getD_drop]

theorem tcv_E_getD : ∀ (v x : ℕ), (tcv_E v).getD x false = decide (x = v)
  | 0, x => by rcases x with _ | x <;> simp [tcv_E]
  | v + 1, x => by
    rw [← tcv_E_succ]
    rcases x with _ | x
    · simp
    · rw [List.getD_cons_succ, tcv_E_getD v x]; simp

theorem tcv_cn_single (n v : ℕ) (hv : v < n) (q : ℕ → Bool) :
    tcv_cn (fun x => decide (x = v) && q x) n = if q v then 1 else 0 := by
  unfold tcv_cn
  rw [Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_range.2 hv) h

theorem tcv_inC_eq (y : Str) (n v c : ℕ) (hv : v < n) :
    tcv_inC y (tcv_E v) n c = ∑ u ∈ Finset.range n, if tcv_fb y n u v c then 1 else 0 := by
  unfold tcv_inC
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [tcv_E_getD, tcv_drop_getD]
  exact tcv_cn_single n v hv _

theorem tcv_outC_eq (y : Str) (n v c : ℕ) (hv : v < n) :
    tcv_outC y (tcv_E v) n c = ∑ x ∈ Finset.range n, if tcv_fb y n v x c then 1 else 0 := by
  unfold tcv_outC
  rw [Finset.sum_eq_single v]
  · simp only [tcv_E_getD, decide_true, Bool.true_and, tcv_drop_getD]; rfl
  · intro u _ hu
    simp only [tcv_E_getD, decide_eq_false hu, Bool.false_and]
    simp [tcv_cn]
  · intro h; exact absurd (Finset.mem_range.2 hv) h

theorem tcv_mk_headD (t v : ℕ) : (!(tcv_mk t v).headD true) = decide (v = t) := by
  unfold tcv_mk
  rw [List.headD_eq_head?_getD, List.head?_drop]
  rcases Nat.lt_trichotomy v t with h | h | h
  · rw [List.getElem?_append_left (by simpa using h)]; simp [h, Nat.ne_of_lt h]
  · subst h; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp; omega

theorem tcv_mk_nil (t n : ℕ) : tcv_mk t n = [] ↔ t < n := by
  unfold tcv_mk; rw [List.drop_eq_nil_iff]; simp

end Pnp.Karp.TwoFlow
