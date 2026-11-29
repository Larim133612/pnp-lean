import Pnp.Karp.GraphPartVerA

/-!
# GRAPH PARTITIONING ∈ NP: the vertex loop

One pass of the verifier of `GPLang` (`Pnp/Karp/GraphPartVer.lean`) first walks along the `n`
vertices (`gpv_vL`, driven by the unary counter on stack `12`).  For vertex `v` it pops the
certificate bit `x` (default `false`), the bit `u` of the union `U` of the earlier classes
(default `false`), halts `false` if both are set, pushes `x || u` (the new union, stack `14`)
and `x` (the class vector, stack `15`), and reads the weight row of `v` (stack `5`, saved on
`6`); if `x` is set, every symbol of the row spends one unit of the weight budget (stack `8`).

* `gpv_pad`, `gpv_vdis`, `gpv_vsum`, `gpv_vor`: the class vector, the disjointness test, the
  weight of the class and the new union;
* `gpv_ex_vB`: one vertex; `gpv_ex_vL`: the whole loop.
-/

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Semantics -/

/-- The next `m` certificate bits (missing bits `false`). -/
def gpv_pad : ℕ → Str → Str
  | 0, _ => []
  | m + 1, R => R.headD false :: gpv_pad m R.tail

/-- No vertex of the class `R` lies in the union `U`. -/
def gpv_vdis : ℕ → Str → Str → Bool
  | 0, _, _ => true
  | m + 1, R, U => !(R.headD false && U.headD false) && gpv_vdis m R.tail U.tail

/-- The total weight of the class `R`. -/
def gpv_vsum : ℕ → Str → List (List SatSym) → ℕ
  | 0, _, _ => 0
  | m + 1, R, Ws => (if R.headD false then (Ws.headD []).length else 0) + gpv_vsum m R.tail Ws.tail

/-- The new union. -/
def gpv_vor : ℕ → Str → Str → Str
  | 0, _, _ => []
  | m + 1, R, U => (R.headD false || U.headD false) :: gpv_vor m R.tail U.tail

/-! ## Commands -/

def gpv_vF : Cmd :=
  .seq (.pop 13 (.push 14 false) (.push 14 false) (.push 14 true))
    (.seq (.push 15 false) (gpv_rowL 5 6 (pushList 20 [])))

def gpv_vT : Cmd :=
  .seq (.pop 13 (.push 14 true) (.push 14 true) (.halt false))
    (.seq (.push 15 true) (gpv_rowL 5 6 (gpv_bud 8)))

def gpv_vB : Cmd := .pop 12 .brk (.pop 0 gpv_vF gpv_vF gpv_vT) (.pop 0 gpv_vF gpv_vF gpv_vT)

/-- The vertex loop. -/
def gpv_vL : Cmd := .loop gpv_vB

theorem gpv_ex_pushU (s : GS) (b₀ : Bool) :
    ExecLe (.pop 13 (.push 14 b₀) (.push 14 b₀) (.push 14 true)) s.st
      (.norm {s with U := s.U.tail, Us := (b₀ || s.U.headD false) :: s.Us}.st) 2 := by
  refine gpv_popD ?_
  cases hu : s.U.headD false
  · simp only [gpv_s13, hu, Bool.false_eq_true, if_false, gpv_u13]
    exact (ExecLe.push 14 b₀ _).cast (by simp) le_rfl
  · simp only [gpv_s13, hu, if_true, gpv_u13]
    exact (ExecLe.push 14 true _).cast (by simp) le_rfl

theorem gpv_ex_pushUT (s : GS) :
    ExecLe (.pop 13 (.push 14 true) (.push 14 true) (.halt false)) s.st
      (if s.U.headD false then .halt false
        else .norm {s with U := s.U.tail, Us := true :: s.Us}.st) 2 := by
  refine gpv_popD ?_
  cases hu : s.U.headD false
  · simp only [gpv_s13, hu, Bool.false_eq_true, if_false, gpv_u13]
    exact (ExecLe.push 14 true _).cast (by simp) le_rfl
  · simp only [gpv_s13, hu, if_true, gpv_u13]
    exact (ExecLe.halt false _).cast rfl (by omega)

/-- The state after one vertex. -/
def gpv_vstep (s : GS) (L : Str) (Wr : List (List SatSym)) (b : ℕ) : GS :=
  { s with V := L, R := s.R.tail, U := s.U.tail,
           Us := (s.R.headD false || s.U.headD false) :: s.Us,
           S := s.R.headD false :: s.S,
           W := enc Wr.tail,
           Ws := (enc (Wr.take 1)).reverse ++ s.Ws,
           B := List.replicate (if s.R.headD false then b - (Wr.headD []).length else b) true }

theorem gpv_ex_vB (s : GS) (L : Str) (Wr : List (List SatSym)) (b : ℕ)
    (hs : ∀ r ∈ Wr, sep ∉ r) (hV : s.V = true :: L) (hW : s.W = enc Wr)
    (hB : s.B = List.replicate b true) :
    ExecLe gpv_vB s.st
      (if !(s.R.headD false && s.U.headD false) &&
          (!s.R.headD false || decide ((Wr.headD []).length ≤ b)) then
        .norm (gpv_vstep s L Wr b).st
      else .halt false)
      (6 * (Wr.headD []).length + 10) := by
  unfold gpv_vB
  refine ExecLe.pop_cons (b := true) (s := L) (by simpa using hV) ?_
  simp only [↓reduceIte, gpv_u12]
  refine gpv_popD ?_
  simp only [gpv_s0, gpv_u0]
  by_cases hx : s.R.headD false = true
  · rw [if_pos hx]
    unfold gpv_vT
    by_cases hu : s.U.headD false = true
    · have h1 := gpv_ex_pushUT {s with V := L, R := s.R.tail}
      simp only [hu, if_true] at h1
      exact (ExecLe.seq_halt h1).cast (by simp only [hx, hu]; rfl) (by omega)
    · have h1 := gpv_ex_pushUT {s with V := L, R := s.R.tail}
      simp only [hu, Bool.false_eq_true, if_false] at h1
      have h3 := gpv_ex_rowsBud 5 6 8 (by decide) (by decide) (by decide) Wr
        (update {s with V := L, R := s.R.tail, U := s.U.tail, Us := true :: s.Us}.st 15
          (true :: s.S)) b hs (by simpa using hW) (by simpa using hB)
      refine (h1.seq_norm ((ExecLe.push 15 true _).seq_norm h3)).cast ?_ (by simp; omega)
      have hu' : s.U.headD false = false := by simpa using hu
      by_cases hle : (Wr.headD []).length ≤ b
      · simp only [gpv_vstep, hle, hx, hu', if_true, Bool.and_false, Bool.not_false,
          Bool.not_true, Bool.false_or, Bool.true_and, decide_true]
        simp
      · simp only [hle, hx, hu', if_false, Bool.and_false, Bool.not_false,
          Bool.not_true, Bool.false_or, Bool.true_and, decide_false, Bool.false_eq_true]
  · have hx' : s.R.headD false = false := by simpa using hx
    rw [if_neg hx]
    unfold gpv_vF
    refine ((gpv_ex_pushU _ false).seq_norm ((ExecLe.push 15 false _).seq_norm
      (gpv_ex_rowsP 5 6 20 [] (by decide) (by decide) (by decide) Wr _ hs
        (by simpa using hW)))).cast ?_ (by simp; omega)
    simp only [gpv_vstep, hx', Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self,
      if_true, Bool.false_or, if_false, Bool.false_eq_true]
    simp [hB]

/-! ## The vertex loop -/

/-- The state after the vertex loop. -/
def gpv_vend (s : GS) (m : ℕ) (Wr : List (List SatSym)) (b : ℕ) : GS :=
  { s with V := [], R := s.R.drop m, U := s.U.drop m,
           Us := (gpv_vor m s.R s.U).reverse ++ s.Us,
           S := (gpv_pad m s.R).reverse ++ s.S,
           W := enc (Wr.drop m),
           Ws := (enc (Wr.take m)).reverse ++ s.Ws,
           B := List.replicate (b - gpv_vsum m s.R Wr) true }

theorem gpv_vcond (m : ℕ) (R U : Str) (Wr : List (List SatSym)) (b : ℕ) :
    (gpv_vdis (m + 1) R U && decide (gpv_vsum (m + 1) R Wr ≤ b)) =
      ((!(R.headD false && U.headD false) && (!R.headD false || decide ((Wr.headD []).length ≤ b)))
        && (gpv_vdis m R.tail U.tail && decide (gpv_vsum m R.tail Wr.tail ≤
          (if R.headD false then b - (Wr.headD []).length else b)))) := by
  simp only [gpv_vdis, gpv_vsum]
  rcases R with _ | ⟨x, R⟩ <;> rcases U with _ | ⟨u, U⟩ <;> try cases x <;> try cases u
  all_goals simp
  all_goals (rcases gpv_vdis m _ _ with _ | _ <;> simp)
  all_goals (rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega))

theorem gpv_vend_step (s : GS) (L : Str) (m : ℕ) (Wr : List (List SatSym)) (b : ℕ) :
    gpv_vend (gpv_vstep s L Wr b) m Wr.tail
      (if s.R.headD false then b - (Wr.headD []).length else b) = gpv_vend s (m + 1) Wr b := by
  have e1 : gpv_vsum (m + 1) s.R Wr =
      (if s.R.headD false then (Wr.headD []).length else 0) + gpv_vsum m s.R.tail Wr.tail := rfl
  unfold gpv_vend gpv_vstep
  rw [gpv_drop_succ s.R, gpv_drop_succ s.U, gpv_drop_succ Wr, gpv_take_succ Wr m, e1]
  simp only [gpv_enc_append, List.reverse_append, List.append_assoc, gpv_vor, gpv_pad,
    List.reverse_cons, GS.mk.injEq, true_and]
  cases s.R.headD false <;> simp [Nat.sub_sub]

theorem gpv_sum_headD (Wr : List (List SatSym)) :
    (Wr.map List.length).sum = (Wr.headD []).length + (Wr.tail.map List.length).sum := by
  cases Wr <;> simp

theorem gpv_ex_vL : ∀ (m : ℕ) (s : GS) (Wr : List (List SatSym)) (b : ℕ),
    (∀ r ∈ Wr, sep ∉ r) → s.V = List.replicate m true → s.W = enc Wr →
    s.B = List.replicate b true →
    ExecLe gpv_vL s.st
      (if gpv_vdis m s.R s.U && decide (gpv_vsum m s.R Wr ≤ b) then
        .norm (gpv_vend s m Wr b).st else .halt false)
      (6 * (Wr.map List.length).sum + 11 * m + 2)
  | 0, s, Wr, b, _, hV, hW, hB => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hV) (ExecLe.brk _))).cast ?_
      (by omega)
    have : gpv_vend s 0 Wr b = s := by
      cases s; simp_all [gpv_vend, gpv_vor, gpv_pad, gpv_vsum]
    simp [gpv_vdis, gpv_vsum, this]
  | m + 1, s, Wr, b, hs, hV, hW, hB => by
    have hb := gpv_ex_vB s (List.replicate m true) Wr b hs (by simpa [List.replicate_succ] using hV)
      hW hB
    rw [gpv_vcond]
    have hsum := gpv_sum_headD Wr
    by_cases c1 : (!(s.R.headD false && s.U.headD false) &&
        (!s.R.headD false || decide ((Wr.headD []).length ≤ b))) = true
    · rw [if_pos c1] at hb
      have ih := gpv_ex_vL m (gpv_vstep s (List.replicate m true) Wr b) Wr.tail
        (if s.R.headD false then b - (Wr.headD []).length else b)
        (fun r hr => hs r (List.mem_of_mem_tail hr)) rfl rfl rfl
      refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
      rw [c1, Bool.true_and, gpv_vend_step]
      rfl
    · rw [if_neg c1] at hb
      refine (ExecLe.loop_halt hb).cast ?_ (by omega)
      simp only [Bool.not_eq_true] at c1
      rw [c1, Bool.false_and, if_neg (by decide)]

end Pnp.Karp.GraphPart
