import Pnp.Karp.GraphPart
import Pnp.Karp.SeqRDProg
import Pnp.Karp.ThreePartUProg
import Pnp.Karp.PartProg

/-!
# The GRAPH PARTITIONING reduction program, part A: the state and the generic loops

The program `gpp_redCmd` (`Pnp/Karp/GraphPartProg.lean`) works on the stacks (state `gst`):
`0` the output `rv E`; `1` the code of the input rows; `2` the row buffer; `3` temporary;
`4` the counter `N`; `5`, `6`, `7` scratch counters; `8` a copy of the input; `9` the row
`rv (uRow o)` of the current vertex; `10` the counter of the outer pair loop; `11` the counter
of the inner pair loop; `12` the row `rv (uRow s)` of the second vertex.

Generic loops (any stacks):

* `gpp_h a d`: pop two bits of `a` at a time, pushing one `false` onto `d` (floor halving; it
  turns the buffer `rv (uRow n)` into the counter `false ^ n`);
* `gpp_sub a d`: pop one bit of `d` per two bits of `a` (subtraction of a buffer);
* `gpp_mul a s d`: append one copy of stack `s` onto `d` per bit of `a`;
* `gpp_rep a L`: print `L` once per bit of `a`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.Partition Pnp.Karp.SeqRD

/-! ## Halving -/

def gpp_hB (a d : ℕ) : Cmd := .pop a .brk (.push d false) (.push d false)
def gpp_h (a d : ℕ) : Cmd := .loop (.pop a .brk (gpp_hB a d) (gpp_hB a d))

theorem gpp_ex_h {a d : ℕ} (had : a ≠ d) : ∀ (l : Str) (σ : ℕ → Str), σ a = l →
    ExecLe (gpp_h a d) σ
      (.norm (update (update σ a []) d (List.replicate (l.length / 2) false ++ σ d)))
      (2 * l.length + 3)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | [x], σ, h => (ExecLe.loop_brk (ExecLe.pop_same h
      (ExecLe.pop_nil (by rw [update_self]) (ExecLe.brk _)))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: y :: l, σ, h => by
    have h1 : ExecLe (.pop a .brk (gpp_hB a d) (gpp_hB a d)) σ
        (.norm (update (update σ a l) d (false :: σ d))) 3 := by
      refine ExecLe.pop_same h ?_
      refine ExecLe.pop_same (by rw [update_self]) ?_
      rw [update_idem]
      exact (ExecLe.push d false _).cast (by rw [update_of_ne had.symm]) le_rfl
    have ih := gpp_ex_h had l (update (update σ a l) d (false :: σ d))
      (by rw [update_of_ne had, update_self])
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    have e : (x :: y :: l).length / 2 = l.length / 2 + 1 := by simp; omega
    rw [e, List.replicate_succ']
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all

/-! ## Subtraction -/

def gpp_sP (d : ℕ) : Cmd := .pop d .skip .skip .skip
def gpp_sB (a d : ℕ) : Cmd := .pop a .brk (gpp_sP d) (gpp_sP d)
def gpp_sub (a d : ℕ) : Cmd := .loop (.pop a .brk (gpp_sB a d) (gpp_sB a d))

theorem gpp_ex_sub {a d : ℕ} (had : a ≠ d) : ∀ (l : Str) (M : ℕ) (σ : ℕ → Str), σ a = l →
    σ d = List.replicate M false →
    ExecLe (gpp_sub a d) σ
      (.norm (update (update σ a []) d (List.replicate (M - l.length / 2) false)))
      (2 * l.length + 3)
  | [], M, σ, h, hd => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | [x], M, σ, h, hd => (ExecLe.loop_brk (ExecLe.pop_same h
      (ExecLe.pop_nil (by rw [update_self]) (ExecLe.brk _)))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: y :: l, M, σ, h, hd => by
    have h1 : ExecLe (.pop a .brk (gpp_sB a d) (gpp_sB a d)) σ
        (.norm (update (update σ a l) d (List.replicate (M - 1) false))) 4 := by
      refine ExecLe.pop_same h ?_
      refine ExecLe.pop_same (by rw [update_self]) ?_
      rw [update_idem]
      rcases M with _ | M
      · have e0 : update σ a l d = [] := by rw [update_of_ne had.symm, hd]; rfl
        refine (ExecLe.pop_nil e0 (ExecLe.skip _)).cast ?_ (by omega)
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
      · have e0 : update σ a l d = false :: List.replicate M false := by
          rw [update_of_ne had.symm, hd]; rfl
        refine (ExecLe.pop_same e0 (ExecLe.skip _)).cast ?_ (by omega)
        congr 1
    have ih := gpp_ex_sub had l (M - 1) (update (update σ a l) d (List.replicate (M - 1) false))
      (by rw [update_of_ne had, update_self]) (by rw [update_self])
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    have e : M - 1 - l.length / 2 = M - (x :: y :: l).length / 2 := by simp; omega
    rw [e]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all

/-! ## Multiplication -/

def gpp_mul (a s d : ℕ) : Cmd := .loop (.pop a .brk (copyVia s d 3) (copyVia s d 3))

theorem gpp_ex_mul {a s d : ℕ} (has : a ≠ s) (had : a ≠ d) (hsd : s ≠ d) (ha3 : a ≠ 3)
    (hs3 : s ≠ 3) (hd3 : d ≠ 3) : ∀ (l : Str) (σ : ℕ → Str), σ a = l → σ 3 = [] →
    ExecLe (gpp_mul a s d) σ
      (.norm (update (update σ a []) d ((List.replicate l.length (σ s)).flatten ++ σ d)))
      (l.length * (5 * (σ s).length + 5) + 2)
  | [], σ, h, _ => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: l, σ, h, h3 => by
    have h1 : ExecLe (.pop a .brk (copyVia s d 3) (copyVia s d 3)) σ
        (.norm (update (update σ a l) d (σ s ++ σ d))) (5 * (σ s).length + 5) := by
      refine ExecLe.pop_same h ?_
      exact (ExecLe.of (exec_copyVia hsd hs3 hd3 _ (by rw [update_of_ne (Ne.symm ha3), h3]))).cast
        (by rw [update_of_ne has.symm, update_of_ne had.symm])
        (by rw [update_of_ne has.symm])
    have ih := gpp_ex_mul has had hsd ha3 hs3 hd3 l (update (update σ a l) d (σ s ++ σ d))
      (by rw [update_of_ne had, update_self]) (by rw [update_of_ne (Ne.symm hd3),
        update_of_ne (Ne.symm ha3), h3])
    have e1 : (update (update σ a l) d (σ s ++ σ d)) s = σ s := by
      rw [update_of_ne hsd, update_of_ne has.symm]
    rw [e1] at ih
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; nlinarith)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [List.replicate_succ']

/-! ## Repeated printing -/

def gpp_rep (a : ℕ) (L : List SatSym) : Cmd := .loop (.pop a .brk (pp_emL L) (pp_emL L))

theorem gpp_ex_rep {a : ℕ} (ha : a ≠ 0) (L : List SatSym) : ∀ (l : Str) (σ : ℕ → Str)
    (E : List SatSym), σ a = l → σ 0 = rv E →
    ExecLe (gpp_rep a L) σ
      (.norm (update (update σ a []) 0 (rv (E ++ (List.replicate l.length L).flatten))))
      (l.length * (2 * L.length + 2) + 2)
  | [], σ, E, h, h0 => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: l, σ, E, h, h0 => by
    have h1 : ExecLe (.pop a .brk (pp_emL L) (pp_emL L)) σ
        (.norm (update (update σ a l) 0 (rv (E ++ L)))) (2 * L.length + 2) := by
      refine ExecLe.pop_same h ?_
      exact (pp_ex_emL' L E _ (by rw [update_of_ne (Ne.symm ha), h0])).cast rfl
        (by simp [rv, length_flatMap_ic])
    have ih := gpp_ex_rep ha L l (update (update σ a l) 0 (rv (E ++ L))) (E ++ L)
      (by rw [update_of_ne ha, update_self]) (by rw [update_self])
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; nlinarith)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [List.replicate_succ]

/-! ## The state -/

def gst (o i b n s1 s2 s3 x r1 c q r2 : Str) : ℕ → Str := fun j =>
  if j = 0 then o else if j = 1 then i else if j = 2 then b else if j = 4 then n
  else if j = 5 then s1 else if j = 6 then s2 else if j = 7 then s3 else if j = 8 then x else if j = 9 then r1
  else if j = 10 then c else if j = 11 then q else if j = 12 then r2 else []

section
variable (o i b n s1 s2 s3 x r1 c q r2 v : Str)

@[simp] theorem gst0 : gst o i b n s1 s2 s3 x r1 c q r2 0 = o := rfl
@[simp] theorem gst1 : gst o i b n s1 s2 s3 x r1 c q r2 1 = i := rfl
@[simp] theorem gst2 : gst o i b n s1 s2 s3 x r1 c q r2 2 = b := rfl
@[simp] theorem gst4 : gst o i b n s1 s2 s3 x r1 c q r2 4 = n := rfl
@[simp] theorem gst5 : gst o i b n s1 s2 s3 x r1 c q r2 5 = s1 := rfl
@[simp] theorem gst6 : gst o i b n s1 s2 s3 x r1 c q r2 6 = s2 := rfl
@[simp] theorem gst7 : gst o i b n s1 s2 s3 x r1 c q r2 7 = s3 := rfl
@[simp] theorem gst8 : gst o i b n s1 s2 s3 x r1 c q r2 8 = x := rfl
@[simp] theorem gst9 : gst o i b n s1 s2 s3 x r1 c q r2 9 = r1 := rfl
@[simp] theorem gst10 : gst o i b n s1 s2 s3 x r1 c q r2 10 = c := rfl
@[simp] theorem gst11 : gst o i b n s1 s2 s3 x r1 c q r2 11 = q := rfl
@[simp] theorem gst12 : gst o i b n s1 s2 s3 x r1 c q r2 12 = r2 := rfl
@[simp] theorem gst3 : gst o i b n s1 s2 s3 x r1 c q r2 3 = [] := rfl

@[simp] theorem gst_u0 : update (gst o i b n s1 s2 s3 x r1 c q r2) 0 v = gst v i b n s1 s2 s3 x r1 c q r2 := by
  funext j; by_cases hj : j = 0
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u1 : update (gst o i b n s1 s2 s3 x r1 c q r2) 1 v = gst o v b n s1 s2 s3 x r1 c q r2 := by
  funext j; by_cases hj : j = 1
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u2 : update (gst o i b n s1 s2 s3 x r1 c q r2) 2 v = gst o i v n s1 s2 s3 x r1 c q r2 := by
  funext j; by_cases hj : j = 2
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u4 : update (gst o i b n s1 s2 s3 x r1 c q r2) 4 v = gst o i b v s1 s2 s3 x r1 c q r2 := by
  funext j; by_cases hj : j = 4
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u5 : update (gst o i b n s1 s2 s3 x r1 c q r2) 5 v = gst o i b n v s2 s3 x r1 c q r2 := by
  funext j; by_cases hj : j = 5
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u6 : update (gst o i b n s1 s2 s3 x r1 c q r2) 6 v = gst o i b n s1 v s3 x r1 c q r2 := by
  funext j; by_cases hj : j = 6
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u7 : update (gst o i b n s1 s2 s3 x r1 c q r2) 7 v = gst o i b n s1 s2 v x r1 c q r2 := by
  funext j; by_cases hj : j = 7
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u8 : update (gst o i b n s1 s2 s3 x r1 c q r2) 8 v = gst o i b n s1 s2 s3 v r1 c q r2 := by
  funext j; by_cases hj : j = 8
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u9 : update (gst o i b n s1 s2 s3 x r1 c q r2) 9 v = gst o i b n s1 s2 s3 x v c q r2 := by
  funext j; by_cases hj : j = 9
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u10 : update (gst o i b n s1 s2 s3 x r1 c q r2) 10 v = gst o i b n s1 s2 s3 x r1 v q r2 := by
  funext j; by_cases hj : j = 10
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u11 : update (gst o i b n s1 s2 s3 x r1 c q r2) 11 v = gst o i b n s1 s2 s3 x r1 c v r2 := by
  funext j; by_cases hj : j = 11
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]
@[simp] theorem gst_u12 : update (gst o i b n s1 s2 s3 x r1 c q r2) 12 v = gst o i b n s1 s2 s3 x r1 c q v := by
  funext j; by_cases hj : j = 12
  · subst hj; rfl
  · simp only [update_of_ne hj, gst, hj, if_false]

end

end Pnp.Karp.GraphPart
