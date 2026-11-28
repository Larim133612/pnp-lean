import Pnp.Karp.JobShop
import Pnp.Karp.FlowShopProg

/-!
# The unary job-shop reduction program, part A: the item loop and the job `J₀`

The program reuses the state `srp_st` and the small loops of `Pnp/Karp/SeqRDProgA.lean`.
Stacks: `0` the output; `1` the code of the rows; `2` the row buffer; `5` `rv (uRow B)`;
`6` `rv (uRow D)`; `8` the counter `m`.

* `jsp_itL`: for every row `r` but the last one, print the task `(|r|, 0, 0)`;
* `jsp_J`: print the `2 m - 1` tasks of `J₀` (nothing if `m = 0`).
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.JobShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.FlowShop

/-! ## Printing an item task -/

def jsp_pr : Cmd :=
  .seq (copyVia 2 0 3) (.seq (drain 2) (pushList 0 (rv [sep, sep, sep])))

theorem jsp_ex_pr (n : ℕ) (E : List SatSym) (i c p d ac k x : Str) :
    ExecLe jsp_pr (srp_st (rv E) i (rv (uRow n)) c p d ac k x)
      (.norm (srp_st (rv (E ++ (job n 0 0).flatMap (· ++ [sep]))) i [] c p d ac k x))
      (20 * n + 20) := by
  have h2 := srp_ex_cp (rv E) i (rv (uRow n)) c p d ac k x (a := 2) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_dr2 (rv (E ++ uRow n)) i (rv (uRow n)) c p d ac k x
  have h4 := srp_ex_em i [] c p d ac k x (E ++ uRow n) [sep, sep, sep]
  refine (h2.seq_norm (h3.seq_norm h4)).cast ?_ ?_
  · congr 2; simp [job, uRow]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

/-! ## The item loop -/

def jsp_itL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 jsp_pr))

/-- The printed item tasks. -/
def jsp_itO (rows : List (List SatSym)) : List SatSym :=
  (rows.dropLast.flatMap (fun r => job r.length 0 0)).flatMap (· ++ [sep])

theorem jsp_ex_itL (Z : ℕ) (c p d ac k x : Str) : ∀ (rows : List (List SatSym)) (E : List SatSym),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe jsp_itL (srp_st (rv E) (fpup_code rows) [] c p d ac k x)
      (.norm (srp_st (rv (E ++ jsp_itO rows)) [] (rv (uRow (rows.getLastD []).length)) c p
        d ac k x))
      ((rows.length + 1) * (30 * Z + 40))
  | [], E, _ => by
    have h1 := fpup_ex_rdRow_nil (srp_st (rv E) (fpup_code []) [] c p d ac k x) rfl
    have h2 : ExecLe (tpp_pk 1 jsp_pr) (srp_st (rv E) (fpup_code []) [] c p d ac k x)
        (.brk (srp_st (rv E) (fpup_code []) [] c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [jsp_itO, fpup_code, uRow]
  | [r], E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := fpup_ex_rdRow r [] (srp_st (rv E) (fpup_code [r]) [] c p d ac k x)
      hr1.1 (by simp [fpup_code])
    rw [srp_u1, srp_u2] at h1
    simp only [srp_st2, List.append_nil] at h1
    have h2 : ExecLe (tpp_pk 1 jsp_pr)
        (srp_st (rv E) [] (rv (uRow r.length)) c p d ac k x)
        (.brk (srp_st (rv E) [] (rv (uRow r.length)) c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [jsp_itO]
    · simp only [List.length_cons, List.length_nil]; nlinarith
  | r :: r' :: rs, E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := fpup_ex_rdRow r (fpup_code (r' :: rs))
      (srp_st (rv E) (fpup_code (r :: r' :: rs)) [] c p d ac k x) hr1.1
      (by rw [fpup_code_cons]; rfl)
    rw [srp_u1, srp_u2] at h1
    simp only [srp_st2, List.append_nil] at h1
    obtain ⟨b, M', hbm⟩ : ∃ b M', fpup_code (r' :: rs) = b :: M' := by
      rw [fpup_code_cons]
      rcases r' with _ | ⟨s, r'⟩
      · exact ⟨_, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have h2 := tpp_ex_pk (srp_st (rv E) (fpup_code (r' :: rs)) (rv (uRow r.length)) c p
      d ac k x) (k := 1) hbm (jsp_ex_pr r.length E _ c p d ac k x)
    have ih := jsp_ex_itL Z c p d ac k x (r' :: rs)
      (E ++ (job r.length 0 0).flatMap (· ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · congr 2
      · simp [jsp_itO, List.flatMap_append]
    · have := hr1.2
      simp only [List.length_cons] at this ⊢
      nlinarith

/-! ## The job `J₀` -/

/-- The printed task `0` of `J₀`: `B sep 1 sep sep`. -/
def jsp_fO (B : ℕ) : List SatSym := uRow B ++ [sep, pos, sep, sep]

/-- The printed tasks `2 j + 1, 2 j + 2` of `J₀`: `1 sep sep 1 sep B sep 1 sep 1 sep`. -/
def jsp_bO (B : ℕ) : List SatSym := [pos, sep, sep, pos, sep] ++ uRow B ++ [sep, pos, sep, pos, sep]

/-- The printed job `J₀`. -/
def jsp_J0 (B m : ℕ) : List SatSym :=
  if m = 0 then [] else jsp_fO B ++ (List.replicate (m - 1) (jsp_bO B)).flatten

theorem jsp_J0_eq_aux (B : ℕ) : ∀ k : ℕ,
    ((List.range (2 * k + 1)).flatMap
        (fun t => job (j0Task B t).1 (j0Task B t).2.1 (j0Task B t).2.2)).flatMap (· ++ [sep]) =
      jsp_fO B ++ (List.replicate k (jsp_bO B)).flatten
  | 0 => by simp [j0Task, job, jsp_fO, uRow]
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      jsp_J0_eq_aux B k, List.replicate_succ', List.flatten_append]
    have e1 : j0Task B (2 * k + 1) = (1, 0, 1) := by
      simp [j0Task, show (2 * k + 1) % 2 = 1 by omega]
    have e2 : j0Task B (2 * k + 2) = (B, 1, 1) := by
      simp [j0Task, show (2 * k + 2) % 2 = 0 by omega]
    simp only [List.flatMap_cons, List.flatMap_nil, e1, e2]
    simp [job, jsp_bO, uRow]

theorem jsp_J0_eq (B m : ℕ) :
    ((List.range (2 * m - 1)).flatMap
        (fun t => job (j0Task B t).1 (j0Task B t).2.1 (j0Task B t).2.2)).flatMap (· ++ [sep]) =
      jsp_J0 B m := by
  rcases m with _ | k
  · simp [jsp_J0]
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, jsp_J0_eq_aux]
    simp [jsp_J0]

def jsp_f : Cmd := .seq (copyVia 5 0 3) (pushList 0 (rv [sep, pos, sep, sep]))

def jsp_b : Cmd :=
  .seq (pushList 0 (rv [pos, sep, sep, pos, sep])) (.seq (copyVia 5 0 3)
    (pushList 0 (rv [sep, pos, sep, pos, sep])))

def jsp_L : Cmd := .loop (.pop 8 .brk jsp_b jsp_b)

def jsp_J : Cmd := .pop 8 .skip (.seq jsp_f jsp_L) (.seq jsp_f jsp_L)

theorem jsp_ex_f (B : ℕ) (E : List SatSym) (i rb c d ac k x : Str) :
    ExecLe jsp_f (srp_st (rv E) i rb c (rv (uRow B)) d ac k x)
      (.norm (srp_st (rv (E ++ jsp_fO B)) i rb c (rv (uRow B)) d ac k x)) (10 * B + 20) := by
  have h1 := srp_ex_cp (rv E) i rb c (rv (uRow B)) d ac k x
    (a := 5) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st5, srp_st0, ← rv_append] at h1
  have h2 := srp_ex_em i rb c (rv (uRow B)) d ac k x (E ++ uRow B) [sep, pos, sep, sep]
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 2; simp [jsp_fO]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

theorem jsp_ex_b (B : ℕ) (E : List SatSym) (i rb c d ac k x : Str) :
    ExecLe jsp_b (srp_st (rv E) i rb c (rv (uRow B)) d ac k x)
      (.norm (srp_st (rv (E ++ jsp_bO B)) i rb c (rv (uRow B)) d ac k x)) (10 * B + 30) := by
  have h1 := srp_ex_em i rb c (rv (uRow B)) d ac k x E [pos, sep, sep, pos, sep]
  have h2 := srp_ex_cp (rv (E ++ [pos, sep, sep, pos, sep])) i rb c (rv (uRow B)) d ac k x
    (a := 5) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st5, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_em i rb c (rv (uRow B)) d ac k x
    (E ++ [pos, sep, sep, pos, sep] ++ uRow B) [sep, pos, sep, pos, sep]
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 2; simp [jsp_bO]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

theorem jsp_ex_L (B : ℕ) (i rb c d ac x : Str) : ∀ (t : ℕ) (E : List SatSym),
    ExecLe jsp_L (srp_st (rv E) i rb c (rv (uRow B)) d ac (List.replicate t false) x)
      (.norm (srp_st (rv (E ++ (List.replicate t (jsp_bO B)).flatten)) i rb c (rv (uRow B)) d
        ac [] x))
      (t * (10 * B + 31) + 2)
  | 0, E => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp) (by omega)
  | t + 1, E => by
    have hb : ExecLe (.pop 8 .brk jsp_b jsp_b)
        (srp_st (rv E) i rb c (rv (uRow B)) d ac (List.replicate (t + 1) false) x)
        (.norm (srp_st (rv (E ++ jsp_bO B)) i rb c (rv (uRow B)) d ac
          (List.replicate t false) x))
        (10 * B + 31) := by
      refine ExecLe.pop_same (s := List.replicate t false) rfl ?_
      rw [srp_u8]
      exact jsp_ex_b B E i rb c d ac _ x
    have ih := jsp_ex_L B i rb c d ac x t (E ++ jsp_bO B)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by nlinarith)
    congr 1
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem jsp_ex_J (B m : ℕ) (E : List SatSym) (i rb c d ac x : Str) :
    ExecLe jsp_J (srp_st (rv E) i rb c (rv (uRow B)) d ac (List.replicate m false) x)
      (.norm (srp_st (rv (E ++ jsp_J0 B m)) i rb c (rv (uRow B)) d ac [] x))
      (m * (10 * B + 31) + 10 * B + 30) := by
  rcases m with _ | t
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [jsp_J0]) (by omega)
  · have h := (jsp_ex_f B E i rb c d ac (List.replicate t false) x).seq_norm
      (jsp_ex_L B i rb c d ac x t (E ++ jsp_fO B))
    rw [← srp_u8 (rv E) i rb c (rv (uRow B)) d ac (List.replicate (t + 1) false) x] at h
    refine (ExecLe.pop_same (s := List.replicate t false) rfl h).cast ?_ ?_
    · simp [jsp_J0, List.append_assoc]
    · nlinarith

end Pnp.Karp.JobShop
