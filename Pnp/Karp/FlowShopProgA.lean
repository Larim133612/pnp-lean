import Pnp.Karp.FlowShop
import Pnp.Karp.SeqRDProg

/-!
# The unary flow-shop reduction program, part A: the item loop and the separator loop

The program reuses the state `srp_st` and the small loops of `Pnp/Karp/SeqRDProgA.lean`.
Stacks: `0` the output; `1` the code of the rows; `2` the row buffer; `5` `rv (uRow B)`;
`6` `rv (uRow D)`; `7` `rv (uRow (2 B))`; `8` the counter `m`.

* `fsp_itL`: for every row `r` but the last one, print the job `(0, |r|, 0)`;
* `fsp_sL`: for `t` bits on stack `8`, print the block `B sep 2B sep 2B sep`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.FlowShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD

/-! ## Printing an item job -/

def fsp_pr : Cmd :=
  .seq (pushList 0 (rv [sep])) (.seq (copyVia 2 0 3) (.seq (drain 2)
    (pushList 0 (rv [sep, sep]))))

theorem fsp_ex_pr (n : ℕ) (E : List SatSym) (i c p d ac k x : Str) :
    ExecLe fsp_pr (srp_st (rv E) i (rv (uRow n)) c p d ac k x)
      (.norm (srp_st (rv (E ++ (job 0 n 0).flatMap (· ++ [sep]))) i [] c p d ac k x))
      (20 * n + 20) := by
  have h1 := srp_ex_em i (rv (uRow n)) c p d ac k x E [sep]
  have h2 := srp_ex_cp (rv (E ++ [sep])) i (rv (uRow n)) c p d ac k x (a := 2) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_dr2 (rv (E ++ [sep] ++ uRow n)) i (rv (uRow n)) c p d ac k x
  have h4 := srp_ex_em i [] c p d ac k x (E ++ [sep] ++ uRow n) [sep, sep]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 2; simp [job, uRow]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

/-! ## The item loop -/

def fsp_itL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 fsp_pr))

/-- The printed item jobs. -/
def fsp_itO (rows : List (List SatSym)) : List SatSym :=
  (rows.dropLast.flatMap (fun r => job 0 r.length 0)).flatMap (· ++ [sep])

theorem fsp_ex_itL (Z : ℕ) (c p d ac k x : Str) : ∀ (rows : List (List SatSym)) (E : List SatSym),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe fsp_itL (srp_st (rv E) (fpup_code rows) [] c p d ac k x)
      (.norm (srp_st (rv (E ++ fsp_itO rows)) [] (rv (uRow (rows.getLastD []).length)) c p
        d ac k x))
      ((rows.length + 1) * (30 * Z + 40))
  | [], E, _ => by
    have h1 := fpup_ex_rdRow_nil (srp_st (rv E) (fpup_code []) [] c p d ac k x) rfl
    have h2 : ExecLe (tpp_pk 1 fsp_pr) (srp_st (rv E) (fpup_code []) [] c p d ac k x)
        (.brk (srp_st (rv E) (fpup_code []) [] c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [fsp_itO, fpup_code, uRow]
  | [r], E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := fpup_ex_rdRow r [] (srp_st (rv E) (fpup_code [r]) [] c p d ac k x)
      hr1.1 (by simp [fpup_code])
    rw [srp_u1, srp_u2] at h1
    simp only [srp_st2, List.append_nil] at h1
    have h2 : ExecLe (tpp_pk 1 fsp_pr)
        (srp_st (rv E) [] (rv (uRow r.length)) c p d ac k x)
        (.brk (srp_st (rv E) [] (rv (uRow r.length)) c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [fsp_itO]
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
      d ac k x) (k := 1) hbm (fsp_ex_pr r.length E _ c p d ac k x)
    have ih := fsp_ex_itL Z c p d ac k x (r' :: rs)
      (E ++ (job 0 r.length 0).flatMap (· ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · congr 2
      · simp [fsp_itO, List.flatMap_append]
    · have := hr1.2
      simp only [List.length_cons] at this ⊢
      nlinarith

/-! ## Printing a separator block -/

/-- The block `B sep 2B sep 2B sep`. -/
def fsp_blk (B : ℕ) : List SatSym :=
  uRow B ++ [sep] ++ uRow (2 * B) ++ [sep] ++ uRow (2 * B) ++ [sep]

def fsp_sb : Cmd :=
  .seq (copyVia 5 0 3) (.seq (pushList 0 (rv [sep])) (.seq (copyVia 7 0 3)
    (.seq (pushList 0 (rv [sep])) (.seq (copyVia 7 0 3) (pushList 0 (rv [sep]))))))

theorem fsp_ex_sb (B : ℕ) (E : List SatSym) (i rb c d k x : Str) :
    ExecLe fsp_sb (srp_st (rv E) i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x)
      (.norm (srp_st (rv (E ++ fsp_blk B)) i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x))
      (60 * B + 30) := by
  have h1 := srp_ex_cp (rv E) i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x
    (a := 5) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st5, srp_st0, ← rv_append] at h1
  have h2 := srp_ex_em i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x (E ++ uRow B) [sep]
  have h3 := srp_ex_cp (rv (E ++ uRow B ++ [sep])) i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x
    (a := 7) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st7, srp_st0, ← rv_append] at h3
  have h4 := srp_ex_em i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x
    (E ++ uRow B ++ [sep] ++ uRow (2 * B)) [sep]
  have h5 := srp_ex_cp (rv (E ++ uRow B ++ [sep] ++ uRow (2 * B) ++ [sep])) i rb c (rv (uRow B))
    d (rv (uRow (2 * B))) k x (a := 7) (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st7, srp_st0, ← rv_append] at h5
  have h6 := srp_ex_em i rb c (rv (uRow B)) d (rv (uRow (2 * B))) k x
    (E ++ uRow B ++ [sep] ++ uRow (2 * B) ++ [sep] ++ uRow (2 * B)) [sep]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · congr 2; simp [fsp_blk]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

/-! ## The separator loop -/

def fsp_sL : Cmd := .loop (.pop 8 .brk fsp_sb fsp_sb)

theorem fsp_ex_sL (B : ℕ) (i rb c d x : Str) : ∀ (t : ℕ) (E : List SatSym),
    ExecLe fsp_sL (srp_st (rv E) i rb c (rv (uRow B)) d (rv (uRow (2 * B)))
        (List.replicate t false) x)
      (.norm (srp_st (rv (E ++ (List.replicate t (fsp_blk B)).flatten)) i rb c (rv (uRow B)) d
        (rv (uRow (2 * B))) [] x))
      (t * (60 * B + 31) + 2)
  | 0, E => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp) (by omega)
  | t + 1, E => by
    have hb : ExecLe (.pop 8 .brk fsp_sb fsp_sb)
        (srp_st (rv E) i rb c (rv (uRow B)) d (rv (uRow (2 * B)))
          (List.replicate (t + 1) false) x)
        (.norm (srp_st (rv (E ++ fsp_blk B)) i rb c (rv (uRow B)) d (rv (uRow (2 * B)))
          (List.replicate t false) x))
        (60 * B + 31) := by
      refine ExecLe.pop_same (s := List.replicate t false) rfl ?_
      rw [srp_u8]
      exact fsp_ex_sb B E i rb c d _ x
    have ih := fsp_ex_sL B i rb c d x t (E ++ fsp_blk B)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by nlinarith)
    congr 1
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc]

/-! ## The separator part of `fsT` -/

theorem fsp_sep_eq (B M : ℕ) : ∀ n, n ≤ M →
    ((List.range (n + 1)).flatMap (fun k => job (if k = 0 then 0 else 2 * B) B
        (if k = M then 0 else 2 * B))).flatMap (· ++ [sep]) =
      [sep] ++ (List.replicate n (fsp_blk B)).flatten ++ uRow B ++ [sep] ++
        uRow (if n = M then 0 else 2 * B) ++ [sep]
  | 0, _ => by simp [job, uRow]
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, fsp_sep_eq B M n (by omega)]
    simp only [show n ≠ M by omega, if_false, show n + 1 ≠ 0 by omega, List.replicate_succ',
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    simp [job, fsp_blk]

end Pnp.Karp.FlowShop
