import Pnp.Karp.MinSumSq
import Pnp.Karp.NumTSProgA
import Pnp.Karp.SeqRDProg

/-!
# Unary MINIMUM SUM OF SQUARES reduction program, part A: small loops

State `srp_st` (`Pnp/Karp/SeqRDProgA.lean`).

* `msp_half`: turn the row buffer `rv (uRow n)` (stack `2`) into the counter `n` on stack `4`;
* `msp_rowL`: print every row but the last one (as `uRow |r|`), the last row stays in the
  buffer.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.MinSumSq

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.NumTS

/-! ## Halving the buffer -/

def msp_H1 : Cmd := .pop 2 .brk (.push 4 false) (.push 4 false)
def msp_half : Cmd := .loop (.pop 2 .brk msp_H1 msp_H1)

theorem msp_ex_half (o i p d ac k x : Str) : ∀ (n : ℕ) (c : Str),
    ExecLe msp_half (srp_st o i (rv (uRow n)) c p d ac k x)
      (.norm (srp_st o i [] (List.replicate n false ++ c) p d ac k x)) (3 * n + 2)
  | 0, c => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp [uRow])
      (by omega)
  | n + 1, c => by
    have e : rv (uRow (n + 1)) = false :: true :: rv (uRow n) := by
      rw [fpup_rv_uRow_succ]; rfl
    have hb : ExecLe (.pop 2 .brk msp_H1 msp_H1)
        (srp_st o i (rv (uRow (n + 1))) c p d ac k x)
        (.norm (srp_st o i (rv (uRow n)) (false :: c) p d ac k x)) 3 := by
      rw [e]
      refine ExecLe.pop_cons (b := false) (s := true :: rv (uRow n)) rfl ?_
      simp only [Bool.false_eq_true, ite_false]
      rw [srp_u2]
      refine ExecLe.pop_cons (b := true) (s := rv (uRow n)) rfl ?_
      simp only [ite_true]
      rw [srp_u2]
      exact (ExecLe.push 4 false _).cast (by rw [srp_u4, srp_st4]) le_rfl
    have ih := msp_ex_half o i p d ac k x n (false :: c)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    congr 1
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-! ## Draining stacks `5` and `6` -/

section
variable (o i rb c p d ac k x : Str)

theorem msp_ex_dr5 :
    ExecLe (drain 5) (srp_st o i rb c p d ac k x) (.norm (srp_st o i rb c [] d ac k x))
      (2 * p.length + 2) :=
  (ExecLe.of (exec_drain 5 p _ rfl)).cast (by rw [srp_u5]) le_rfl

theorem msp_ex_dr6 :
    ExecLe (drain 6) (srp_st o i rb c p d ac k x) (.norm (srp_st o i rb c p [] ac k x))
      (2 * d.length + 2) :=
  (ExecLe.of (exec_drain 6 d _ rfl)).cast (by rw [srp_u6]) le_rfl

end

/-! ## The row loop -/

def msp_rowL : Cmd := .loop (.seq fpup_rdRow (tpp_pk 1 ntp_prY))

/-- The printed rows (all but the last one). -/
def msp_O (rows : List (List SatSym)) : List SatSym :=
  (rows.dropLast.map (fun r => uRow r.length)).flatMap (· ++ [sep])

theorem msp_ex_rowL (Z : ℕ) (c p d ac k x : Str) :
    ∀ (rows : List (List SatSym)) (E : List SatSym), (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe msp_rowL (srp_st (rv E) (fpup_code rows) [] c p d ac k x)
      (.norm (srp_st (rv (E ++ msp_O rows)) [] (rv (uRow (rows.getLastD []).length)) c p d ac
        k x))
      ((rows.length + 1) * (30 * Z + 40))
  | [], E, _ => by
    have h1 := fpup_ex_rdRow_nil (srp_st (rv E) (fpup_code []) [] c p d ac k x) rfl
    have h2 : ExecLe (tpp_pk 1 ntp_prY) (srp_st (rv E) (fpup_code []) [] c p d ac k x)
        (.brk (srp_st (rv E) (fpup_code []) [] c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ (by simp)
    simp [msp_O, fpup_code, uRow]
  | [r], E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r [] (rv E) c p d ac k x hr1.1
    have h2 : ExecLe (tpp_pk 1 ntp_prY)
        (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) c p d ac k x)
        (.brk (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) c p d ac k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [msp_O, ntp_code_nil]
    · simp only [List.length_cons, List.length_nil]; nlinarith [hr1.2]
  | r :: r' :: rs, E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r (r' :: rs) (rv E) c p d ac k x hr1.1
    obtain ⟨b, M', hbm⟩ := ntp_code_ne r' rs
    have h2 := tpp_ex_pk (srp_st (rv E) (fpup_code (r' :: rs)) (rv (uRow r.length)) c p
      d ac k x) (k := 1) hbm (ntp_ex_prY r.length E _ c p d ac k x)
    have ih := msp_ex_rowL Z c p d ac k x (r' :: rs) (E ++ (uRow r.length ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ ?_
    · congr 2
      simp [msp_O]
    · have := hr1.2
      simp only [List.length_cons] at this ⊢
      nlinarith

end Pnp.Karp.MinSumSq
