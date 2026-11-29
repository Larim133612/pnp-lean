import Pnp.Karp.PathPart
import Pnp.Karp.PartTriProgB

/-!
# The PARTITION INTO PATHS OF LENGTH 2 program, part B: the gadget rows and the row loop

Same state and building blocks as the PARTITION INTO TRIANGLES program
(`Pnp/Karp/PartTriProgA.lean`, `Pnp/Karp/PartTriProgB.lean`: `ptp_rowS`, `ptp_rowZ`, `ptp_rdR`);
only the gadget changes (`PathPart.gad`, `Pnp/Karp/PathPart.lean`).

* `ppp_gad`: the nine rows of a gadget (`g = 9 i`), then `g ↦ g + 9` and clear stack `5`;
* `ppp_rowL`: for every remaining input row, read it and print its gadget.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PathPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD Pnp.Karp.PartTri

/-! ## The gadget -/

def ppp_gad : Cmd :=
  .seq (ptp_rowS 0 [sep]) (.seq (ptp_rowZ [pos, sep]) (.seq (ptp_rowZ [pos, sep])
  (.seq (ptp_rowS 1 [zero, zero, zero, sep]) (.seq (ptp_rowZ [zero, zero, zero, pos, sep])
  (.seq (ptp_rowZ [zero, zero, pos, pos, sep])
  (.seq (ptp_rowS 2 [zero, zero, zero, zero, zero, zero, sep])
  (.seq (ptp_rowZ [zero, zero, zero, zero, zero, zero, pos, sep])
  (.seq (ptp_rowZ [zero, zero, zero, zero, zero, pos, pos, sep])
  (.seq (pushList 7 (rv (uRow 9))) (drain 5))))))))))

/-- The printed gadget. -/
def ppp_gO (N g : ℕ) (r : List SatSym) : List SatSym :=
  selP 0 r ++ zr g ++ [sep] ++ (zr (g + N) ++ [pos, sep]) ++ (zr (g + N) ++ [pos, sep]) ++
  (selP 1 r ++ zr g ++ [zero, zero, zero, sep]) ++
  (zr (g + N) ++ [zero, zero, zero, pos, sep]) ++
  (zr (g + N) ++ [zero, zero, pos, pos, sep]) ++
  (selP 2 r ++ zr g ++ [zero, zero, zero, zero, zero, zero, sep]) ++
  (zr (g + N) ++ [zero, zero, zero, zero, zero, zero, pos, sep]) ++
  (zr (g + N) ++ [zero, zero, zero, zero, zero, pos, pos, sep])

theorem ppp_gO_eq (N i : ℕ) (r : List SatSym) :
    ppp_gO N (9 * i) r = (PathPart.gad N i r).flatMap (· ++ [sep]) := by
  simp only [ppp_gO, PathPart.gad, zr, List.flatMap_cons, List.flatMap_nil, List.replicate_add,
    Nat.add_comm (9 * i) N, List.append_assoc, List.append_nil]
  simp [List.replicate_succ]

theorem ppp_ex_gad (i : Str) (N g : ℕ) (r : List SatSym) (E : List SatSym) :
    ExecLe ppp_gad (srp_st (rv E) i [] (rv (uRow N)) (r.flatMap ic) [] (rv (uRow g)) [] [])
      (.norm (srp_st (rv (E ++ ppp_gO N g r)) i [] (rv (uRow N)) [] [] (rv (uRow (g + 9))) [] []))
      (400 * (r.length + N + g + 1)) := by
  set P := r.flatMap ic
  have q1 := ptp_ex_rowS 0 [sep] i (rv (uRow N)) r g E
  set E1 := E ++ selP 0 r ++ zr g ++ [sep]
  have q2 := ptp_ex_rowZ [pos, sep] i P N g E1
  set E2 := E1 ++ zr (g + N) ++ [pos, sep]
  have q3 := ptp_ex_rowZ [pos, sep] i P N g E2
  set E3 := E2 ++ zr (g + N) ++ [pos, sep]
  have q4 := ptp_ex_rowS 1 [zero, zero, zero, sep] i (rv (uRow N)) r g E3
  set E4 := E3 ++ selP 1 r ++ zr g ++ [zero, zero, zero, sep]
  have q5 := ptp_ex_rowZ [zero, zero, zero, pos, sep] i P N g E4
  set E5 := E4 ++ zr (g + N) ++ [zero, zero, zero, pos, sep]
  have q6 := ptp_ex_rowZ [zero, zero, pos, pos, sep] i P N g E5
  set E6 := E5 ++ zr (g + N) ++ [zero, zero, pos, pos, sep]
  have q7 := ptp_ex_rowS 2 [zero, zero, zero, zero, zero, zero, sep] i (rv (uRow N)) r g E6
  set E7 := E6 ++ selP 2 r ++ zr g ++ [zero, zero, zero, zero, zero, zero, sep]
  have q8 := ptp_ex_rowZ [zero, zero, zero, zero, zero, zero, pos, sep] i P N g E7
  set E8 := E7 ++ zr (g + N) ++ [zero, zero, zero, zero, zero, zero, pos, sep]
  have q9 := ptp_ex_rowZ [zero, zero, zero, zero, zero, pos, pos, sep] i P N g E8
  set E9 := E8 ++ zr (g + N) ++ [zero, zero, zero, zero, zero, pos, pos, sep]
  have e9 : E9 = E ++ ppp_gO N g r := by
    simp only [E9, E8, E7, E6, E5, E4, E3, E2, E1, ppp_gO, List.append_assoc]
  rw [e9] at q9
  have q10 := ExecLe.of (exec_pushList 7 (rv (uRow 9))
    (srp_st (rv (E ++ ppp_gO N g r)) i [] (rv (uRow N)) P [] (rv (uRow g)) [] []))
  simp only [srp_u7, srp_st7, ← fpup_rv_uRow_add] at q10
  have q11 := ExecLe.of (exec_drain 5 P
    (srp_st (rv (E ++ ppp_gO N g r)) i [] (rv (uRow N)) P [] (rv (uRow (9 + g))) [] []) rfl)
  simp only [srp_u5] at q11
  have hall := q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm q11)))))))))
  refine hall.cast ?_ ?_
  · rw [Nat.add_comm g 9]
  · simp only [P, length_flatMap_ic, fpup_len_rv_uRow, List.length_cons, List.length_nil]
    omega

/-! ## The row loop -/

def ppp_rowB : Cmd := .seq ptp_rdR (.seq (move 2 5) ppp_gad)
def ppp_rowL : Cmd := .loop (tpp_pk 1 ppp_rowB)

/-- The printed gadgets of the rows `rs`, the first one with index `i`. -/
def ppp_G (N : ℕ) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | i, r :: rs => (PathPart.gad N i r).flatMap (· ++ [sep]) ++ ppp_G N (i + 1) rs

theorem ppp_ex_rowB (N i : ℕ) (r : List SatSym) (rest : Str) (E : List SatSym) (hr : sep ∉ r) :
    ExecLe ppp_rowB (srp_st (rv E) ((r ++ [sep]).flatMap ic ++ rest) [] (rv (uRow N)) [] []
        (rv (uRow (9 * i))) [] [])
      (.norm (srp_st (rv (E ++ (PathPart.gad N i r).flatMap (· ++ [sep]))) rest [] (rv (uRow N))
        [] [] (rv (uRow (9 * (i + 1)))) [] []))
      (5 * r.length + 4 + (4 * r.length + 2) + 400 * (r.length + N + 9 * i + 1)) := by
  have h1 := ptp_ex_rdR (rv E) (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [] r rest [] hr
  simp only [List.append_nil] at h1
  have h2 := ExecLe.of (exec_move (a := 2) (b := 5) (by decide) (rv r)
    (srp_st (rv E) rest (rv r) (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] []) rfl)
  simp only [srp_u2, srp_u5, srp_st5, List.append_nil] at h2
  have e : (rv r).reverse = r.flatMap ic := by simp [rv]
  rw [e] at h2
  have h3 := ppp_ex_gad rest N (9 * i) r E
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · rw [ppp_gO_eq, show 9 * i + 9 = 9 * (i + 1) by ring]
  · simp only [rv, List.length_reverse, length_flatMap_ic]; omega

theorem ppp_ex_rowL (N Z : ℕ) (hN : N ≤ Z) : ∀ (rs : List (List SatSym)) (i : ℕ) (E : List SatSym),
    (∀ r ∈ rs, sep ∉ r ∧ r.length ≤ Z) → i + rs.length ≤ Z →
    ExecLe ppp_rowL (srp_st (rv E) (fpup_code rs) [] (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [])
      (.norm (srp_st (rv (E ++ ppp_G N i rs)) [] [] (rv (uRow N)) [] []
        (rv (uRow (9 * (i + rs.length)))) [] []))
      ((rs.length + 1) * (5000 * Z + 500))
  | [], i, E, _, _ => by
    have h : ExecLe ppp_rowL
        (srp_st (rv E) (fpup_code []) [] (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [])
        (.norm (srp_st (rv E) (fpup_code []) [] (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [])) 2 :=
      ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))
    exact h.cast (by simp [ppp_G, fpup_code]) (by simp)
  | r :: rs, i, E, hr, hi => by
    have hr1 := hr r List.mem_cons_self
    obtain ⟨b, M', hbm⟩ : ∃ b M', fpup_code (r :: rs) = b :: M' := by
      rw [fpup_code_cons]
      rcases r with _ | ⟨s, r⟩
      · exact ⟨_, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have hB := ppp_ex_rowB N i r (fpup_code rs) E hr1.1
    rw [← fpup_code_cons] at hB
    have h1 := tpp_ex_pk _ (k := 1) hbm hB
    have ih := ppp_ex_rowL N Z hN rs (i + 1) (E ++ (PathPart.gad N i r).flatMap (· ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy)) (by simp at hi; omega)
    refine (ExecLe.loop_norm h1 ih).cast ?_ ?_
    · simp only [ppp_G, List.append_assoc, List.length_cons]
      congr 4
      ring
    · have := hr1.2
      simp only [List.length_cons] at hi ⊢
      nlinarith

end Pnp.Karp.PathPart
