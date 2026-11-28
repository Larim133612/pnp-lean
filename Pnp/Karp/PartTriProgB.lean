import Pnp.Karp.PartTriProgA

/-!
# The PARTITION INTO TRIANGLES program, part B: the gadget rows and the row loop

* `ptp_rowS c L`: print `selP c r ++ zr g ++ L` (row code on stack `5`, `rv (uRow g)` on `7`);
* `ptp_rowZ L`: print `zr (g + N) ++ L` (`rv (uRow N)` on stack `4`);
* `ptp_gad`: the nine rows of a gadget (`g = 9 i`), then `g ↦ g + 9` and clear stack `5`;
* `ptp_rowL`: for every remaining input row, read it and print its gadget.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PartTri

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD

theorem ptp_flat_rep1 (a : SatSym) : ∀ n, (List.replicate n [a]).flatten = List.replicate n a
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, ptp_flat_rep1 a n]

/-! ## One row -/

def ptp_rowS (cc : ℕ) (L : List SatSym) : Cmd :=
  .seq (copyVia 5 6 3) (.seq (ptp_sel cc) (.seq (copyVia 7 8 3) (.seq (ptp_un [zero]) (ptp_em L))))

theorem ptp_ex_rowS (cc : ℕ) (L : List SatSym) (i Nc : Str) (r : List SatSym) (g : ℕ)
    (E : List SatSym) :
    ExecLe (ptp_rowS cc L) (srp_st (rv E) i [] Nc (r.flatMap ic) [] (rv (uRow g)) [] [])
      (.norm (srp_st (rv (E ++ selP cc r ++ zr g ++ L)) i [] Nc (r.flatMap ic) []
        (rv (uRow g)) [] []))
      (18 * r.length + 8 * cc + 16 * g + 2 * L.length + 30) := by
  have h1 := srp_ex_cp (rv E) i [] Nc (r.flatMap ic) [] (rv (uRow g)) [] [] (a := 5) (b := 6)
    (by decide) (by decide) (by decide)
  simp only [srp_u6, srp_st5, srp_st6, List.append_nil] at h1
  have h2 := ptp_ex_sel i [] Nc (r.flatMap ic) (rv (uRow g)) [] [] r cc E
  have h3 := srp_ex_cp (rv (E ++ selP cc r)) i [] Nc (r.flatMap ic) [] (rv (uRow g)) [] []
    (a := 7) (b := 8) (by decide) (by decide) (by decide)
  simp only [srp_u8, srp_st7, srp_st8, List.append_nil] at h3
  have h4 := ptp_ex_un [zero] i [] Nc (r.flatMap ic) [] (rv (uRow g)) [] g (E ++ selP cc r)
  have h5 := srp_ex_em i [] Nc (r.flatMap ic) [] (rv (uRow g)) [] []
    (E ++ selP cc r ++ (List.replicate g [zero]).flatten) L
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · rw [ptp_flat_rep1]; rfl
  · simp only [length_flatMap_ic, fpup_len_rv_uRow, List.length_cons, List.length_nil]
    omega

def ptp_rowZ (L : List SatSym) : Cmd :=
  .seq (copyVia 4 8 3) (.seq (copyVia 7 8 3) (.seq (ptp_un [zero]) (ptp_em L)))

theorem ptp_ex_rowZ (L : List SatSym) (i P : Str) (N g : ℕ) (E : List SatSym) :
    ExecLe (ptp_rowZ L) (srp_st (rv E) i [] (rv (uRow N)) P [] (rv (uRow g)) [] [])
      (.norm (srp_st (rv (E ++ zr (g + N) ++ L)) i [] (rv (uRow N)) P [] (rv (uRow g)) [] []))
      (16 * N + 16 * g + 2 * L.length + 11) := by
  have h1 := srp_ex_cp (rv E) i [] (rv (uRow N)) P [] (rv (uRow g)) [] [] (a := 4) (b := 8)
    (by decide) (by decide) (by decide)
  simp only [srp_u8, srp_st4, srp_st8, List.append_nil] at h1
  have h2 := srp_ex_cp (rv E) i [] (rv (uRow N)) P [] (rv (uRow g)) (rv (uRow N)) []
    (a := 7) (b := 8) (by decide) (by decide) (by decide)
  simp only [srp_u8, srp_st7, srp_st8, ← fpup_rv_uRow_add] at h2
  have h3 := ptp_ex_un [zero] i [] (rv (uRow N)) P [] (rv (uRow g)) [] (g + N) E
  have h4 := srp_ex_em i [] (rv (uRow N)) P [] (rv (uRow g)) [] []
    (E ++ (List.replicate (g + N) [zero]).flatten) L
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · rw [ptp_flat_rep1]; rfl
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]
    omega

/-! ## The gadget -/

def ptp_gad : Cmd :=
  .seq (ptp_rowS 0 [sep]) (.seq (ptp_rowS 0 [pos, sep]) (.seq (ptp_rowZ [pos, pos, sep])
  (.seq (ptp_rowS 1 [zero, zero, zero, sep]) (.seq (ptp_rowS 1 [zero, zero, zero, pos, sep])
  (.seq (ptp_rowZ [zero, zero, pos, pos, pos, sep])
  (.seq (ptp_rowS 2 [zero, zero, zero, zero, zero, zero, sep])
  (.seq (ptp_rowS 2 [zero, zero, zero, zero, zero, zero, pos, sep])
  (.seq (ptp_rowZ [zero, zero, pos, zero, zero, pos, pos, pos, sep])
  (.seq (pushList 7 (rv (uRow 9))) (drain 5))))))))))

/-- The printed gadget. -/
def ptp_gO (N g : ℕ) (r : List SatSym) : List SatSym :=
  selP 0 r ++ zr g ++ [sep] ++ (selP 0 r ++ zr g ++ [pos, sep]) ++ (zr (g + N) ++ [pos, pos, sep]) ++
  (selP 1 r ++ zr g ++ [zero, zero, zero, sep]) ++
  (selP 1 r ++ zr g ++ [zero, zero, zero, pos, sep]) ++
  (zr (g + N) ++ [zero, zero, pos, pos, pos, sep]) ++
  (selP 2 r ++ zr g ++ [zero, zero, zero, zero, zero, zero, sep]) ++
  (selP 2 r ++ zr g ++ [zero, zero, zero, zero, zero, zero, pos, sep]) ++
  (zr (g + N) ++ [zero, zero, pos, zero, zero, pos, pos, pos, sep])

theorem ptp_gO_eq (N i : ℕ) (r : List SatSym) :
    ptp_gO N (9 * i) r = (gad N i r).flatMap (· ++ [sep]) := by
  simp only [ptp_gO, gad, zr, List.flatMap_cons, List.flatMap_nil, List.replicate_add,
    Nat.add_comm (9 * i) N, List.append_assoc, List.append_nil]
  simp [List.replicate_succ]

theorem ptp_ex_gad (i : Str) (N g : ℕ) (r : List SatSym) (E : List SatSym) :
    ExecLe ptp_gad (srp_st (rv E) i [] (rv (uRow N)) (r.flatMap ic) [] (rv (uRow g)) [] [])
      (.norm (srp_st (rv (E ++ ptp_gO N g r)) i [] (rv (uRow N)) [] [] (rv (uRow (g + 9))) [] []))
      (400 * (r.length + N + g + 1)) := by
  set P := r.flatMap ic
  have q1 := ptp_ex_rowS 0 [sep] i (rv (uRow N)) r g E
  set E1 := E ++ selP 0 r ++ zr g ++ [sep]
  have q2 := ptp_ex_rowS 0 [pos, sep] i (rv (uRow N)) r g E1
  set E2 := E1 ++ selP 0 r ++ zr g ++ [pos, sep]
  have q3 := ptp_ex_rowZ [pos, pos, sep] i P N g E2
  set E3 := E2 ++ zr (g + N) ++ [pos, pos, sep]
  have q4 := ptp_ex_rowS 1 [zero, zero, zero, sep] i (rv (uRow N)) r g E3
  set E4 := E3 ++ selP 1 r ++ zr g ++ [zero, zero, zero, sep]
  have q5 := ptp_ex_rowS 1 [zero, zero, zero, pos, sep] i (rv (uRow N)) r g E4
  set E5 := E4 ++ selP 1 r ++ zr g ++ [zero, zero, zero, pos, sep]
  have q6 := ptp_ex_rowZ [zero, zero, pos, pos, pos, sep] i P N g E5
  set E6 := E5 ++ zr (g + N) ++ [zero, zero, pos, pos, pos, sep]
  have q7 := ptp_ex_rowS 2 [zero, zero, zero, zero, zero, zero, sep] i (rv (uRow N)) r g E6
  set E7 := E6 ++ selP 2 r ++ zr g ++ [zero, zero, zero, zero, zero, zero, sep]
  have q8 := ptp_ex_rowS 2 [zero, zero, zero, zero, zero, zero, pos, sep] i (rv (uRow N)) r g E7
  set E8 := E7 ++ selP 2 r ++ zr g ++ [zero, zero, zero, zero, zero, zero, pos, sep]
  have q9 := ptp_ex_rowZ [zero, zero, pos, zero, zero, pos, pos, pos, sep] i P N g E8
  set E9 := E8 ++ zr (g + N) ++ [zero, zero, pos, zero, zero, pos, pos, pos, sep]
  have e9 : E9 = E ++ ptp_gO N g r := by
    simp only [E9, E8, E7, E6, E5, E4, E3, E2, E1, ptp_gO, List.append_assoc]
  rw [e9] at q9
  have q10 := ExecLe.of (exec_pushList 7 (rv (uRow 9))
    (srp_st (rv (E ++ ptp_gO N g r)) i [] (rv (uRow N)) P [] (rv (uRow g)) [] []))
  simp only [srp_u7, srp_st7, ← fpup_rv_uRow_add] at q10
  have q11 := ExecLe.of (exec_drain 5 P
    (srp_st (rv (E ++ ptp_gO N g r)) i [] (rv (uRow N)) P [] (rv (uRow (9 + g))) [] []) rfl)
  simp only [srp_u5] at q11
  have hall := q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm (q8.seq_norm (q9.seq_norm (q10.seq_norm q11)))))))))
  refine hall.cast ?_ ?_
  · rw [Nat.add_comm g 9]
  · simp only [P, length_flatMap_ic, fpup_len_rv_uRow, List.length_cons, List.length_nil]
    omega

/-! ## The row loop -/

def ptp_rowB : Cmd := .seq ptp_rdR (.seq (move 2 5) ptp_gad)
def ptp_rowL : Cmd := .loop (tpp_pk 1 ptp_rowB)

/-- The printed gadgets of the rows `rs`, the first one with index `i`. -/
def ptp_G (N : ℕ) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | i, r :: rs => (gad N i r).flatMap (· ++ [sep]) ++ ptp_G N (i + 1) rs

theorem ptp_ex_rowB (N i : ℕ) (r : List SatSym) (rest : Str) (E : List SatSym) (hr : sep ∉ r) :
    ExecLe ptp_rowB (srp_st (rv E) ((r ++ [sep]).flatMap ic ++ rest) [] (rv (uRow N)) [] []
        (rv (uRow (9 * i))) [] [])
      (.norm (srp_st (rv (E ++ (gad N i r).flatMap (· ++ [sep]))) rest [] (rv (uRow N)) [] []
        (rv (uRow (9 * (i + 1)))) [] []))
      (5 * r.length + 4 + (4 * r.length + 2) + 400 * (r.length + N + 9 * i + 1)) := by
  have h1 := ptp_ex_rdR (rv E) (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [] r rest [] hr
  simp only [List.append_nil] at h1
  have h2 := ExecLe.of (exec_move (a := 2) (b := 5) (by decide) (rv r)
    (srp_st (rv E) rest (rv r) (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] []) rfl)
  simp only [srp_u2, srp_u5, srp_st5, List.append_nil] at h2
  have e : (rv r).reverse = r.flatMap ic := by simp [rv]
  rw [e] at h2
  have h3 := ptp_ex_gad rest N (9 * i) r E
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · rw [ptp_gO_eq, show 9 * i + 9 = 9 * (i + 1) by ring]
  · simp only [rv, List.length_reverse, length_flatMap_ic]; omega

theorem ptp_ex_rowL (N Z : ℕ) (hN : N ≤ Z) : ∀ (rs : List (List SatSym)) (i : ℕ) (E : List SatSym),
    (∀ r ∈ rs, sep ∉ r ∧ r.length ≤ Z) → i + rs.length ≤ Z →
    ExecLe ptp_rowL (srp_st (rv E) (fpup_code rs) [] (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [])
      (.norm (srp_st (rv (E ++ ptp_G N i rs)) [] [] (rv (uRow N)) [] []
        (rv (uRow (9 * (i + rs.length)))) [] []))
      ((rs.length + 1) * (5000 * Z + 500))
  | [], i, E, _, _ => by
    have h : ExecLe ptp_rowL
        (srp_st (rv E) (fpup_code []) [] (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [])
        (.norm (srp_st (rv E) (fpup_code []) [] (rv (uRow N)) [] [] (rv (uRow (9 * i))) [] [])) 2 :=
      ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))
    exact h.cast (by simp [ptp_G, fpup_code]) (by simp)
  | r :: rs, i, E, hr, hi => by
    have hr1 := hr r List.mem_cons_self
    obtain ⟨b, M', hbm⟩ : ∃ b M', fpup_code (r :: rs) = b :: M' := by
      rw [fpup_code_cons]
      rcases r with _ | ⟨s, r⟩
      · exact ⟨_, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have hB := ptp_ex_rowB N i r (fpup_code rs) E hr1.1
    rw [← fpup_code_cons] at hB
    have h1 := tpp_ex_pk _ (k := 1) hbm hB
    have ih := ptp_ex_rowL N Z hN rs (i + 1) (E ++ (gad N i r).flatMap (· ++ [sep]))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy)) (by simp at hi; omega)
    refine (ExecLe.loop_norm h1 ih).cast ?_ ?_
    · simp only [ptp_G, List.append_assoc, List.length_cons]
      congr 4
      ring
    · have := hr1.2
      simp only [List.length_cons] at hi ⊢
      nlinarith

end Pnp.Karp.PartTri
