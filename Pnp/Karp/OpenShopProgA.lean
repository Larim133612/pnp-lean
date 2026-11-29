import Pnp.Karp.OpenShop
import Pnp.Karp.JobSeqProg

/-!
# OPEN-SHOP SCHEDULING reduction program, part A: the triple pass

In the layout `jsp_st` of `Pnp/Karp/JobSeqProg.lean` (`0` the output, `3` the input rows,
`4` unused, `8` a row buffer, `9` a temporary), `osp_loop` scans the rows on stack `3`: every
symbol of a row `a` is printed and pushed onto the buffer; at the `sep` of `a` it prints `sep`,
the buffer (`copyVia 8 0 9`), `sep`, the buffer again (emptying it), `sep`.  So every row is
printed three times (`osp_trip`).
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Partition Pnp.Karp.JobSeq

/-- Every row three times. -/
def osp_trip (rows : List (List SatSym)) : List SatSym :=
  rows.flatMap fun a => a ++ sep :: a ++ sep :: a ++ [sep]

theorem osp_trip_eq (rows : List (List SatSym)) :
    osp_trip rows = (rows.flatMap fun a => [a, a, a]).flatMap (· ++ [sep]) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [osp_trip, List.cons_append, List.append_assoc] at ih
    simp only [osp_trip, List.flatMap_cons, List.cons_append, List.nil_append,
      List.append_assoc, ih]

/-- Print the buffer (and keep it). -/
theorem osp_ex_cpB {Q T : Str} (P E : List SatSym) :
    ExecLe (copyVia 8 0 9) (jsp_st (rv E) Q T (rv P)) (.norm (jsp_st (rv (E ++ P)) Q T (rv P)))
      (10 * P.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _ rfl)).cast ?_ ?_
  · rw [jsp_st_8, jsp_st_0, jsp_u0, rv_append]
  · simp only [jsp_st_8, rv, List.length_reverse, length_flatMap_ic]; omega

def osp_symB : SatSym → Cmd
  | sep => .seq (pp_emL [sep]) (.seq (copyVia 8 0 9) (.seq (pp_emL [sep])
      (.seq (.seq (move 8 9) (move 9 0)) (pp_emL [sep]))))
  | s => .seq (pp_emL [s]) (pushList 8 (rv [s]))

def osp_loop : Cmd := .loop (disp 3 osp_symB)

theorem osp_ex_sep (P E : List SatSym) (Q T : Str) :
    ExecLe (osp_symB sep) (jsp_st (rv E) Q T (rv P))
      (.norm (jsp_st (rv (E ++ sep :: P ++ sep :: P ++ [sep])) Q T []))
      (18 * P.length + 17) := by
  have q1 := jsp_ex_emL (Q := Q) (T := T) (B := rv P) [sep] E
  have q2 := osp_ex_cpB (Q := Q) (T := T) P (E ++ [sep])
  have q3 := jsp_ex_emL (Q := Q) (T := T) (B := rv P) [sep] (E ++ [sep] ++ P)
  have q4 := jsp_ex_prB (Q := Q) (T := T) P (E ++ [sep] ++ P ++ [sep])
  have q5 := jsp_ex_emL (Q := Q) (T := T) (B := []) [sep] (E ++ [sep] ++ P ++ [sep] ++ P)
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))).cast (by simp) ?_
  simp; omega

theorem osp_ex_row (T : Str) (Q' : Str) {res : Res} {T0 : ℕ} :
    ∀ (r P E : List SatSym), sep ∉ r →
    ExecLe osp_loop (jsp_st (rv (E ++ r ++ sep :: (P ++ r) ++ sep :: (P ++ r) ++ [sep])) Q' T [])
      res T0 →
    ExecLe osp_loop (jsp_st (rv E) (r.flatMap ic ++ false :: false :: Q') T (rv P)) res
      (30 * r.length + 18 * P.length + 19 + T0)
  | [], P, E, _, h => by
    have hb := ex_disp (k := 3) (f := osp_symB) (s := sep) (Q' := Q')
      (σ := jsp_st (rv E) (([] : List SatSym).flatMap ic ++ false :: false :: Q') T (rv P))
      rfl (by rw [jsp_u3]; exact osp_ex_sep P E Q' T)
    simp only [List.append_nil] at h
    refine (ExecLe.loop_norm hb h).cast rfl (by simp)
  | s :: r, P, E, hr, h => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    have ih := osp_ex_row T Q' r (P ++ [s]) (E ++ [s]) hr' (by simpa using h)
    have hb : osp_symB s = .seq (pp_emL [s]) (pushList 8 (rv [s])) := by
      cases s <;> simp_all [osp_symB]
    have q := (jsp_ex_emL (Q := r.flatMap ic ++ false :: false :: Q') (T := T) (B := rv P)
      [s] E).seq_norm (jsp_ex_push8 (R := rv (E ++ [s]))
        (Q := r.flatMap ic ++ false :: false :: Q') (T := T) s P)
    have hd := ex_disp (k := 3) (f := osp_symB) (s := s)
      (Q' := r.flatMap ic ++ false :: false :: Q')
      (σ := jsp_st (rv E) ((s :: r).flatMap ic ++ false :: false :: Q') T (rv P))
      (by simp) (by rw [jsp_u3, hb]; exact q)
    refine (ExecLe.loop_norm hd ih).cast rfl (by simp; omega)

/-- Cost of the triple pass. -/
def osp_Trows : List (List SatSym) → ℕ
  | [] => 2
  | r :: rows => 30 * r.length + 19 + osp_Trows rows

theorem osp_Trows_eq : ∀ rows : List (List SatSym),
    osp_Trows rows = 30 * (rows.map List.length).sum + 19 * rows.length + 2
  | [] => by simp [osp_Trows]
  | r :: rows => by simp only [osp_Trows, osp_Trows_eq rows, List.map_cons, List.sum_cons,
      List.length_cons]; ring

theorem osp_ex_rows (T : Str) : ∀ (rows : List (List SatSym)) (E : List SatSym),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe osp_loop (jsp_st (rv E) (enc rows) T [])
      (.norm (jsp_st (rv (E ++ osp_trip rows)) [] T [])) (osp_Trows rows)
  | [], E, _ => (ex_disp_nil rfl).cast (by simp [osp_trip, enc]) (by simp [osp_Trows])
  | r :: rows, E, hrows => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    have ih := osp_ex_rows T rows (E ++ r ++ sep :: ([] ++ r) ++ sep :: ([] ++ r) ++ [sep]) hrs
    have h := osp_ex_row T (enc rows) r [] E hr ih
    rw [enc_cons]
    refine h.cast (by simp [osp_trip]) (by simp [osp_Trows])

end Pnp.Karp.OpenShop
