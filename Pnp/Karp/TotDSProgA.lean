import Pnp.Karp.TotDS
import Pnp.Karp.BipDSProg

/-!
# The TOTAL DOMINATING SET reduction program (part A): header, tail and the closed form

* `tdp_hdL` reads the header row `kr` from `Q` and prints `zero ^ (2 |kr|) sep` (as
  `UFVS.ufp_hdL`, two symbols per entry);
* `tdp_tl` prints the `n` empty rows (`BipDS.bdp_rep [sep]`);
* `tdp_TDI_eq`: `TDI w` in printing order (the rows `u < n` are `BipDS.bdp_oRows`).
-/

namespace Pnp.Karp.TotDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.DomSet Pnp.Karp.BipDS

/-! ## The header -/

def tdp_hdB : Cmd :=
  .pop 3 .brk (.pop 3 (.halt false) (.seq (dp_em [sep]) .brk) (dp_em [zero, zero]))
    (.pop 3 (.halt false) (dp_em [zero, zero]) (dp_em [zero, zero]))

/-- Print `zero ^ (2 |kr|) sep` for the first row `kr` of `Q`. -/
def tdp_hdL : Cmd := .loop tdp_hdB

theorem tdp_ex_hdL : ∀ (kr rest : List SatSym) (s : hv_HS) (E : List SatSym), sep ∉ kr →
    s.Q = (kr ++ sep :: rest).flatMap ic → s.R = rv E →
    ExecLe tdp_hdL s.st
      (.norm {s with Q := rest.flatMap ic,
                     R := rv (E ++ (List.replicate (2 * kr.length) zero ++ [sep]))}.st)
      (7 * kr.length + 6)
  | [], rest, s, E, _, hQ, hR => by
    have h1 := (dp_ex_em [sep] E {s with Q := rest.flatMap ic} hR).seq_norm
      (ExecLe.brk _)
    have hb : ExecLe tdp_hdB s.st
        (.brk {s with Q := rest.flatMap ic, R := rv (E ++ [sep])}.st) 6 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest.flatMap ic)
        (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := rest.flatMap ic) (by simp) ?_)
      simp only [Bool.false_eq_true, if_false, hv_u3]
      exact h1.cast (by simp) (by simp)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | x :: kr, rest, s, E, hk, hQ, hR => by
    have hx : x ≠ sep := fun e => hk (e ▸ List.mem_cons_self ..)
    have hk' : sep ∉ kr := fun e => hk (List.mem_cons_of_mem _ e)
    have h1 := dp_ex_em [zero, zero] E {s with Q := (kr ++ sep :: rest).flatMap ic} hR
    have ih := tdp_ex_hdL kr rest
      {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero, zero])}
      (E ++ [zero, zero]) hk' rfl rfl
    have hb : ExecLe tdp_hdB s.st
        (.norm {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero, zero])}.st)
        7 := by
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [show 2 * (kr.length + 1) = 2 * kr.length + 1 + 1 by omega, List.replicate_succ,
      List.append_assoc]

/-! ## The tail -/

def tdp_tl : Cmd := .seq (copyVia 4 8 10) (bdp_rep [sep])

theorem tdp_ex_tl (n : ℕ) (s : hv_HS) (E : List SatSym) (hN : s.N = List.replicate n true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe tdp_tl s.st
      (.norm {s with R := rv (E ++ (List.replicate n [sep]).flatten)}.st) (30 * n + 30) := by
  have h1 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st4, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := bdp_ex_rep [sep] n {s with Z := s.N} E hN hR
  refine (h1.seq_norm h2).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp only [hN, List.length_replicate, List.length_singleton]; omega

/-! ## The closed form -/

/-- The printed word for `kr :: rows`. -/
def tdp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (List.replicate (2 * kr.length) zero ++ [sep]) ++
    (bdp_oRows rows 0 rows.length ++ (List.replicate rows.length [sep]).flatten)

/-- **The instance in printing order.** -/
theorem tdp_TDI_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) : TDI w = tdp_out kr rows := by
  unfold TDI
  rw [h]
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map, bdp_flatMap_rep,
    tdp_out, bdp_oRows, List.nil_append]
  have e : (List.range rows.length).flatMap (fun u => bdRow rows u ++ [sep]) =
      (List.range' 0 rows.length).flatMap (bdp_oRow rows) := by
    rw [List.range_eq_range']
    refine List.flatMap_congr fun u _ => ?_
    rw [bdp_bdRow, bdp_oRow]
  rw [e]

end Pnp.Karp.TotDS
