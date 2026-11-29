import Pnp.Karp.POKnap
import Pnp.Karp.UFVSProgD

/-!
# PARTIALLY ORDERED KNAPSACK, the reduction program (part A): the first rows

Layout `hv_HS` (`Pnp/Karp/HamVer.lean`), as in the UNDIRECTED FVS program
(`Pnp/Karp/UFVSProg*.lean`); stack `1` holds `enc (kr :: rows)`.
* `pkp_hdL` reads `kr` from `Q`, prints `zero ^ |kr| sep` and counts `J = |kr|` into `P`;
* `pkp_triL` prints `zero ^ (J (J + 1) / 2)` (`Σ_{m < J} (m + 1)`, the counter `F` grows);
* `pkp_vL` prints the `n` vertex items `zero sep zero sep sep`.
-/

namespace Pnp.Karp.POKnap

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The header, counting `J` -/

theorem pkp_rep_cons {α : Type} (a : α) (l : List α) : ∀ k : ℕ,
    List.replicate k a ++ a :: l = a :: (List.replicate k a ++ l)
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, List.cons_append, pkp_rep_cons a l k]

def pkp_zp : Cmd := .seq (dp_em [zero]) (.push 2 true)

def pkp_hdB : Cmd :=
  .pop 3 .brk (.pop 3 (.halt false) (.seq (dp_em [sep]) .brk) pkp_zp)
    (.pop 3 (.halt false) pkp_zp pkp_zp)

/-- Print `zero ^ |kr| sep` for the first row `kr` of `Q`, count `|kr|` into `P`. -/
def pkp_hdL : Cmd := .loop pkp_hdB

theorem pkp_ex_zp (s : hv_HS) (E : List SatSym) (hR : s.R = rv E) :
    ExecLe pkp_zp s.st (.norm {s with R := rv (E ++ [zero]), P := true :: s.P}.st) 4 := by
  have h1 := dp_ex_em [zero] E s hR
  have h2 := ExecLe.push 2 true {s with R := rv (E ++ [zero])}.st
  rw [hv_u2] at h2
  exact (h1.seq_norm h2).cast (by simp) (by simp)

theorem pkp_ex_hdL_nil (s : hv_HS) (hQ : s.Q = []) : ExecLe pkp_hdL s.st (.norm s.st) 2 :=
  (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hQ) (ExecLe.brk _))).cast rfl le_rfl

theorem pkp_ex_hdL : ∀ (kr rest : List SatSym) (s : hv_HS) (E : List SatSym), sep ∉ kr →
    s.Q = (kr ++ sep :: rest).flatMap ic → s.R = rv E →
    ExecLe pkp_hdL s.st
      (.norm {s with Q := rest.flatMap ic, P := List.replicate kr.length true ++ s.P,
                     R := rv (E ++ (List.replicate kr.length zero ++ [sep]))}.st)
      (7 * kr.length + 6)
  | [], rest, s, E, _, hQ, hR => by
    have h1 := (dp_ex_em [sep] E {s with Q := rest.flatMap ic} hR).seq_norm
      (ExecLe.brk _)
    have hb : ExecLe pkp_hdB s.st
        (.brk {s with Q := rest.flatMap ic, R := rv (E ++ [sep])}.st) 6 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest.flatMap ic)
        (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := rest.flatMap ic) (by simp) ?_)
      simp only [Bool.false_eq_true, if_false, hv_u3]
      exact h1.cast (by simp) (by simp)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | x :: kr, rest, s, E, hk, hQ, hR => by
    have hx : x ≠ sep := fun e => hk (e ▸ List.mem_cons_self ..)
    have hk' : sep ∉ kr := fun e => hk (List.mem_cons_of_mem _ e)
    have h1 := pkp_ex_zp {s with Q := (kr ++ sep :: rest).flatMap ic} E hR
    have ih := pkp_ex_hdL kr rest
      {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero]), P := true :: s.P}
      (E ++ [zero]) hk' rfl rfl
    have hb : ExecLe pkp_hdB s.st
        (.norm {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero]),
                       P := true :: s.P}.st) 6 := by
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
    simp [List.replicate_succ, List.append_assoc, pkp_rep_cons]

/-! ## The row `zero ^ (J (J + 1) / 2)` -/

/-- Print `zero ^ |Z|`, emptying `Z`. -/
def pkp_zL : Cmd := .loop (.pop 8 .brk (dp_em [zero]) (dp_em [zero]))

theorem pkp_ex_zL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.Z = List.replicate k true →
    s.R = rv E →
    ExecLe pkp_zL s.st (.norm {s with Z := [], R := rv (E ++ List.replicate k zero)}.st)
      (5 * k + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hZ, hR => by
    have h1 := dp_ex_em [zero] E {s with Z := List.replicate k true} hR
    have hb : ExecLe (.pop 8 .brk (dp_em [zero]) (dp_em [zero])) s.st
        (.norm {s with Z := List.replicate k true, R := rv (E ++ [zero])}.st) 4 :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp)
    have ih := pkp_ex_zL k {s with Z := List.replicate k true, R := rv (E ++ [zero])}
      (E ++ [zero]) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp [List.replicate_succ, List.append_assoc]

def pkp_triB : Cmd := .seq (.push 13 true) (.seq (copyVia 13 8 10) pkp_zL)

def pkp_triL : Cmd := .loop (.pop 2 .brk pkp_triB pkp_triB)

/-- `t (t + 1) / 2`. -/
def pkp_tr (t : ℕ) : ℕ := t * (t + 1) / 2

theorem pkp_tr_succ (t : ℕ) : pkp_tr (t + 1) = pkp_tr t + (t + 1) := by
  unfold pkp_tr
  rw [show (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]

theorem pkp_tr_mono (a b : ℕ) (h : a ≤ b) : pkp_tr a ≤ pkp_tr b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem pkp_ex_triL : ∀ (k m : ℕ) (s : hv_HS) (E : List SatSym), s.P = List.replicate k true →
    s.F = List.replicate m true → s.Z = [] → s.T = [] → s.R = rv E →
    ExecLe pkp_triL s.st
      (.norm {s with P := [], F := List.replicate (m + k) true,
                     R := rv (E ++ List.replicate (pkp_tr (m + k) - pkp_tr m) zero)}.st)
      (k * (10 * (m + k) + 20) + 2)
  | 0, m, s, E, hP, hF, _, _, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hP) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, m, s, E, hP, hF, hZ, hT, hR => by
    set s1 : hv_HS := {s with P := List.replicate k true, F := List.replicate (m + 1) true}
    have h1 := ExecLe.push 13 true {s with P := List.replicate k true}.st
    rw [hv_u13] at h1
    have h2 := hv_ex_copy (a := 13) (b := 8) (by decide) (by decide) (by decide) s1.st
      (by simpa [s1] using hT)
    simp only [hv_st13, hv_st8, hv_u8] at h2
    have h3 := pkp_ex_zL (m + 1) {s1 with Z := s1.F ++ s1.Z} E (by simp [s1, hZ]) (by simpa [s1])
    have hb : ExecLe (.pop 2 .brk pkp_triB pkp_triB) s.st
        (.norm {s1 with R := rv (E ++ List.replicate (m + 1) zero)}.st)
        (10 * (m + 1) + 9) := by
      refine (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hP, List.replicate_succ]) ?_).cast rfl le_rfl
      rw [hv_u2]
      have h1' : ExecLe (.push 13 true) {s with P := List.replicate k true}.st (.norm s1.st) 1 :=
        h1.cast (by simp [s1, hF, List.replicate_succ]) le_rfl
      refine (h1'.seq_norm (h2.seq_norm h3)).cast ?_ ?_
      · congr 1; cases s; simp_all [s1, List.replicate_succ]
      · simp [s1]; omega
    have ih := pkp_ex_triL k (m + 1) {s1 with R := rv (E ++ List.replicate (m + 1) zero)}
      (E ++ List.replicate (m + 1) zero) rfl rfl hZ hT rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · have e1 := pkp_tr_succ m
      have e2 := pkp_tr_mono (m + 1) (m + 1 + k) (by omega)
      have e3 : m + 1 + (pkp_tr (m + 1 + k) - pkp_tr (m + 1)) =
          pkp_tr (m + (k + 1)) - pkp_tr m := by
        rw [show m + (k + 1) = m + 1 + k by omega]; omega
      congr 1
      simp only [s1, List.append_assoc, ← List.replicate_add]
      rw [e3, show m + 1 + k = m + (k + 1) by omega]
    · rw [show m + 1 + k = m + (k + 1) by omega,
        show (k + 1) * (10 * (m + (k + 1)) + 20) = k * (10 * (m + (k + 1)) + 20) +
          (10 * (m + (k + 1)) + 20) by ring]
      omega

/-! ## The vertex items -/

/-- The three rows `[zero]`, `[zero]`, `[]` of a vertex item. -/
def pkp_vtx : List SatSym := [zero, sep, zero, sep, sep]

def pkp_vL : Cmd := .loop (.pop 5 .brk (dp_em pkp_vtx) (dp_em pkp_vtx))

theorem pkp_ex_vL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.I = List.replicate k true →
    s.R = rv E →
    ExecLe pkp_vL s.st
      (.norm {s with I := [], R := rv (E ++ (List.replicate k pkp_vtx).flatten)}.st)
      (13 * k + 2)
  | 0, s, E, hI, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hI, hR => by
    have h1 := dp_ex_em pkp_vtx E {s with I := List.replicate k true} hR
    have hb : ExecLe (.pop 5 .brk (dp_em pkp_vtx) (dp_em pkp_vtx)) s.st
        (.norm {s with I := List.replicate k true, R := rv (E ++ pkp_vtx)}.st) 12 :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp [pkp_vtx])
    have ih := pkp_ex_vL k {s with I := List.replicate k true, R := rv (E ++ pkp_vtx)}
      (E ++ pkp_vtx) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp [List.replicate_succ, List.append_assoc]

end Pnp.Karp.POKnap
