import Pnp.Karp.BalBipProgA
import Pnp.Karp.MinCutBProgA

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH program, part 2: the output rows

Layout `st2` of `Pnp/Karp/CliqueGen.lean`; stack `3` holds the code of the matrix rows
`rows.flatMap (· ++ [sep])`, stack `4` the stream being read.  Registers (`bpv`): `7` = `Q`,
`9` = number of output rows still to print, `10` = the left vertex `u`, and for the stream:
`12` = `a` (leading masked columns), `13` = `b` (countdown to column `u`), `14` = `d`
(countdown to row `u`), `15` = `f` (row flag), `16` = `i` (row index), `17` = `g` (column flag).

* `bcp_ex_scan`: one input row, printing `bcp_scan a b f r`;
* `bcp_ex_rowB`, `bcp_ex_rows`: all input rows, printing `bcp_out u i rs`;
* `bcp_ex_outRow`, `bcp_ex_outRows`: the output rows `bcp_out u 0 rows ++ pos^Q ++ [sep]`.
-/

namespace Pnp.Karp.BalBip

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso Pnp.Karp.MinCutB

/-! ## Registers -/

/-- The register map of the output phase: `7` = `q`, `9` = rows left, `10` = `u`, `12` = `a`,
`13` = `b`, `14` = `d`, `15` = `f`, `16` = `i`, `17` = `g`; all other registers are empty. -/
def bpv (q m u a b d f i g : ℕ) : ℕ → ℕ := fun j =>
  if j = 7 then q else if j = 9 then m else if j = 10 then u else if j = 12 then a else if j = 13 then b else if j = 14 then d else if j = 15 then f else if j = 16 then i else if j = 17 then g else 0

section Regs
variable {q m u a b d f i g : ℕ}
@[simp] theorem bpv_7 : bpv q m u a b d f i g 7 = q := rfl
@[simp] theorem bpv_9 : bpv q m u a b d f i g 9 = m := rfl
@[simp] theorem bpv_10 : bpv q m u a b d f i g 10 = u := rfl
@[simp] theorem bpv_12 : bpv q m u a b d f i g 12 = a := rfl
@[simp] theorem bpv_13 : bpv q m u a b d f i g 13 = b := rfl
@[simp] theorem bpv_14 : bpv q m u a b d f i g 14 = d := rfl
@[simp] theorem bpv_15 : bpv q m u a b d f i g 15 = f := rfl
@[simp] theorem bpv_16 : bpv q m u a b d f i g 16 = i := rfl
@[simp] theorem bpv_17 : bpv q m u a b d f i g 17 = g := rfl
@[simp] theorem bpv_5 : bpv q m u a b d f i g 5 = 0 := rfl
@[simp] theorem bpv_6 : bpv q m u a b d f i g 6 = 0 := rfl
@[simp] theorem bpv_8 : bpv q m u a b d f i g 8 = 0 := rfl
@[simp] theorem bpv_11 : bpv q m u a b d f i g 11 = 0 := rfl
@[simp] theorem bpv_18 : bpv q m u a b d f i g 18 = 0 := rfl
@[simp] theorem bpv_u7 (x : ℕ) : update (bpv q m u a b d f i g) 7 x = bpv x m u a b d f i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u9 (x : ℕ) : update (bpv q m u a b d f i g) 9 x = bpv q x u a b d f i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u10 (x : ℕ) : update (bpv q m u a b d f i g) 10 x = bpv q m x a b d f i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u12 (x : ℕ) : update (bpv q m u a b d f i g) 12 x = bpv q m u x b d f i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u13 (x : ℕ) : update (bpv q m u a b d f i g) 13 x = bpv q m u a x d f i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u14 (x : ℕ) : update (bpv q m u a b d f i g) 14 x = bpv q m u a b x f i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u15 (x : ℕ) : update (bpv q m u a b d f i g) 15 x = bpv q m u a b d x i g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u16 (x : ℕ) : update (bpv q m u a b d f i g) 16 x = bpv q m u a b d f x g := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem bpv_u17 (x : ℕ) : update (bpv q m u a b d f i g) 17 x = bpv q m u a b d f i x := by
  funext j; simp only [bpv, update_apply]; split_ifs <;> simp_all
end Regs

/-! ## Register pops -/

section Pops
variable {W O Q o : Str}

theorem bcp_pop_nil {r : ℕ} (hr : 5 ≤ r) {cn cf ct : Cmd} {v : ℕ → ℕ} {res : Res} {T : ℕ}
    (h0 : v r = 0) (h : ExecLe cn (st2 W O Q o v) res T) :
    ExecLe (.pop r cn cf ct) (st2 W O Q o v) res (T + 1) :=
  ExecLe.pop_nil (by rw [st2_reg hr, h0]; rfl) h

theorem bcp_pop_cons {r : ℕ} (hr : 5 ≤ r) {cn cf ct : Cmd} {v : ℕ → ℕ} {res : Res} {T x : ℕ}
    (h0 : v r = x + 1) (h : ExecLe ct (st2 W O Q o (update v r x)) res T) :
    ExecLe (.pop r cn cf ct) (st2 W O Q o v) res (T + 1) := by
  refine ExecLe.pop_cons (b := true) (s := List.replicate x true)
    (by rw [st2_reg hr, h0]; rfl) ?_
  simp only [if_true]
  rw [upd2_reg hr]; exact h

end Pops

/-! ## One entry -/

/-- Print the entry: `zero` if `a > 0`, the row flag `15` or the column flag `17` is set. -/
def bcp_ent (s : SatSym) : Cmd :=
  .pop 12 (.pop 15 (.pop 17 (emL [bcp_sv s]) (emL [zero]) (emL [zero])) (emL [zero])
    (.seq (.push 15 true) (emL [zero]))) (emL [zero]) (emL [zero])

theorem bcp_ex_ent {W O Q : Str} (s : SatSym) (E : List SatSym) (q m u a b d f i g : ℕ)
    (hf : f ≤ 1) (hg : g ≤ 1) : ∃ g', g' ≤ 1 ∧ ExecLe (bcp_ent s)
      (st2 W O Q (rv E) (bpv q m u a b d f i g))
      (.norm (st2 W O Q (rv (E ++ [if 0 < a ∨ f = 1 ∨ g = 1 then zero else bcp_sv s]))
        (bpv q m u (a - 1) b d f i g'))) 8 := by
  rcases a with _ | a
  · rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
    · rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
      · refine ⟨0, le_refl _ |>.trans (by norm_num), ?_⟩
        refine (bcp_pop_nil (by norm_num) (by simp) (bcp_pop_nil (by norm_num) (by simp)
          (bcp_pop_nil (by norm_num) (by simp) (ex_emL [bcp_sv s] E _)))).cast ?_ (by simp)
        simp
      · refine ⟨0, by norm_num, ?_⟩
        refine (bcp_pop_nil (by norm_num) (by simp) (bcp_pop_nil (by norm_num) (by simp)
          (bcp_pop_cons (x := 0) (by norm_num) (by simp)
            (ex_emL [zero] E _)))).cast ?_ (by simp)
        simp
    · refine ⟨g, hg, ?_⟩
      refine (bcp_pop_nil (by norm_num) (by simp) (bcp_pop_cons (x := 0) (by norm_num) (by simp)
          ((ex_push_reg (by norm_num) _ _).seq_norm (ex_emL [zero] E _)))).cast ?_ (by simp)
      simp
  · refine ⟨g, hg, ?_⟩
    refine (bcp_pop_cons (x := a) (by norm_num) (by simp) (ex_emL [zero] E _)).cast ?_ (by simp)
    simp

/-! ## One input row -/

def bcp_scB : SatSym → Cmd
  | sep => .brk
  | zero => .seq (adv 13 17) (.seq (bcp_ent zero) (drain 17))
  | pos => .seq (adv 13 17) (.seq (bcp_ent pos) (drain 17))
  | neg => .seq (adv 13 17) (.seq (bcp_ent neg) (drain 17))

def bcp_scanL : Cmd := .loop (disp 4 bcp_scB)

theorem bcp_ex_step {W O Q : Str} (s : SatSym) (hs : s ≠ sep) (E : List SatSym)
    (q m u a b d f i : ℕ) (hf : f ≤ 1) :
    ExecLe (bcp_scB s) (st2 W O Q (rv E) (bpv q m u a b d f i 0))
      (.norm (st2 W O Q (rv (E ++ [if 0 < a ∨ f = 1 ∨ b = 1 then zero else bcp_sv s]))
        (bpv q m u (a - 1) (b - 1) d f i 0))) 26 := by
  have e : bcp_scB s = .seq (adv 13 17) (.seq (bcp_ent s) (drain 17)) := by
    cases s <;> simp_all [bcp_scB]
  rw [e]
  have h1 := ex_adv (C := 13) (F := 17) (by norm_num) (by norm_num)
    (by decide) W O Q (rv E) (bpv q m u a b d f i 0) (by simp)
  simp only [bpv_13, bpv_u17, bpv_u13] at h1
  obtain ⟨g', hg', h2⟩ := bcp_ex_ent (W := W) (O := O) (Q := Q) s E q m u a (b - 1) d f i
    (if b = 1 then 1 else 0) hf (by split_ifs <;> norm_num)
  have h3 := ex_drain_reg (W := W) (O := O) (Q := Q) (r := 17) (by norm_num)
    (rv (E ++ [if 0 < a ∨ f = 1 ∨ (if b = 1 then (1 : ℕ) else 0) = 1 then zero else bcp_sv s]))
    (bpv q m u (a - 1) (b - 1) d f i g')
  simp only [bpv_u17, bpv_17] at h3
  have hb1 : ((if b = 1 then (1 : ℕ) else 0) = 1) ↔ b = 1 := by split_ifs <;> simp_all
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  simp only [hb1]

theorem bcp_ex_scan {W O : Str} (rest : List SatSym) (q m u d f i : ℕ) (hf : f ≤ 1) :
    ∀ (r E : List SatSym) (a b : ℕ), sep ∉ r →
    ExecLe bcp_scanL (st2 W O ((r ++ sep :: rest).flatMap ic) (rv E) (bpv q m u a b d f i 0))
      (.norm (st2 W O (rest.flatMap ic) (rv (E ++ bcp_scan a b (decide (f = 1)) r))
        (bpv q m u (a - r.length) (b - r.length) d f i 0))) (30 * r.length + 3)
  | [], E, a, b, _ => by
    have := ex_disp (k := 4) (f := bcp_scB) (s := sep) (Q' := rest.flatMap ic)
      (σ := st2 W O (([] ++ sep :: rest).flatMap ic) (rv E) (bpv q m u a b d f i 0)) (by simp)
      (by rw [upd2_4]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast (by simp [bcp_scan]) (by omega)
  | s :: r, E, a, b, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => h (List.mem_cons_of_mem _ e)
    have hb := ex_disp (k := 4) (f := bcp_scB) (s := s) (Q' := (r ++ sep :: rest).flatMap ic)
      (σ := st2 W O ((s :: r ++ sep :: rest).flatMap ic) (rv E) (bpv q m u a b d f i 0))
      (by simp) (by rw [upd2_4]; exact bcp_ex_step s hs E q m u a b d f i hf)
    have ih := bcp_ex_scan (W := W) (O := O) rest q m u d f i hf r
      (E ++ [if 0 < a ∨ f = 1 ∨ b = 1 then zero else bcp_sv s]) (a - 1) (b - 1) hr
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [bcp_scan, List.append_assoc, List.singleton_append, List.length_cons,
      decide_eq_true_eq, Nat.sub_sub, Nat.add_comm 1]

/-! ## The input rows -/

def bcp_rowB : Cmd :=
  .seq (copyVia 16 12 11) (.seq (.push 12 true) (.seq (copyVia 10 13 11) (.seq (.push 13 true)
    (.seq (adv 14 15) (.seq bcp_scanL (.seq (drain 12) (.seq (drain 13) (.seq (drain 15)
      (.push 16 true)))))))))

theorem bcp_ex_rowB {W O : Str} (r rest E : List SatSym) (hr : sep ∉ r) (q m u d i : ℕ) :
    ExecLe bcp_rowB (st2 W O ((r ++ sep :: rest).flatMap ic) (rv E) (bpv q m u 0 0 d 0 i 0))
      (.norm (st2 W O (rest.flatMap ic) (rv (E ++ bcp_scan (i + 1) (u + 1) (decide (d = 1)) r))
        (bpv q m u 0 0 (d - 1) 0 (i + 1) 0))) (7 * i + 7 * u + 30 * r.length + 40) := by
  set Qs := (r ++ sep :: rest).flatMap ic
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Qs) (a := 16) (b := 12) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) (bpv q m u 0 0 d 0 i 0) rfl
  simp only [bpv_12, bpv_16, bpv_u12, Nat.zero_add] at q1
  have q2 := ex_push_reg (W := W) (O := O) (Q := Qs) (r := 12) (by norm_num) (rv E)
    (bpv q m u i 0 d 0 i 0)
  simp only [bpv_12, bpv_u12] at q2
  have q3 := ex_copy_reg (W := W) (O := O) (Q := Qs) (a := 10) (b := 13) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) (bpv q m u (i + 1) 0 d 0 i 0) rfl
  simp only [bpv_13, bpv_10, bpv_u13, Nat.zero_add] at q3
  have q4 := ex_push_reg (W := W) (O := O) (Q := Qs) (r := 13) (by norm_num) (rv E)
    (bpv q m u (i + 1) u d 0 i 0)
  simp only [bpv_13, bpv_u13] at q4
  have q5 := ex_adv (C := 14) (F := 15) (by norm_num) (by norm_num)
    (by decide) W O Qs (rv E) (bpv q m u (i + 1) (u + 1) d 0 i 0) (by simp)
  simp only [bpv_14, bpv_u15, bpv_u14] at q5
  have hf : (if d = 1 then 1 else 0) ≤ 1 := by split_ifs <;> norm_num
  have q6 := bcp_ex_scan (W := W) (O := O) rest q m u (d - 1) (if d = 1 then 1 else 0) i hf r E
    (i + 1) (u + 1) hr
  have q7 := ex_drain_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 12) (by norm_num)
    (rv (E ++ bcp_scan (i + 1) (u + 1) (decide ((if d = 1 then 1 else 0) = 1)) r))
    (bpv q m u (i + 1 - r.length) (u + 1 - r.length) (d - 1) (if d = 1 then 1 else 0) i 0)
  simp only [bpv_12, bpv_u12] at q7
  have q8 := ex_drain_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 13) (by norm_num)
    (rv (E ++ bcp_scan (i + 1) (u + 1) (decide ((if d = 1 then 1 else 0) = 1)) r))
    (bpv q m u 0 (u + 1 - r.length) (d - 1) (if d = 1 then 1 else 0) i 0)
  simp only [bpv_13, bpv_u13] at q8
  have q9 := ex_drain_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 15) (by norm_num)
    (rv (E ++ bcp_scan (i + 1) (u + 1) (decide ((if d = 1 then 1 else 0) = 1)) r))
    (bpv q m u 0 0 (d - 1) (if d = 1 then 1 else 0) i 0)
  simp only [bpv_15, bpv_u15] at q9
  have q10 := ex_push_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 16) (by norm_num)
    (rv (E ++ bcp_scan (i + 1) (u + 1) (decide ((if d = 1 then 1 else 0) = 1)) r))
    (bpv q m u 0 0 (d - 1) 0 i 0)
  simp only [bpv_16, bpv_u16] at q10
  have hdec : decide ((if d = 1 then 1 else 0) = 1) = decide (d = 1) := by
    split_ifs <;> simp_all
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm (q8.seq_norm (q9.seq_norm q10))))))))).cast ?_ ?_
  · rw [hdec]
  · have : (if d = 1 then 1 else 0) ≤ 1 := hf
    omega

def bcp_rows : Cmd :=
  .loop (.pop 4 .brk (.seq (.push 4 false) bcp_rowB) (.seq (.push 4 true) bcp_rowB))

theorem bcp_ex_rows {W O : Str} (q m u Mb : ℕ) : ∀ (rs : List (List SatSym)) (E : List SatSym)
    (i : ℕ), (∀ r ∈ rs, sep ∉ r) → i + rs.length ≤ Mb →
    ExecLe bcp_rows (st2 W O ((rs.flatMap (· ++ [sep])).flatMap ic) (rv E)
        (bpv q m u 0 0 (u + 1 - i) 0 i 0))
      (.norm (st2 W O [] (rv (E ++ bcp_out u i rs))
        (bpv q m u 0 0 (u + 1 - (i + rs.length)) 0 (i + rs.length) 0)))
      (rs.length * (7 * Mb + 7 * u + 42) + 30 * (rs.flatMap (· ++ [sep])).length + 2)
  | [], E, i, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast (by simp [bcp_out]) (by simp)
  | r :: rs, E, i, hs, hM => by
    have hr : sep ∉ r := hs r (by simp)
    have hQe : ((r :: rs).flatMap (· ++ [sep])).flatMap ic =
        (r ++ sep :: rs.flatMap (· ++ [sep])).flatMap ic := by simp
    obtain ⟨b, Q', hb⟩ : ∃ b Q', ((r :: rs).flatMap (· ++ [sep])).flatMap ic = b :: Q' := by
      rw [hQe]
      rcases r with _ | ⟨s, r⟩
      · exact ⟨false, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have m1 := bcp_ex_rowB (W := W) (O := O) r (rs.flatMap (· ++ [sep])) E hr q m u (u + 1 - i) i
    rw [← hQe] at m1
    have q0 : ExecLe (.push 4 b) (update (st2 W O (((r :: rs).flatMap (· ++ [sep])).flatMap ic)
        (rv E) (bpv q m u 0 0 (u + 1 - i) 0 i 0)) 4 Q')
        (.norm (st2 W O (((r :: rs).flatMap (· ++ [sep])).flatMap ic) (rv E)
          (bpv q m u 0 0 (u + 1 - i) 0 i 0))) 1 :=
      (ExecLe.push 4 b _).cast (by rw [update_self, update_idem, ← hb, upd2_4]) le_rfl
    have hbody := q0.seq_norm (d := bcp_rowB) m1
    have hpop := ExecLe.pop_cons (cn := .brk) (cf := .seq (.push 4 false) bcp_rowB)
      (ct := .seq (.push 4 true) bcp_rowB) (b := b) (s := Q')
      (σ := st2 W O (((r :: rs).flatMap (· ++ [sep])).flatMap ic) (rv E)
        (bpv q m u 0 0 (u + 1 - i) 0 i 0)) (by rw [st2_4]; exact hb)
      (by cases b <;> exact hbody)
    have ih := bcp_ex_rows (W := W) (O := O) q m u Mb rs
      (E ++ bcp_scan (i + 1) (u + 1) (decide (u + 1 - i = 1)) r) (i + 1)
      (fun r' h => hs r' (by simp [h])) (by simp only [List.length_cons] at hM; omega)
    rw [show u + 1 - i - 1 = u + 1 - (i + 1) by omega] at hpop
    refine (ExecLe.loop_norm hpop ih).cast ?_ ?_
    · simp only [bcp_out, List.append_assoc, List.length_cons]
      rw [show i + 1 + rs.length = i + (rs.length + 1) by omega,
        decide_eq_decide.2 (show u + 1 - i = 1 ↔ i = u by omega)]
    · simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.succ_mul] at hM ⊢
      omega

/-! ## The output rows -/

theorem bcp_ex_copy34 {W O o : Str} (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (copyVia 3 4 11) (st2 W O [] o v) (.norm (st2 W O O o v)) (5 * O.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _
    (by rw [st2_reg (by norm_num), hv]; rfl))).cast ?_ (by simp)
  rw [st2_3, st2_4, List.append_nil, upd2_4]

def bcp_outRow : Cmd :=
  .seq (copyVia 3 4 11) (.seq (copyVia 10 14 11) (.seq (.push 14 true) (.seq bcp_rows
    (.seq (drain 14) (.seq (drain 16) (.seq (mb_line 7 18 pos) (.push 10 true)))))))

/-- The cost bound of one output row. -/
def bcp_TR (n S u q : ℕ) : ℕ := n * (7 * n + 7 * u + 42) + 40 * S + 7 * u + 2 * n + 9 * q + 40

theorem bcp_ex_outRow {W : Str} (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r)
    (E : List SatSym) (q m u : ℕ) :
    ExecLe bcp_outRow (st2 W (((rows.flatMap (· ++ [sep])).flatMap ic)) [] (rv E)
        (bpv q m u 0 0 0 0 0 0))
      (.norm (st2 W (((rows.flatMap (· ++ [sep])).flatMap ic)) []
        (rv (E ++ (bcp_out u 0 rows ++ List.replicate q pos ++ [sep])))
        (bpv q m (u + 1) 0 0 0 0 0 0)))
      (bcp_TR rows.length (rows.flatMap (· ++ [sep])).length u q) := by
  set O := (rows.flatMap (· ++ [sep])).flatMap ic
  have q1 := bcp_ex_copy34 (W := W) (O := O) (o := rv E) (bpv q m u 0 0 0 0 0 0) rfl
  have q2 := ex_copy_reg (W := W) (O := O) (Q := O) (a := 10) (b := 14) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) (bpv q m u 0 0 0 0 0 0) rfl
  simp only [bpv_14, bpv_10, bpv_u14, Nat.zero_add] at q2
  have q3 := ex_push_reg (W := W) (O := O) (Q := O) (r := 14) (by norm_num) (rv E)
    (bpv q m u 0 0 u 0 0 0)
  simp only [bpv_14, bpv_u14] at q3
  have q4 := bcp_ex_rows (W := W) (O := O) q m u rows.length rows E 0 hs (by omega)
  simp only [Nat.sub_zero, Nat.zero_add] at q4
  have q5 := ex_drain_reg (W := W) (O := O) (Q := []) (r := 14) (by norm_num)
    (rv (E ++ bcp_out u 0 rows)) (bpv q m u 0 0 (u + 1 - rows.length) 0 rows.length 0)
  simp only [bpv_14, bpv_u14] at q5
  have q6 := ex_drain_reg (W := W) (O := O) (Q := []) (r := 16) (by norm_num)
    (rv (E ++ bcp_out u 0 rows)) (bpv q m u 0 0 0 0 rows.length 0)
  simp only [bpv_16, bpv_u16] at q6
  have q7 := mb_ex_line (W := W) (O := O) (Q := []) (a := 7) (t := 18) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) pos (bpv q m u 0 0 0 0 0 0) rfl rfl
    (E ++ bcp_out u 0 rows)
  simp only [bpv_7] at q7
  have q8 := ex_push_reg (W := W) (O := O) (Q := []) (r := 10) (by norm_num)
    (rv (E ++ bcp_out u 0 rows ++ List.replicate q pos ++ [sep])) (bpv q m u 0 0 0 0 0 0)
  simp only [bpv_10, bpv_u10] at q8
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    (q7.seq_norm q8))))))).cast ?_ ?_
  · simp [List.append_assoc]
  · have hO : O.length = 2 * (rows.flatMap (· ++ [sep])).length := length_flatMap_ic _
    unfold bcp_TR
    omega

def bcp_outRows : Cmd := sip_rep 9 bcp_outRow

theorem bcp_TR_mono {n S u u' q : ℕ} (h : u ≤ u') : bcp_TR n S u q ≤ bcp_TR n S u' q := by
  unfold bcp_TR
  have : n * (7 * n + 7 * u + 42) ≤ n * (7 * n + 7 * u' + 42) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem bcp_ex_outRows {W : Str} (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r)
    (E : List SatSym) (q m : ℕ) :
    ExecLe bcp_outRows (st2 W (((rows.flatMap (· ++ [sep])).flatMap ic)) [] (rv E)
        (bpv q m 0 0 0 0 0 0 0))
      (.norm (st2 W (((rows.flatMap (· ++ [sep])).flatMap ic)) []
        (rv (E ++ (List.range m).flatMap
          (fun u => bcp_out u 0 rows ++ List.replicate q pos ++ [sep])))
        (bpv q 0 m 0 0 0 0 0 0)))
      (m * (bcp_TR rows.length (rows.flatMap (· ++ [sep])).length m q + 1) + 2) := by
  set O := (rows.flatMap (· ++ [sep])).flatMap ic
  set F := fun u => bcp_out u 0 rows ++ List.replicate q pos ++ [sep]
  have h := mb_ex_repU (r := 9) bcp_outRow m
    (fun j => st2 W O [] (rv (E ++ (List.range j).flatMap F)) (bpv q (m - j) j 0 0 0 0 0 0))
    (bcp_TR rows.length (rows.flatMap (· ++ [sep])).length m q)
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), bpv_u9]
      have := bcp_ex_outRow (W := W) rows hs (E ++ (List.range j).flatMap F) q (m - j - 1) j
      refine (this.cast ?_ (bcp_TR_mono (by omega)))
      rw [show m - j - 1 = m - (j + 1) by omega, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc])
  unfold bcp_outRows; simpa using h

end Pnp.Karp.BalBip
