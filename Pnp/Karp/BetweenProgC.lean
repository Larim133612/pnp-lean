import Pnp.Karp.BetweenProgB

/-!
# BETWEENNESS program, part 3: one clause, all clauses, the variable rows

* `btp_ex_clB`: one clause (stacks `3` and `4` both start at it): count its literals on
  stack `4`, then select the scan `btp_clK κ` (`κ ∈ {2, 3}`) or the constant word `btp_othC`
  on stack `3`, printing `btp_clO c d`; `d := d + 1`;
* `btp_ex_cls`: all clauses (`sip_rep 6`), printing `btp_cls d cs`;
* `btp_ex_rows`: the variable rows (`sip_rep 8`), printing `btp_rowW j` for `j ∈ [j₀, j₀ + k)`.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso

theorem btp_cnt_le : ∀ c : List SatSym, btp_cnt c ≤ c.length
  | [] => le_rfl
  | zero :: r => by simp [btp_cnt]; have := btp_cnt_le r; omega
  | pos :: r => by simp [btp_cnt]; exact btp_cnt_le r
  | neg :: r => by simp [btp_cnt]; exact btp_cnt_le r
  | sep :: r => by simp [btp_cnt]; exact btp_cnt_le r

section Clause
variable {W O Q : Str}

/-! ## Counting the literals -/

def btp_cntB : SatSym → Cmd
  | sep => .brk
  | zero => .skip
  | _ => .push 10 true

def btp_cntL : Cmd := .loop (disp 4 btp_cntB)

theorem btp_ex_cntL (rest : List SatSym) (o : Str) (L M j n D p t : ℕ) :
    ∀ (cl : List SatSym) (c : ℕ), sep ∉ cl →
    ExecLe btp_cntL (st2 W O ((cl ++ sep :: rest).flatMap ic) o (btp_v L M j n D c p t 0))
      (.norm (st2 W O (rest.flatMap ic) o (btp_v L M j n D (c + btp_cnt cl) p t 0)))
      (3 * cl.length + 3)
  | [], c, _ => by
    have := ex_disp (k := 4) (f := btp_cntB) (s := sep) (Q' := rest.flatMap ic)
      (σ := st2 W O (([] ++ sep :: rest).flatMap ic) o (btp_v L M j n D c p t 0)) (by simp)
      (by rw [upd2_4]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast (by simp [btp_cnt]) (by simp)
  | s :: r, c, hc => by
    have hs : s ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => hc (List.mem_cons_of_mem _ e)
    have hσ : st2 W O (((s :: r) ++ sep :: rest).flatMap ic) o (btp_v L M j n D c p t 0) 4 =
        ic s ++ (r ++ sep :: rest).flatMap ic := by simp
    cases s with
    | sep => exact absurd rfl hs
    | zero =>
      have hb := ex_disp (f := btp_cntB) hσ (by rw [upd2_4]; exact ExecLe.skip _)
      have ih := btp_ex_cntL rest o L M j n D p t r c hr
      exact (ExecLe.loop_norm hb ih).cast (by simp [btp_cnt]) (by simp; omega)
    | pos =>
      have hb := ex_disp (f := btp_cntB) hσ (by
        rw [upd2_4]; exact ex_push_reg (r := 10) (by norm_num) o (btp_v L M j n D c p t 0))
      simp only [btp_v10, btp_u10] at hb
      have ih := btp_ex_cntL rest o L M j n D p t r (c + 1) hr
      exact (ExecLe.loop_norm hb ih).cast (by simp [btp_cnt, Nat.add_assoc, Nat.add_comm 1])
        (by simp; omega)
    | neg =>
      have hb := ex_disp (f := btp_cntB) hσ (by
        rw [upd2_4]; exact ex_push_reg (r := 10) (by norm_num) o (btp_v L M j n D c p t 0))
      simp only [btp_v10, btp_u10] at hb
      have ih := btp_ex_cntL rest o L M j n D p t r (c + 1) hr
      exact (ExecLe.loop_norm hb ih).cast (by simp [btp_cnt, Nat.add_assoc, Nat.add_comm 1])
        (by simp; omega)

/-! ## Skipping a clause -/

def btp_oB : SatSym → Cmd
  | sep => .brk
  | _ => .skip

def btp_oScan : Cmd := .loop (disp 3 btp_oB)

theorem btp_ex_oScan (rest : List SatSym) (o : Str) (v : ℕ → ℕ) :
    ∀ cl : List SatSym, sep ∉ cl →
    ExecLe btp_oScan (st2 W ((cl ++ sep :: rest).flatMap ic) Q o v)
      (.norm (st2 W (rest.flatMap ic) Q o v)) (3 * cl.length + 3)
  | [], _ => by
    have := ex_disp (k := 3) (f := btp_oB) (s := sep) (Q' := rest.flatMap ic)
      (σ := st2 W (([] ++ sep :: rest).flatMap ic) Q o v) (by simp)
      (by rw [upd2_3]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast rfl (by simp)
  | s :: r, hc => by
    have hs : s ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => hc (List.mem_cons_of_mem _ e)
    have hσ : st2 W (((s :: r) ++ sep :: rest).flatMap ic) Q o v 3 =
        ic s ++ (r ++ sep :: rest).flatMap ic := by simp
    have e : btp_oB s = .skip := by cases s <;> simp_all [btp_oB]
    have hb := ex_disp (f := btp_oB) hσ (by rw [upd2_3, e]; exact ExecLe.skip _)
    have ih := btp_ex_oScan rest o v r hr
    exact (ExecLe.loop_norm hb ih).cast rfl (by simp; omega)

/-- Skip the clause and print `btp_oth d`. -/
def btp_othC : Cmd :=
  .seq btp_oScan (.seq (emL [sep]) (.seq (btp_emR 9 [zero]) (.seq (emL [sep, zero, sep])
    (.seq (btp_emR 9 [zero]) (emL [sep, sep, zero, sep])))))

theorem btp_ex_othC (rest : List SatSym) (v : ℕ → ℕ) (hv11 : v 11 = 0) (hv15 : v 15 = 0)
    (cl : List SatSym) (hc : sep ∉ cl) (E : List SatSym) :
    ExecLe btp_othC (st2 W ((cl ++ sep :: rest).flatMap ic) Q (rv E) v)
      (.norm (st2 W (rest.flatMap ic) Q (rv (E ++ btp_oth (v 9))) v))
      (3 * cl.length + 18 * v 9 + 40) := by
  have hR := fun E => btp_ex_emR (W := W) (O := rest.flatMap ic) (Q := Q) (r := 9) (by norm_num)
    (by decide) (by decide) [zero] v hv11 hv15 E
  have hZ : (List.replicate (v 9) [zero]).flatten = btp_Z (v 9) := btp_flat_Z (v 9) 1 |>.trans
    (by rw [Nat.mul_one])
  refine ((btp_ex_oScan rest (rv E) v cl hc).seq_norm ((ex_emL [sep] E v).seq_norm ((hR _).seq_norm
    ((ex_emL [sep, zero, sep] _ v).seq_norm ((hR _).seq_norm
      (ex_emL [sep, sep, zero, sep] _ v)))))).cast ?_ ?_
  · simp [hZ, btp_oth]
  · simp; omega

/-- Scan a clause with `κ` literals. -/
def btp_clK (κ : ℕ) : Cmd := .seq (btp_scan κ) (.seq (drain 12) (drain 13))

/-- One clause. -/
def btp_clB : Cmd :=
  .seq btp_cntL (.seq (btp_sel 10 [btp_othC, btp_othC, btp_clK 2, btp_clK 3] btp_othC)
    (.seq (drain 10) (.push 9 true)))

/-- The time bound of one clause. -/
def btp_TC (B l : ℕ) : ℕ := (l + 1) * (27 * B + 52) + 30 * B + 60

theorem btp_ex_clB (rest : List SatSym) (L M D B : ℕ) (cl : List SatSym) (hc : sep ∉ cl)
    (hD : D ≤ B) (hl : cl.length ≤ B) (E : List SatSym) :
    ExecLe btp_clB (st2 W ((cl ++ sep :: rest).flatMap ic) ((cl ++ sep :: rest).flatMap ic)
      (rv E) (btp_v L M 0 0 D 0 0 0 0))
      (.norm (st2 W (rest.flatMap ic) (rest.flatMap ic) (rv (E ++ btp_clO cl D))
        (btp_v L M 0 0 (D + 1) 0 0 0 0))) (btp_TC B cl.length) := by
  have q1 := btp_ex_cntL (W := W) (O := (cl ++ sep :: rest).flatMap ic) rest (rv E) L M 0 0 D 0 0
    cl 0 hc
  rw [Nat.zero_add] at q1
  set k := btp_cnt cl with hk
  have hkl : k ≤ cl.length := btp_cnt_le cl
  -- the branches, from register `10` = `k - 4`
  have br : ExecLe ([btp_othC, btp_othC, btp_clK 2, btp_clK 3].getD k btp_othC)
      (st2 W ((cl ++ sep :: rest).flatMap ic) (rest.flatMap ic) (rv E)
        (btp_v L M 0 0 D (k - 4) 0 0 0))
      (.norm (st2 W (rest.flatMap ic) (rest.flatMap ic) (rv (E ++ btp_clO cl D))
        (btp_v L M 0 0 D (k - 4) 0 0 0)))
      ((cl.length + 1) * (27 * B + 52) + 21 * B + 44) := by
    have hO := (btp_ex_othC (W := W) (Q := rest.flatMap ic) rest (btp_v L M 0 0 D (k - 4) 0 0 0)
      rfl rfl cl hc E).mono (show _ ≤ (cl.length + 1) * (27 * B + 52) + 21 * B + 44 by
        simp only [btp_v9]; nlinarith)
    have hK : ∀ κ, κ = k → ExecLe (btp_clK κ)
        (st2 W ((cl ++ sep :: rest).flatMap ic) (rest.flatMap ic) (rv E)
          (btp_v L M 0 0 D (k - 4) 0 0 0))
        (.norm (st2 W (rest.flatMap ic) (rest.flatMap ic) (rv (E ++ btp_tF κ D 0 (btp_lits 0 cl)))
          (btp_v L M 0 0 D (k - 4) 0 0 0)))
        ((cl.length + 1) * (27 * B + 52) + 21 * B + 44) := by
      intro κ hκ
      have s1 := btp_ex_scan (W := W) (Q := rest.flatMap ic) κ rest L M 0 0 D (k - 4) B hD cl 0 0 E
        hc (by omega) le_rfl
      have s2 := ex_drain_reg (W := W) (O := rest.flatMap ic) (Q := rest.flatMap ic) (r := 12)
        (by norm_num) (rv (E ++ btp_tF κ D 0 (btp_lits 0 cl)))
        (btp_v L M 0 0 D (k - 4) (0 + cl.length) (0 + btp_cnt cl) 0)
      have s3 := ex_drain_reg (W := W) (O := rest.flatMap ic) (Q := rest.flatMap ic) (r := 13)
        (by norm_num) (rv (E ++ btp_tF κ D 0 (btp_lits 0 cl)))
        (btp_v L M 0 0 D (k - 4) 0 (0 + btp_cnt cl) 0)
      simp only [btp_v12, btp_v13, btp_u12, btp_u13] at s2 s3
      exact (s1.seq_norm (s2.seq_norm s3)).cast rfl (by omega)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with h | h | h | h | h
    · rw [h]; simpa [btp_clO, ← hk, h] using hO
    · rw [h]; simpa [btp_clO, ← hk, h] using hO
    · rw [h]; have := hK 2 h.symm; simpa [btp_clO, ← hk, h] using this
    · rw [h]; have := hK 3 h.symm; simpa [btp_clO, ← hk, h] using this
    · have e : [btp_othC, btp_othC, btp_clK 2, btp_clK 3].getD k btp_othC = btp_othC := by
        rw [List.getD_eq_default]; simp; omega
      rw [e]; simpa [btp_clO, ← hk, show k ≠ 2 by omega, show k ≠ 3 by omega] using hO
  have q2 := btp_ex_sel (W := W) (O := (cl ++ sep :: rest).flatMap ic) (Q := rest.flatMap ic)
    (r := 10) (by norm_num) [btp_othC, btp_othC, btp_clK 2, btp_clK 3] btp_othC
    (btp_v L M 0 0 D k 0 0 0) (by simpa using br)
  have q3 := ex_drain_reg (W := W) (O := rest.flatMap ic) (Q := rest.flatMap ic) (r := 10)
    (by norm_num) (rv (E ++ btp_clO cl D)) (btp_v L M 0 0 D (k - 4) 0 0 0)
  have q4 := ex_push_reg (W := W) (O := rest.flatMap ic) (Q := rest.flatMap ic) (r := 9)
    (by norm_num) (rv (E ++ btp_clO cl D)) (btp_v L M 0 0 D 0 0 0 0)
  simp only [btp_v10, btp_u10, btp_v9, btp_u9] at q3 q4
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm q4))).cast rfl ?_
  unfold btp_TC; simp only [List.length_cons, List.length_nil]; omega

/-! ## All clauses -/

theorem btp_ex_cls (L B : ℕ) : ∀ (cs : List (List SatSym)) (D : ℕ) (E : List SatSym),
    (∀ c ∈ cs, sep ∉ c ∧ c.length ≤ B) → D + cs.length ≤ B →
    ExecLe (sip_rep 6 btp_clB) (st2 W ((cs.flatMap (· ++ [sep])).flatMap ic)
      ((cs.flatMap (· ++ [sep])).flatMap ic) (rv E) (btp_v L cs.length 0 0 D 0 0 0 0))
      (.norm (st2 W [] [] (rv (E ++ btp_cls D cs)) (btp_v L 0 0 0 (D + cs.length) 0 0 0 0)))
      ((cs.flatMap (· ++ [sep])).length * (27 * B + 52) + cs.length * (30 * B + 61) + 2)
  | [], D, E, _, _ => (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; rfl)
      (ExecLe.brk _))).cast (by simp [btp_cls]) (by simp)
  | cl :: cs, D, E, hcs, hD => by
    obtain ⟨hc, hl⟩ := hcs cl (List.mem_cons_self ..)
    simp only [List.length_cons] at hD
    have h1 := btp_ex_clB (W := W) (cs.flatMap (· ++ [sep])) L cs.length D B cl hc (by omega) hl E
    have h1' : ExecLe (.pop 6 .brk btp_clB btp_clB)
        (st2 W (((cl :: cs).flatMap (· ++ [sep])).flatMap ic)
          (((cl :: cs).flatMap (· ++ [sep])).flatMap ic) (rv E)
          (btp_v L (cs.length + 1) 0 0 D 0 0 0 0))
        (.norm (st2 W ((cs.flatMap (· ++ [sep])).flatMap ic) ((cs.flatMap (· ++ [sep])).flatMap ic)
          (rv (E ++ btp_clO cl D)) (btp_v L cs.length 0 0 (D + 1) 0 0 0 0)))
        (btp_TC B cl.length + 1) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate cs.length true)
        (by rw [st2_reg (by norm_num)]; rfl) ?_
      rw [upd2_reg (by norm_num), btp_u6]
      simpa [List.append_assoc] using h1
    have ih := btp_ex_cls L B cs (D + 1) (E ++ btp_clO cl D)
      (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) (by omega)
    refine (ExecLe.loop_norm h1' ih).cast ?_ ?_
    · simp [btp_cls, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
    · unfold btp_TC; simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil]; nlinarith

/-! ## The variable rows -/

def btp_rowB : Cmd :=
  .seq (emL [zero]) (.seq (btp_emR 7 (btp_Z 2)) (.seq (emL [sep, sep, zero, zero])
    (.seq (btp_emR 7 (btp_Z 2)) (.seq (emL [sep]) (.push 7 true)))))

theorem btp_rowW_eq (j : ℕ) : [zero] ++ btp_Z (j * 2) ++ [sep, sep, zero, zero] ++ btp_Z (j * 2) ++
    [sep] = btp_rowW j := by
  unfold btp_rowW
  rw [show 1 + 2 * j = 1 + j * 2 by ring, show 2 + 2 * j = 2 + j * 2 by ring]
  simp only [btp_Z]
  rw [List.replicate_add, List.replicate_add]
  simp

theorem btp_ex_rowB (L M j n : ℕ) (E : List SatSym) :
    ExecLe btp_rowB (st2 W O Q (rv E) (btp_v L M j n 0 0 0 0 0))
      (.norm (st2 W O Q (rv (E ++ btp_rowW j)) (btp_v L M (j + 1) n 0 0 0 0 0)))
      (22 * j + 40) := by
  have hR := fun E => btp_ex_emR (W := W) (O := O) (Q := Q) (r := 7) (by norm_num) (by decide)
    (by decide) (btp_Z 2) (btp_v L M j n 0 0 0 0 0) rfl rfl E
  have q := ex_push_reg (W := W) (O := O) (Q := Q) (r := 7) (by norm_num)
    (rv (E ++ [zero] ++ btp_Z (j * 2) ++ [sep, sep, zero, zero] ++ btp_Z (j * 2) ++ [sep]))
    (btp_v L M j n 0 0 0 0 0)
  simp only [btp_v7, btp_u7, btp_flat_Z] at hR q
  refine ((ex_emL [zero] E _).seq_norm ((hR _).seq_norm ((ex_emL [sep, sep, zero, zero] _ _).seq_norm
    ((hR _).seq_norm ((ex_emL [sep] _ _).seq_norm q))))).cast ?_ ?_
  · rw [← btp_rowW_eq]; simp only [List.append_assoc]
  · simp; omega

theorem btp_ex_rows (L M B : ℕ) : ∀ (k j : ℕ) (E : List SatSym), j + k ≤ B →
    ExecLe (sip_rep 8 btp_rowB) (st2 W O Q (rv E) (btp_v L M j k 0 0 0 0 0))
      (.norm (st2 W O Q (rv (E ++ (List.range' j k).flatMap btp_rowW))
        (btp_v L M (j + k) 0 0 0 0 0 0))) (k * (22 * B + 41) + 2)
  | 0, j, E, _ => (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; rfl)
      (ExecLe.brk _))).cast (by simp) (by simp)
  | k + 1, j, E, hB => by
    have h1 : ExecLe (.pop 8 .brk btp_rowB btp_rowB) (st2 W O Q (rv E) (btp_v L M j (k + 1) 0 0 0 0 0))
        (.norm (st2 W O Q (rv (E ++ btp_rowW j)) (btp_v L M (j + 1) k 0 0 0 0 0))) (22 * j + 41) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by rw [st2_reg (by norm_num)]; rfl) ?_
      rw [upd2_reg (by norm_num), btp_u8]
      exact (btp_ex_rowB (W := W) (O := O) (Q := Q) L M j k E).mono (by omega)
    have ih := btp_ex_rows L M B k (j + 1) (E ++ btp_rowW j) (by omega)
    refine (ExecLe.loop_norm h1 ih).cast ?_ ?_
    · simp [List.range'_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
    · nlinarith

end Clause

end Pnp.Karp.Between
