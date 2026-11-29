import Pnp.Karp.BetweenProgC

/-!
# BETWEENNESS program, part 4: the main phase

`btp_main` runs on the layout `st2 W [] W [] 0` (`W` the code of `trunc x`, on stacks `2`
and `4`):

1. `btp_cnt0`: registers `5` = `L = |trunc x|`, `6` = `M` = number of `sep` = number of clauses;
2. `btp_hdr`: print the header `zero^(3 + 2L + M) sep`;
3. `btp_rowsP`: print the `L + 1` variable rows;
4. `btp_dP`: `d := 2L + 3`; copy `W` to stacks `3` and `4`;
5. `sip_rep 6 btp_clB`: print the clauses.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso

section Main
variable {W O Q : Str}

def btp_cnt0B : SatSym → Cmd
  | sep => .seq (.push 5 true) (.push 6 true)
  | _ => .push 5 true

def btp_cnt0 : Cmd := .loop (disp 4 btp_cnt0B)

theorem btp_ex_cnt0 (o : Str) : ∀ (l : List SatSym) (a b : ℕ),
    ExecLe btp_cnt0 (st2 W O (l.flatMap ic) o (btp_v a b 0 0 0 0 0 0 0))
      (.norm (st2 W O [] o (btp_v (a + l.length) (b + l.count sep) 0 0 0 0 0 0 0)))
      (4 * l.length + 2)
  | [], a, b => (ex_disp_nil rfl).cast (by simp) (by simp)
  | s :: l, a, b => by
    have hσ : st2 W O ((s :: l).flatMap ic) o (btp_v a b 0 0 0 0 0 0 0) 4 = ic s ++ l.flatMap ic :=
      by simp
    cases s with
    | sep =>
      have hb := ex_disp (f := btp_cnt0B) hσ (by
        rw [upd2_4]
        exact (ex_push_reg (r := 5) (by norm_num) o _).seq_norm (ex_push_reg (r := 6) (by norm_num) o _))
      simp only [btp_v5, btp_v6, btp_u5, btp_u6] at hb
      have ih := btp_ex_cnt0 o l (a + 1) (b + 1)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp [Nat.add_assoc, Nat.add_comm 1]
    | zero | pos | neg =>
      have hb := ex_disp (f := btp_cnt0B) hσ (by
        rw [upd2_4]; exact ex_push_reg (r := 5) (by norm_num) o _)
      simp only [btp_v5, btp_u5] at hb
      have ih := btp_ex_cnt0 o l (a + 1) b
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp [Nat.add_assoc, Nat.add_comm 1]

def btp_hdr : Cmd :=
  .seq (emL (btp_Z 3)) (.seq (btp_emR 5 (btp_Z 2)) (.seq (btp_emR 6 (btp_Z 1)) (emL [sep])))

theorem btp_ex_hdr (L M : ℕ) (E : List SatSym) :
    ExecLe btp_hdr (st2 W O Q (rv E) (btp_v L M 0 0 0 0 0 0 0))
      (.norm (st2 W O Q (rv (E ++ (btp_Z (3 + 2 * L + M) ++ [sep]))) (btp_v L M 0 0 0 0 0 0 0)))
      (11 * L + 9 * M + 30) := by
  have h5 := fun E => btp_ex_emR (W := W) (O := O) (Q := Q) (r := 5) (by norm_num) (by decide)
    (by decide) (btp_Z 2) (btp_v L M 0 0 0 0 0 0 0) rfl rfl E
  have h6 := fun E => btp_ex_emR (W := W) (O := O) (Q := Q) (r := 6) (by norm_num) (by decide)
    (by decide) (btp_Z 1) (btp_v L M 0 0 0 0 0 0 0) rfl rfl E
  simp only [btp_v5, btp_v6, btp_flat_Z] at h5 h6
  refine ((ex_emL (btp_Z 3) E _).seq_norm ((h5 _).seq_norm ((h6 _).seq_norm
    (ex_emL [sep] _ _)))).cast ?_ ?_
  · rw [show 3 + 2 * L + M = 3 + L * 2 + M * 1 by ring]
    simp only [btp_Z]
    rw [List.replicate_add, List.replicate_add]
    simp only [List.append_assoc]
  · simp; omega

def btp_rowsP : Cmd :=
  .seq (copyVia 5 8 11) (.seq (.push 8 true) (.seq (sip_rep 8 btp_rowB) (drain 7)))

theorem btp_ex_rowsP (L M : ℕ) (E : List SatSym) :
    ExecLe btp_rowsP (st2 W O Q (rv E) (btp_v L M 0 0 0 0 0 0 0))
      (.norm (st2 W O Q (rv (E ++ (List.range' 0 (L + 1)).flatMap btp_rowW))
        (btp_v L M 0 0 0 0 0 0 0)))
      ((L + 1) * (22 * (L + 1) + 41) + 7 * L + 12) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 8) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (rv E) (btp_v L M 0 0 0 0 0 0 0) rfl
  have q2 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 8) (by norm_num) (rv E)
    (btp_v L M 0 L 0 0 0 0 0)
  have q3 := btp_ex_rows (W := W) (O := O) (Q := Q) L M (L + 1) (L + 1) 0 E (by omega)
  have q4 := ex_drain_reg (W := W) (O := O) (Q := Q) (r := 7) (by norm_num)
    (rv (E ++ (List.range' 0 (L + 1)).flatMap btp_rowW)) (btp_v L M (0 + (L + 1)) 0 0 0 0 0 0)
  simp only [btp_v5, btp_v8, btp_v7, btp_u8, btp_u7, Nat.zero_add] at q1 q2 q3 q4
  have := (q1.seq_norm (q2.seq_norm (q3.seq_norm q4)))
  exact this.cast rfl (by omega)

def btp_dP : Cmd :=
  .seq (copyVia 5 9 11) (.seq (copyVia 5 9 11) (.seq (.push 9 true) (.seq (.push 9 true)
    (.push 9 true))))

theorem btp_ex_dP (L M : ℕ) (o : Str) :
    ExecLe btp_dP (st2 W O Q o (btp_v L M 0 0 0 0 0 0 0))
      (.norm (st2 W O Q o (btp_v L M 0 0 (3 + 2 * L) 0 0 0 0))) (10 * L + 11) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 9) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) o (btp_v L M 0 0 0 0 0 0 0) rfl
  have q2 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 9) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) o (btp_v L M 0 0 L 0 0 0 0) rfl
  have q3 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 9) (by norm_num) o
    (btp_v L M 0 0 (L + L) 0 0 0 0)
  have q4 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 9) (by norm_num) o
    (btp_v L M 0 0 (L + L + 1) 0 0 0 0)
  have q5 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 9) (by norm_num) o
    (btp_v L M 0 0 (L + L + 1 + 1) 0 0 0 0)
  simp only [btp_v5, btp_v9, btp_u9, Nat.zero_add] at q1 q2 q3 q4 q5
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))).cast ?_ (by omega)
  congr 3; omega

theorem btp_ex_copy3 (o : Str) (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (copyVia 2 3 11) (st2 W [] Q o v) (.norm (st2 W W Q o v)) (5 * W.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _
    (by rw [st2_reg (by norm_num), hv]; rfl))).cast ?_ (by simp)
  rw [st2_2, st2_3, List.append_nil, upd2_3]

/-- The main phase. -/
def btp_main : Cmd :=
  .seq btp_cnt0 (.seq btp_hdr (.seq btp_rowsP (.seq btp_dP (.seq (copyVia 2 4 11)
    (.seq (copyVia 2 3 11) (sip_rep 6 btp_clB))))))

theorem btp_count_sep : ∀ cs : List (List SatSym), (∀ c ∈ cs, sep ∉ c) →
    (cs.flatMap (· ++ [sep])).count sep = cs.length
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatMap_cons, List.count_append, btp_count_sep cs
      (fun d hd => h d (List.mem_cons_of_mem _ hd)), List.count_append,
      List.count_eq_zero_of_not_mem (h c (List.mem_cons_self ..))]
    simp; omega

theorem btp_len_mem : ∀ (cs : List (List SatSym)), ∀ c ∈ cs,
    c.length ≤ (cs.flatMap (· ++ [sep])).length
  | [], _, h => absurd h (List.not_mem_nil)
  | d :: cs, c, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := btp_len_mem cs c h; omega

/-- The time bound of the main phase. -/
def btp_TM (L : ℕ) : ℕ :=
  4 * L + 2 + (20 * L + 30 + ((L + 1) * (22 * (L + 1) + 41) + 7 * L + 12 + (10 * L + 11 +
    (10 * L + 4 + (10 * L + 4 + (L * (27 * (3 * L + 3) + 52) + L * (30 * (3 * L + 3) + 61) +
      2))))))

theorem btp_ex_main (cs : List (List SatSym)) (hs : ∀ c ∈ cs, sep ∉ c) (T : List SatSym)
    (hT : cs.flatMap (· ++ [sep]) = T) :
    ExecLe btp_main (st2 (T.flatMap ic) [] (T.flatMap ic) (rv []) (btp_v 0 0 0 0 0 0 0 0 0))
      (.norm (st2 (T.flatMap ic) [] [] (rv (btp_Z (3 + 2 * T.length + cs.length) ++ sep ::
          ((List.range' 0 (T.length + 1)).flatMap btp_rowW ++ btp_cls (3 + 2 * T.length) cs)))
        (btp_v T.length 0 0 0 (3 + 2 * T.length + cs.length) 0 0 0 0)))
      (btp_TM T.length) := by
  have hM : T.count sep = cs.length := hT ▸ btp_count_sep cs hs
  have hML : cs.length ≤ T.length := hM ▸ List.count_le_length
  have hW : (T.flatMap ic).length = 2 * T.length := length_flatMap_ic T
  have hlen : ∀ c ∈ cs, c.length ≤ T.length := fun c hc => hT ▸ btp_len_mem cs c hc
  have q1 := btp_ex_cnt0 (W := T.flatMap ic) (O := []) (rv []) T 0 0
  rw [Nat.zero_add, Nat.zero_add, hM] at q1
  have q2 := btp_ex_hdr (W := T.flatMap ic) (O := []) (Q := []) T.length cs.length []
  have q3 := btp_ex_rowsP (W := T.flatMap ic) (O := []) (Q := []) T.length cs.length
    ([] ++ (btp_Z (3 + 2 * T.length + cs.length) ++ [sep]))
  have q4 := btp_ex_dP (W := T.flatMap ic) (O := []) (Q := []) T.length cs.length
    (rv ([] ++ (btp_Z (3 + 2 * T.length + cs.length) ++ [sep]) ++
      (List.range' 0 (T.length + 1)).flatMap btp_rowW))
  have q5 := ex_copyW (W := T.flatMap ic) (O := [])
    (rv ([] ++ (btp_Z (3 + 2 * T.length + cs.length) ++ [sep]) ++
      (List.range' 0 (T.length + 1)).flatMap btp_rowW))
    (btp_v T.length cs.length 0 0 (3 + 2 * T.length) 0 0 0 0) rfl
  have q6 := btp_ex_copy3 (W := T.flatMap ic) (Q := T.flatMap ic)
    (rv ([] ++ (btp_Z (3 + 2 * T.length + cs.length) ++ [sep]) ++
      (List.range' 0 (T.length + 1)).flatMap btp_rowW))
    (btp_v T.length cs.length 0 0 (3 + 2 * T.length) 0 0 0 0) rfl
  have q7 := btp_ex_cls (W := T.flatMap ic) T.length (3 * T.length + 3) cs (3 + 2 * T.length)
    ([] ++ (btp_Z (3 + 2 * T.length + cs.length) ++ [sep]) ++
      (List.range' 0 (T.length + 1)).flatMap btp_rowW)
    (fun c hc => ⟨hs c hc, (hlen c hc).trans (by omega)⟩) (by omega)
  rw [hT] at q7
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm (q5.seq_norm (q6.seq_norm
    q7)))))).cast ?_ ?_
  · congr 2; simp [List.append_assoc]
  · unfold btp_TM
    rw [hW]
    have : T.length * (27 * (3 * T.length + 3) + 52) + cs.length * (30 * (3 * T.length + 3) + 61)
        ≤ T.length * (27 * (3 * T.length + 3) + 52) + T.length * (30 * (3 * T.length + 3) + 61) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hML) _
    omega

end Main

end Pnp.Karp.Between
