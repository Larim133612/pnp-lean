import Pnp.Karp.BetweenProgA

/-!
# BETWEENNESS program, part 2: registers, primitives, the literal scan

Layout `st2` of `Pnp/Karp/CliqueGen.lean` (`1` output, `2` the code of `trunc x`, `3`/`4`
streams).  Registers (`btp_v`): `5` = `L = |trunc x|`, `6` = clauses left, `7` = `j`,
`8` = rows left, `9` = `d` (clause element), `10` = literal count, `12` = `p` (position in the
clause), `13` = `t` (literal index), `14` = selector temporary; `11` and `15` are temporaries.

* `btp_emR r L`: print `L` once per mark of register `r`;
* `btp_sel r cs d`: run `cs[v r]` (or `d`), consuming at most `|cs|` marks of `r`;
* `btp_ex_scan`: the scan of one clause on stack `3`, printing `btp_tF κ d t (btp_lits p c)`.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
open Pnp.Karp.SubIso

/-! ## Registers -/

/-- The register map (see the module docstring). -/
def btp_v (L M j n D c p t s : ℕ) : ℕ → ℕ := fun i =>
  if i = 5 then L else if i = 6 then M else if i = 7 then j else if i = 8 then n else
  if i = 9 then D else if i = 10 then c else if i = 12 then p else if i = 13 then t else
  if i = 14 then s else 0

section Regs
variable {L M j n D c p t s : ℕ}
@[simp] theorem btp_v5 : btp_v L M j n D c p t s 5 = L := rfl
@[simp] theorem btp_v6 : btp_v L M j n D c p t s 6 = M := rfl
@[simp] theorem btp_v7 : btp_v L M j n D c p t s 7 = j := rfl
@[simp] theorem btp_v8 : btp_v L M j n D c p t s 8 = n := rfl
@[simp] theorem btp_v9 : btp_v L M j n D c p t s 9 = D := rfl
@[simp] theorem btp_v10 : btp_v L M j n D c p t s 10 = c := rfl
@[simp] theorem btp_v11 : btp_v L M j n D c p t s 11 = 0 := rfl
@[simp] theorem btp_v12 : btp_v L M j n D c p t s 12 = p := rfl
@[simp] theorem btp_v13 : btp_v L M j n D c p t s 13 = t := rfl
@[simp] theorem btp_v14 : btp_v L M j n D c p t s 14 = s := rfl
@[simp] theorem btp_v15 : btp_v L M j n D c p t s 15 = 0 := rfl
@[simp] theorem btp_u5 (x : ℕ) : update (btp_v L M j n D c p t s) 5 x = btp_v x M j n D c p t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u6 (x : ℕ) : update (btp_v L M j n D c p t s) 6 x = btp_v L x j n D c p t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u7 (x : ℕ) : update (btp_v L M j n D c p t s) 7 x = btp_v L M x n D c p t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u8 (x : ℕ) : update (btp_v L M j n D c p t s) 8 x = btp_v L M j x D c p t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u9 (x : ℕ) : update (btp_v L M j n D c p t s) 9 x = btp_v L M j n x c p t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u10 (x : ℕ) : update (btp_v L M j n D c p t s) 10 x = btp_v L M j n D x p t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u12 (x : ℕ) : update (btp_v L M j n D c p t s) 12 x = btp_v L M j n D c x t s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u13 (x : ℕ) : update (btp_v L M j n D c p t s) 13 x = btp_v L M j n D c p x s := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
@[simp] theorem btp_u14 (x : ℕ) : update (btp_v L M j n D c p t s) 14 x = btp_v L M j n D c p t x := by
  funext i; simp only [btp_v, update_apply]; split_ifs <;> simp_all
end Regs

/-! ## Primitives -/

section Prim
variable {W O Q : Str}

/-- Print `Ls` once per mark of register `r` (via the temporaries `11`, `15`). -/
def btp_emR (r : ℕ) (Ls : List SatSym) : Cmd := .seq (copyVia r 15 11) (sip_rep 15 (emL Ls))

theorem btp_ex_emR {r : ℕ} (hr : 5 ≤ r) (h11 : r ≠ 11) (h15 : r ≠ 15) (Ls : List SatSym)
    (v : ℕ → ℕ) (hv11 : v 11 = 0) (hv15 : v 15 = 0) (E : List SatSym) :
    ExecLe (btp_emR r Ls) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate (v r) Ls).flatten)) v))
      ((2 * Ls.length + 7) * v r + 6) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := r) (b := 15) hr (by norm_num)
    h15 h11 (by decide) (rv E) v hv11
  rw [hv15, Nat.zero_add] at q1
  have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := 15) (by norm_num) (emL Ls) Ls v
    (2 * Ls.length + 1) (fun E m => ex_emL Ls E _) (v r) E
  have hv : update v 15 0 = v := by rw [← hv15]; exact update_eq_self _ _
  rw [hv] at q2
  exact (q1.seq_norm q2).cast rfl (le_of_eq (by ring))

theorem btp_flat_Z (n k : ℕ) : (List.replicate n (btp_Z k)).flatten = btp_Z (n * k) :=
  List.flatten_replicate_replicate

/-- Run `cs[v r]` (default `d`), popping at most `|cs|` marks of `r`. -/
def btp_sel (r : ℕ) : List Cmd → Cmd → Cmd
  | [], d => d
  | c :: cs, d => .pop r c (btp_sel r cs d) (btp_sel r cs d)

theorem btp_ex_sel {r : ℕ} (hr : 5 ≤ r) {o : Str} {res : Res} {T : ℕ} :
    ∀ (cs : List Cmd) (d : Cmd) (v : ℕ → ℕ),
    ExecLe (cs.getD (v r) d) (st2 W O Q o (update v r (v r - cs.length))) res T →
    ExecLe (btp_sel r cs d) (st2 W O Q o v) res (T + cs.length)
  | [], d, v, h => by
    simp only [List.getD_nil, List.length_nil, Nat.sub_zero, update_eq_self] at h
    exact h
  | c :: cs, d, v, h => by
    rcases hn : v r with _ | n
    · rw [hn] at h
      simp only [List.getD_cons_zero, Nat.zero_sub] at h
      rw [← hn, update_eq_self] at h
      exact (ExecLe.pop_nil (by rw [st2_reg hr, hn]; rfl) h).mono (by simp)
    · rw [hn] at h
      have ih := btp_ex_sel hr cs d (update v r n) (by simpa [update_idem] using h)
      rw [← upd2_reg hr] at ih
      exact (ExecLe.pop_same (b := true) (s := List.replicate n true) (cn := c)
        (by rw [st2_reg hr, hn]; rfl) ih).cast rfl (by simp)

end Prim

/-! ## The tail of a literal -/

section Tail
variable {W O Q : Str}

/-- The tail commands of a clause with `κ` literals. -/
def btp_tCs (κ : ℕ) : List Cmd :=
  if κ = 3 then [.seq (emL [sep]) (.seq (btp_emR 9 [zero]) (emL [sep])),
    .seq (emL [sep]) (.seq (btp_emR 9 [zero]) (emL [sep, sep])), emL [sep]]
  else if κ = 2 then [emL [sep, sep], emL [sep]] else []

theorem btp_len_tCs (κ : ℕ) : (btp_tCs κ).length ≤ 3 := by
  unfold btp_tCs; split_ifs <;> simp

theorem btp_ex_tCs (κ t : ℕ) (v : ℕ → ℕ) (hv11 : v 11 = 0) (hv15 : v 15 = 0) (E : List SatSym) :
    ExecLe ((btp_tCs κ).getD t .skip) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ btp_tl κ (v 9) t)) v)) (9 * v 9 + 20) := by
  have hR := fun E => btp_ex_emR (W := W) (O := O) (Q := Q) (r := 9) (by norm_num) (by decide)
    (by decide) [zero] v hv11 hv15 E
  have hZ : (List.replicate (v 9) [zero]).flatten = btp_Z (v 9) := btp_flat_Z (v 9) 1 |>.trans
    (by rw [Nat.mul_one])
  unfold btp_tCs btp_tl
  by_cases h3 : κ = 3
  · simp only [h3, if_true]
    rcases t with _ | _ | _ | t
    · refine ((ex_emL [sep] E v).seq_norm ((hR _).seq_norm (ex_emL [sep] _ v))).cast ?_ ?_
      · simp [hZ]
      · simp; omega
    · refine ((ex_emL [sep] E v).seq_norm ((hR _).seq_norm (ex_emL [sep, sep] _ v))).cast ?_ ?_
      · simp [hZ]
      · simp; omega
    · exact (ex_emL [sep] E v).cast (by simp) (by simp)
    · exact (ExecLe.skip _).cast (by simp) (by omega)
  · by_cases h2 : κ = 2
    · simp only [h2, if_true, show (2 : ℕ) ≠ 3 by decide, if_false]
      rcases t with _ | _ | t
      · exact (ex_emL [sep, sep] E v).cast (by simp) (by simp)
      · exact (ex_emL [sep] E v).cast (by simp) (by simp)
      · exact (ExecLe.skip _).cast (by simp) (by omega)
    · simp only [h3, h2, if_false, List.getD_nil, List.append_nil]
      exact (ExecLe.skip _).mono (by omega)

/-- Print the tail for literal index `t` (register `13`). -/
def btp_tail (κ : ℕ) : Cmd :=
  .seq (copyVia 13 14 11) (.seq (btp_sel 14 (btp_tCs κ) .skip) (drain 14))

theorem btp_ex_tail (κ : ℕ) (L M j n D c p t : ℕ) (E : List SatSym) :
    ExecLe (btp_tail κ) (st2 W O Q (rv E) (btp_v L M j n D c p t 0))
      (.norm (st2 W O Q (rv (E ++ btp_tl κ D t)) (btp_v L M j n D c p t 0)))
      (7 * t + 9 * D + 32) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 13) (b := 14) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) (btp_v L M j n D c p t 0) rfl
  simp only [btp_v13, btp_v14, Nat.zero_add, btp_u14] at q1
  have q2 := btp_ex_tCs (W := W) (O := O) (Q := Q) κ t
    (btp_v L M j n D c p t (t - (btp_tCs κ).length)) rfl rfl E
  simp only [btp_v9] at q2
  have q2' := btp_ex_sel (W := W) (O := O) (Q := Q) (r := 14) (by norm_num) (btp_tCs κ) .skip
    (btp_v L M j n D c p t t) (by simpa using q2)
  have q3 := ex_drain_reg (W := W) (O := O) (Q := Q) (r := 14) (by norm_num)
    (rv (E ++ btp_tl κ D t)) (btp_v L M j n D c p t (t - (btp_tCs κ).length))
  simp only [btp_v14, btp_u14] at q3
  have := btp_len_tCs κ
  exact (q1.seq_norm (q2'.seq_norm q3)).cast rfl (by omega)

end Tail

/-! ## The literal scan -/

section Scan
variable {W O Q : Str}

/-- A literal `s` at position `p`: print its element and the tail; `p := p + 1`, `t := t + 1`. -/
def btp_litC (κ : ℕ) (s : SatSym) : Cmd :=
  .seq (emL (btp_Z (if s = pos then 1 else 2))) (.seq (btp_emR 12 (btp_Z 2))
    (.seq (btp_tail κ) (.seq (.push 13 true) (.push 12 true))))

theorem btp_ex_litC (κ : ℕ) (s : SatSym) (L M j n D c p t : ℕ) (E : List SatSym) :
    ExecLe (btp_litC κ s) (st2 W O Q (rv E) (btp_v L M j n D c p t 0))
      (.norm (st2 W O Q (rv (E ++ (btp_Z (if s = pos then 1 + 2 * p else 2 + 2 * p) ++
        btp_tl κ D t))) (btp_v L M j n D c (p + 1) (t + 1) 0)))
      (11 * p + 7 * t + 9 * D + 50) := by
  have q1 := ex_emL (W := W) (O := O) (Q := Q) (btp_Z (if s = pos then 1 else 2)) E
    (btp_v L M j n D c p t 0)
  have q2 := btp_ex_emR (W := W) (O := O) (Q := Q) (r := 12) (by norm_num) (by decide)
    (by decide) (btp_Z 2) (btp_v L M j n D c p t 0) rfl rfl
    (E ++ btp_Z (if s = pos then 1 else 2))
  have q3 := btp_ex_tail (W := W) (O := O) (Q := Q) κ L M j n D c p t
    (E ++ btp_Z (if s = pos then 1 else 2) ++ (List.replicate p (btp_Z 2)).flatten)
  have q4 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 13) (by norm_num)
    (rv (E ++ btp_Z (if s = pos then 1 else 2) ++ (List.replicate p (btp_Z 2)).flatten ++
      btp_tl κ D t)) (btp_v L M j n D c p t 0)
  have q5 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 12) (by norm_num)
    (rv (E ++ btp_Z (if s = pos then 1 else 2) ++ (List.replicate p (btp_Z 2)).flatten ++
      btp_tl κ D t)) (btp_v L M j n D c p (t + 1) 0)
  simp only [btp_v12, btp_v13, btp_u12, btp_u13] at q2 q4 q5
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))).cast ?_ ?_
  · congr 3
    rw [btp_flat_Z, List.append_assoc, List.append_assoc, ← List.append_assoc (btp_Z _),
      List.replicate_append_replicate]
    congr 3; split_ifs <;> omega
  · have : (if s = pos then 1 else 2) ≤ 2 := by split_ifs <;> omega
    simp only [btp_Z, List.length_replicate]; omega

/-- The scan body. -/
def btp_scB (κ : ℕ) : SatSym → Cmd
  | sep => .brk
  | zero => .push 12 true
  | s => btp_litC κ s

/-- Scan one clause on stack `3`. -/
def btp_scan (κ : ℕ) : Cmd := .loop (disp 3 (btp_scB κ))

theorem btp_ex_scan (κ : ℕ) (rest : List SatSym) (L M j n D c B : ℕ) (hD : D ≤ B) :
    ∀ (cl : List SatSym) (p t : ℕ) (E : List SatSym), sep ∉ cl → p + cl.length ≤ B → t ≤ p →
    ExecLe (btp_scan κ) (st2 W ((cl ++ sep :: rest).flatMap ic) Q (rv E) (btp_v L M j n D c p t 0))
      (.norm (st2 W (rest.flatMap ic) Q (rv (E ++ btp_tF κ D t (btp_lits p cl)))
        (btp_v L M j n D c (p + cl.length) (t + btp_cnt cl) 0)))
      ((cl.length + 1) * (27 * B + 52))
  | [], p, t, E, _, _, _ => by
    have := ex_disp (k := 3) (f := btp_scB κ) (s := sep) (Q' := rest.flatMap ic)
      (σ := st2 W (([] ++ sep :: rest).flatMap ic) Q (rv E) (btp_v L M j n D c p t 0)) (by simp)
      (by rw [upd2_3]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast (by simp [btp_lits, btp_tF, btp_cnt]) (by simp)
  | s :: r, p, t, E, hc, hB, ht => by
    have hs : s ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => hc (List.mem_cons_of_mem _ e)
    have hσ : st2 W (((s :: r) ++ sep :: rest).flatMap ic) Q (rv E) (btp_v L M j n D c p t 0) 3 =
        ic s ++ (r ++ sep :: rest).flatMap ic := by simp
    simp only [List.length_cons] at hB ⊢
    cases s with
    | sep => exact absurd rfl hs
    | zero =>
      have hb := ex_disp (f := btp_scB κ) hσ (by
        rw [upd2_3]; exact ex_push_reg (r := 12) (by norm_num) (rv E) (btp_v L M j n D c p t 0))
      have ih := btp_ex_scan κ rest L M j n D c B hD r (p + 1) t E hr (by omega) (by omega)
      simp only [btp_v12, btp_u12] at hb
      refine (ExecLe.loop_norm hb ih).cast ?_ (by nlinarith)
      simp [btp_lits, btp_cnt, Nat.add_assoc, Nat.add_comm 1]
    | pos =>
      have hb := ex_disp (f := btp_scB κ) hσ (by
        rw [upd2_3]; exact btp_ex_litC κ pos L M j n D c p t E)
      have ih := btp_ex_scan κ rest L M j n D c B hD r (p + 1) (t + 1)
        (E ++ (btp_Z (if pos = pos then 1 + 2 * p else 2 + 2 * p) ++ btp_tl κ D t)) hr (by omega) (by omega)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by nlinarith)
      simp [btp_lits, btp_cnt, btp_tF, Nat.add_assoc, Nat.add_comm 1]
    | neg =>
      have hb := ex_disp (f := btp_scB κ) hσ (by
        rw [upd2_3]; exact btp_ex_litC κ neg L M j n D c p t E)
      have ih := btp_ex_scan κ rest L M j n D c B hD r (p + 1) (t + 1)
        (E ++ (btp_Z (if neg = pos then 1 + 2 * p else 2 + 2 * p) ++ btp_tl κ D t)) hr (by omega) (by omega)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by nlinarith)
      simp [btp_lits, btp_cnt, btp_tF, Nat.add_assoc, Nat.add_comm 1]

end Scan

end Pnp.Karp.Between
