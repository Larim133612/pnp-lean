import Pnp.Karp.MinCutB
import Pnp.Karp.MaxCutProg
import Pnp.Karp.SubIsoProg

/-!
# The MINIMUM CUT INTO BOUNDED SETS transformer program, part 1: primitives and loops

Layout `st2` of `Pnp/Karp/CliqueGen.lean` (stack `4`: the rest of the input code, stack `1`:
the output).  Registers: `5` = `K`, `6` = `N = n + 1`, `7` = `N² - K`, `8` temporary,
`9` = `n`, `10` = row index `i`, `12` = row budget, `13` = counter of the padding rows.

* `mb_ex_repU`: repetition (`sip_rep`) with a changing state;
* `mb_ex_line`: print `s^(v a) sep`;
* `mb_ex_cntSep`: count the separators of stack `4` into register `6`;
* `mb_ex_scan`, `mb_ex_rowB`, `mb_ex_rows`: the complemented rows `hRow rows i`, `i < n`;
* `mb_ex_pos`: the rows `pos^i`, `n ≤ i < 2n + 2`.
-/

namespace Pnp.Karp.MinCutB

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso

/-! ## Registers -/

/-- The register map used by the program. -/
def mbpv (a5 a6 a7 a8 a9 a10 a12 a13 : ℕ) : ℕ → ℕ := fun j =>
  if j = 5 then a5 else if j = 6 then a6 else if j = 7 then a7 else if j = 8 then a8 else
  if j = 9 then a9 else if j = 10 then a10 else if j = 12 then a12 else if j = 13 then a13
  else 0

section Regs
variable {a5 a6 a7 a8 a9 a10 a12 a13 : ℕ}
@[simp] theorem mbpv_5 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 5 = a5 := rfl
@[simp] theorem mbpv_6 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 6 = a6 := rfl
@[simp] theorem mbpv_7 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 7 = a7 := rfl
@[simp] theorem mbpv_8 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 8 = a8 := rfl
@[simp] theorem mbpv_9 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 9 = a9 := rfl
@[simp] theorem mbpv_10 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 10 = a10 := rfl
@[simp] theorem mbpv_11 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 11 = 0 := rfl
@[simp] theorem mbpv_12 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 12 = a12 := rfl
@[simp] theorem mbpv_13 : mbpv a5 a6 a7 a8 a9 a10 a12 a13 13 = a13 := rfl

theorem mbpv_zero : (fun _ : ℕ => (0 : ℕ)) = mbpv 0 0 0 0 0 0 0 0 := by
  funext j; simp only [mbpv]; split_ifs <;> rfl

@[simp] theorem mbpv_u5 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 5 x =
    mbpv x a6 a7 a8 a9 a10 a12 a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u6 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 6 x =
    mbpv a5 x a7 a8 a9 a10 a12 a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u7 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 7 x =
    mbpv a5 a6 x a8 a9 a10 a12 a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u8 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 8 x =
    mbpv a5 a6 a7 x a9 a10 a12 a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u9 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 9 x =
    mbpv a5 a6 a7 a8 x a10 a12 a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u10 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 10 x =
    mbpv a5 a6 a7 a8 a9 x a12 a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u12 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 12 x =
    mbpv a5 a6 a7 a8 a9 a10 x a13 := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
@[simp] theorem mbpv_u13 (x : ℕ) : update (mbpv a5 a6 a7 a8 a9 a10 a12 a13) 13 x =
    mbpv a5 a6 a7 a8 a9 a10 a12 x := by
  funext j; simp only [mbpv, update_apply]; split_ifs <;> simp_all
end Regs

/-! ## Repetition with a changing state -/

theorem mb_ex_repU {r : ℕ} (c : Cmd) (m : ℕ) (B : ℕ → ℕ → Str) (T : ℕ)
    (hB : ∀ j ≤ m, B j r = List.replicate (m - j) true)
    (hc : ∀ j < m, ExecLe c (update (B j) r (List.replicate (m - j - 1) true))
      (.norm (B (j + 1))) T) :
    ExecLe (sip_rep r c) (B 0) (.norm (B m)) (m * (T + 1) + 2) := by
  suffices h : ∀ d j, j + d = m → ExecLe (sip_rep r c) (B j) (.norm (B m)) (d * (T + 1) + 2) from
    h m 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    obtain rfl : j = m := by omega
    exact (ExecLe.loop_brk (ExecLe.pop_nil (by rw [hB j le_rfl, Nat.sub_self]; rfl)
      (ExecLe.brk _))).cast rfl (by omega)
  | succ d ih =>
    intro j hj
    have hk : B j r = true :: List.replicate (m - j - 1) true := by
      rw [hB j (by omega), show m - j = (m - j - 1) + 1 by omega]; rfl
    have h1 : ExecLe (.pop r .brk c c) (B j) (.norm (B (j + 1))) (T + 1) :=
      ExecLe.pop_same hk (hc j (by omega))
    exact (ExecLe.loop_norm h1 (ih (j + 1) (by omega))).cast rfl (by rw [Nat.succ_mul]; omega)

/-! ## Lines -/

/-- Print `s^(v a) sep` (temporary register `t`). -/
def mb_line (a t : ℕ) (s : SatSym) : Cmd :=
  .seq (copyVia a t 11) (.seq (sip_rep t (emL [s])) (emL [sep]))

theorem mb_ex_line {W O Q : Str} {a t : ℕ} (ha : 5 ≤ a) (ht : 5 ≤ t) (hat : a ≠ t)
    (ha11 : a ≠ 11) (ht11 : t ≠ 11) (s : SatSym) (v : ℕ → ℕ) (h6 : v t = 0) (h11 : v 11 = 0)
    (E : List SatSym) :
    ExecLe (mb_line a t s) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ List.replicate (v a) s ++ [sep])) v)) (9 * v a + 9) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) ha ht hat ha11 ht11 (rv E) v h11
  rw [h6, Nat.zero_add] at q1
  have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := t) ht (emL [s]) [s] v 3
    (fun E m => (ex_emL [s] E _).cast rfl (by simp)) (v a) E
  have hv : update v t 0 = v := by rw [← h6]; exact update_eq_self _ _
  rw [hv, sip_flatten_single] at q2
  have q3 := ex_emL (W := W) (O := O) (Q := Q) [sep] (E ++ List.replicate (v a) s) v
  refine (q1.seq_norm (q2.seq_norm q3)).cast rfl ?_
  simp only [List.length_cons, List.length_nil]; omega

/-! ## Counting separators -/

def mb_cntB : SatSym → Cmd
  | sep => .push 6 true
  | zero => .skip
  | pos => .skip
  | neg => .skip

def mb_cntSep : Cmd := .loop (disp 4 mb_cntB)

/-- The number of separators. -/
def mb_nsep : List SatSym → ℕ
  | [] => 0
  | sep :: l => mb_nsep l + 1
  | zero :: l => mb_nsep l
  | pos :: l => mb_nsep l
  | neg :: l => mb_nsep l

theorem mb_nsep_append (l₁ l₂ : List SatSym) :
    mb_nsep (l₁ ++ l₂) = mb_nsep l₁ + mb_nsep l₂ := by
  induction l₁ with
  | nil => simp [mb_nsep]
  | cons s l ih => cases s <;> (simp [mb_nsep, ih]; try omega)

theorem mb_nsep_free : ∀ l : List SatSym, sep ∉ l → mb_nsep l = 0
  | [], _ => rfl
  | s :: l, h => by
    have hl := mb_nsep_free l (fun e => h (List.mem_cons_of_mem _ e))
    cases s <;> simp_all [mb_nsep]

theorem mb_nsep_rows : ∀ L : List (List SatSym), (∀ c ∈ L, sep ∉ c) →
    mb_nsep (L.flatMap (· ++ [sep])) = L.length
  | [], _ => rfl
  | c :: L, h => by
    rw [List.flatMap_cons, mb_nsep_append, mb_nsep_append, mb_nsep_free c (h c (by simp)),
      mb_nsep_rows L (fun c' hc' => h c' (by simp [hc']))]
    simp [mb_nsep]; omega

theorem mb_ex_cntSep (W O o : Str) : ∀ (l : List SatSym) (v : ℕ → ℕ),
    ExecLe mb_cntSep (st2 W O (l.flatMap ic) o v)
      (.norm (st2 W O [] o (update v 6 (v 6 + mb_nsep l)))) (3 * l.length + 2)
  | [], v => (ex_disp_nil rfl).cast (by simp [mb_nsep]) (by simp)
  | s :: l, v => by
    by_cases hs : s = sep
    · subst hs
      have hb : ExecLe (disp 4 mb_cntB) (st2 W O ((sep :: l).flatMap ic) o v)
          (.norm (st2 W O (l.flatMap ic) o (update v 6 (v 6 + 1)))) 3 :=
        ex_disp (s := sep) (Q' := l.flatMap ic) (by simp)
          (by rw [upd2_4]; exact ex_push_reg (by norm_num) o v)
      have ih := mb_ex_cntSep W O o l (update v 6 (v 6 + 1))
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp only [update_self, update_idem, mb_nsep]; congr 3; omega
    · have e1 : mb_cntB s = .skip := by cases s <;> simp_all [mb_cntB]
      have e2 : mb_nsep (s :: l) = mb_nsep l := by cases s <;> simp_all [mb_nsep]
      have hb : ExecLe (disp 4 mb_cntB) (st2 W O ((s :: l).flatMap ic) o v)
          (.norm (st2 W O (l.flatMap ic) o v)) 3 :=
        ex_disp (s := s) (Q' := l.flatMap ic) (by simp)
          (by rw [upd2_4, e1]; exact ExecLe.skip _)
      have ih := mb_ex_cntSep W O o l v
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      rw [e2]

/-! ## The complemented rows -/

/-- The complement symbol. -/
def mbf (s : SatSym) : SatSym := if s = pos then zero else pos

def mb_scB : SatSym → Cmd
  | sep => .brk
  | zero => .pop 12 .skip (emL [mbf zero]) (emL [mbf zero])
  | pos => .pop 12 .skip (emL [mbf pos]) (emL [mbf pos])
  | neg => .pop 12 .skip (emL [mbf neg]) (emL [mbf neg])

def mb_scan : Cmd := .loop (disp 4 mb_scB)

theorem mb_ex_scan {W O : Str} (rest : List SatSym) : ∀ (r E : List SatSym) (v : ℕ → ℕ),
    sep ∉ r →
    ExecLe mb_scan (st2 W O ((r ++ sep :: rest).flatMap ic) (rv E) v)
      (.norm (st2 W O (rest.flatMap ic) (rv (E ++ (r.take (v 12)).map mbf))
        (update v 12 (v 12 - r.length))))
      (6 * r.length + 3)
  | [], E, v, _ => by
    have := ex_disp (k := 4) (f := mb_scB) (s := sep) (Q' := rest.flatMap ic)
      (σ := st2 W O (([] ++ sep :: rest).flatMap ic) (rv E) v) (by simp)
      (by rw [upd2_4]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast (by simp) (by omega)
  | s :: r, E, v, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => h (List.mem_cons_of_mem _ e)
    have e : mb_scB s = .pop 12 .skip (emL [mbf s]) (emL [mbf s]) := by
      cases s <;> simp_all [mb_scB]
    rcases h12 : v 12 with _ | b
    · have hb : ExecLe (disp 4 mb_scB) (st2 W O ((s :: r ++ sep :: rest).flatMap ic) (rv E) v)
          (.norm (st2 W O ((r ++ sep :: rest).flatMap ic) (rv E) v)) 4 := by
        refine ex_disp (s := s) (Q' := (r ++ sep :: rest).flatMap ic) (by simp) ?_
        rw [upd2_4, e]
        exact ExecLe.pop_nil (by rw [st2_reg (by norm_num), h12]; rfl) (ExecLe.skip _)
      have ih := mb_ex_scan (W := W) (O := O) rest r E v hr
      rw [h12] at ih
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp
    · have hb : ExecLe (disp 4 mb_scB) (st2 W O ((s :: r ++ sep :: rest).flatMap ic) (rv E) v)
          (.norm (st2 W O ((r ++ sep :: rest).flatMap ic) (rv (E ++ [mbf s]))
            (update v 12 b))) 6 := by
        refine ex_disp (s := s) (Q' := (r ++ sep :: rest).flatMap ic) (by simp) ?_
        rw [upd2_4, e]
        refine ExecLe.pop_cons (b := true) (s := List.replicate b true)
          (by rw [st2_reg (by norm_num), h12]; rfl) ?_
        simp only [if_true]
        rw [upd2_reg (by norm_num)]
        exact ex_emL [mbf s] E (update v 12 b)
      have ih := mb_ex_scan (W := W) (O := O) rest r (E ++ [mbf s]) (update v 12 b) hr
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp [List.append_assoc]

/-- Row `i` of the complement for the input row `r`. -/
def mbRow (i : ℕ) (r : List SatSym) : List SatSym :=
  (List.range i).map fun j => if r.getD j zero = pos then zero else pos

theorem mbRow_eq : ∀ (r : List SatSym) (i : ℕ),
    mbRow i r = (r.take i).map mbf ++ List.replicate (i - r.length) pos
  | [], i => by
    simp only [mbRow, List.getD_nil, List.take_nil, List.map_nil, List.length_nil, Nat.sub_zero,
      List.nil_append]
    simp
  | s :: r, 0 => by simp [mbRow]
  | s :: r, i + 1 => by
    have ih := mbRow_eq r i
    simp only [mbRow] at ih
    simp only [mbRow, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons, List.length_cons,
      Nat.add_sub_add_right, List.cons_append, ih]
    rfl

def mb_rowB : Cmd :=
  .seq (copyVia 10 12 11) (.seq mb_scan (.seq (sip_rep 12 (emL [pos]))
    (.seq (emL [sep]) (.push 10 true))))

theorem mb_ex_rowB {W O : Str} (r rest E : List SatSym) (v : ℕ → ℕ) (hr : sep ∉ r)
    (h12 : v 12 = 0) (h11 : v 11 = 0) :
    ExecLe mb_rowB (st2 W O ((r ++ sep :: rest).flatMap ic) (rv E) v)
      (.norm (st2 W O (rest.flatMap ic) (rv (E ++ mbRow (v 10) r ++ [sep]))
        (update v 10 (v 10 + 1))))
      (9 * v 10 + 6 * r.length + 16) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := (r ++ sep :: rest).flatMap ic) (a := 10)
    (b := 12) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (rv E) v h11
  rw [h12, Nat.zero_add] at q1
  have q2 := mb_ex_scan (W := W) (O := O) rest r E (update v 12 (v 10)) hr
  rw [update_self, update_idem] at q2
  have q3 := sip_ex_rep (W := W) (O := O) (Q := rest.flatMap ic) (r := 12) (by norm_num)
    (emL [pos]) [pos] v 3 (fun E m => (ex_emL [pos] E _).cast rfl (by simp)) (v 10 - r.length)
    (E ++ (r.take (v 10)).map mbf)
  have hv : update v 12 0 = v := by rw [← h12]; exact update_eq_self _ _
  rw [hv, sip_flatten_single] at q3
  have q4 := ex_emL (W := W) (O := O) (Q := rest.flatMap ic) [sep]
    (E ++ (r.take (v 10)).map mbf ++ List.replicate (v 10 - r.length) pos) v
  have q5 := ex_push_reg (W := W) (O := O) (Q := rest.flatMap ic) (r := 10) (by norm_num)
    (rv (E ++ (r.take (v 10)).map mbf ++ List.replicate (v 10 - r.length) pos ++ [sep])) v
  refine (q1.seq_norm (q2.seq_norm (q3.seq_norm (q4.seq_norm q5)))).cast ?_ ?_
  · rw [mbRow_eq]; simp [List.append_assoc]
  · simp only [List.length_cons, List.length_nil]
    have : v 10 - r.length ≤ v 10 := Nat.sub_le _ _
    omega

def mb_rows : Cmd :=
  .loop (.pop 4 .brk (.seq (.push 4 false) mb_rowB) (.seq (.push 4 true) mb_rowB))

/-- The complemented rows `i, i + 1, …` for the input rows `rs`. -/
def mbOut : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | i, r :: rs => mbRow i r ++ [sep] ++ mbOut (i + 1) rs

theorem mb_ex_rows {W O : Str} (M : ℕ) : ∀ (rs : List (List SatSym)) (E : List SatSym)
    (v : ℕ → ℕ), (∀ r ∈ rs, sep ∉ r) → v 12 = 0 → v 11 = 0 → v 10 + rs.length ≤ M →
    ExecLe mb_rows (st2 W O ((rs.flatMap (· ++ [sep])).flatMap ic) (rv E) v)
      (.norm (st2 W O [] (rv (E ++ mbOut (v 10) rs)) (update v 10 (v 10 + rs.length))))
      (rs.length * (9 * M + 20) + 6 * (rs.flatMap (· ++ [sep])).length + 2)
  | [], E, v, _, _, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp) (ExecLe.brk _))).cast (by simp [mbOut]) (by simp)
  | r :: rs, E, v, hs, h12, h11, hM => by
    have hr : sep ∉ r := hs r (by simp)
    have hQe : ((r :: rs).flatMap (· ++ [sep])).flatMap ic =
        (r ++ sep :: rs.flatMap (· ++ [sep])).flatMap ic := by simp
    obtain ⟨b, Q', hb⟩ : ∃ b Q', ((r :: rs).flatMap (· ++ [sep])).flatMap ic = b :: Q' := by
      rw [hQe]
      rcases r with _ | ⟨s, r⟩
      · exact ⟨false, _, rfl⟩
      · cases s <;> exact ⟨_, _, rfl⟩
    have m1 := mb_ex_rowB (W := W) (O := O) r (rs.flatMap (· ++ [sep])) E v hr h12 h11
    rw [← hQe] at m1
    have q0 : ExecLe (.push 4 b) (update (st2 W O (((r :: rs).flatMap (· ++ [sep])).flatMap ic)
        (rv E) v) 4 Q') (.norm (st2 W O (((r :: rs).flatMap (· ++ [sep])).flatMap ic) (rv E) v))
        1 :=
      (ExecLe.push 4 b _).cast (by rw [update_self, update_idem, ← hb, upd2_4]) le_rfl
    have hbody := q0.seq_norm (d := mb_rowB) m1
    have hpop : ExecLe (.pop 4 .brk (.seq (.push 4 false) mb_rowB) (.seq (.push 4 true) mb_rowB))
        (st2 W O (((r :: rs).flatMap (· ++ [sep])).flatMap ic) (rv E) v)
        (.norm (st2 W O ((rs.flatMap (· ++ [sep])).flatMap ic) (rv (E ++ mbRow (v 10) r ++ [sep]))
          (update v 10 (v 10 + 1)))) (1 + (9 * v 10 + 6 * r.length + 16) + 1) :=
      ExecLe.pop_cons (b := b) (s := Q') (by rw [st2_4]; exact hb) (by cases b <;> exact hbody)
    have ih := mb_ex_rows (W := W) (O := O) M rs (E ++ mbRow (v 10) r ++ [sep]) (update v 10 (v 10 + 1))
      (fun r' h => hs r' (by simp [h])) (by simp [h12]) (by simp [h11])
      (by simp only [List.length_cons] at hM; simp; omega)
    refine (ExecLe.loop_norm hpop ih).cast ?_ ?_
    · simp only [update_self, update_idem, mbOut, List.append_assoc, List.length_cons]
      rw [show v 10 + 1 + rs.length = v 10 + (rs.length + 1) by omega]
    · simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.succ_mul] at hM ⊢
      omega

theorem mbOut_eq : ∀ (rs : List (List SatSym)) (i : ℕ),
    mbOut i rs = ((List.range rs.length).map fun k => mbRow (i + k) (rs.getD k [])).flatMap
      (· ++ [sep])
  | [], _ => rfl
  | r :: rs, i => by
    rw [mbOut, mbOut_eq rs (i + 1), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.flatMap_cons, List.map_map]
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero,
      List.append_assoc]
    congr 3
    refine List.map_congr_left (fun k _ => ?_)
    congr 1; omega

/-! ## The padding rows -/

def mb_posB : Cmd := .seq (mb_line 10 8 pos) (.push 10 true)

def mb_pos : Cmd := .seq (copyVia 6 13 11) (.seq (.push 13 true) (sip_rep 13 mb_posB))

/-- The rows `pos^(n + k)`, `k < j`. -/
def mbPos (n j : ℕ) : List SatSym :=
  ((List.range j).map fun k => List.replicate (n + k) pos).flatMap (· ++ [sep])

theorem mbPos_succ (n j : ℕ) :
    mbPos n (j + 1) = mbPos n j ++ (List.replicate (n + j) pos ++ [sep]) := by
  simp [mbPos, List.range_succ]

theorem mb_ex_pos {W O Q : Str} (E : List SatSym) (a5 a7 a9 n : ℕ) :
    ExecLe mb_pos (st2 W O Q (rv E) (mbpv a5 (n + 1) a7 0 a9 n 0 0))
      (.norm (st2 W O Q (rv (E ++ mbPos n (n + 2))) (mbpv a5 (n + 1) a7 0 a9 (n + (n + 2)) 0 0)))
      (5 * (n + 1) + 4 + 1 + ((n + 2) * (9 * (2 * n + 2) + 10 + 1) + 2)) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 6) (b := 13) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (rv E) (mbpv a5 (n + 1) a7 0 a9 n 0 0) rfl
  simp only [mbpv_u13, mbpv_13, mbpv_6, Nat.zero_add] at q1
  have q2 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 13) (by norm_num) (rv E)
    (mbpv a5 (n + 1) a7 0 a9 n 0 (n + 1))
  simp only [mbpv_u13, mbpv_13] at q2
  have q3 := mb_ex_repU (r := 13) mb_posB (n + 2)
    (fun j => st2 W O Q (rv (E ++ mbPos n j)) (mbpv a5 (n + 1) a7 0 a9 (n + j) 0 (n + 2 - j)))
    (9 * (2 * n + 2) + 10)
    (fun j _ => by rw [st2_reg (by norm_num)]; rfl)
    (fun j hj => by
      rw [upd2_reg (by norm_num), mbpv_u13]
      have l1 := mb_ex_line (W := W) (O := O) (Q := Q) (a := 10) (t := 8) (by norm_num)
        (by norm_num) (by decide) (by decide) (by decide) pos
        (mbpv a5 (n + 1) a7 0 a9 (n + j) 0 (n + 2 - j - 1)) rfl rfl (E ++ mbPos n j)
      have l2 := ex_push_reg (W := W) (O := O) (Q := Q) (r := 10) (by norm_num)
        (rv (E ++ mbPos n j ++ List.replicate (n + j) pos ++ [sep]))
        (mbpv a5 (n + 1) a7 0 a9 (n + j) 0 (n + 2 - j - 1))
      refine (l1.seq_norm l2).cast ?_ ?_
      · simp only [mbpv_u10, mbpv_10, mbPos_succ, List.append_assoc]
        rw [show n + 2 - j - 1 = n + 2 - (j + 1) by omega, show n + j + 1 = n + (j + 1) by omega]
      · simp only [mbpv_10]; omega)
  simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at q3
  have e0 : mbPos n 0 = [] := rfl
  rw [e0, List.append_nil] at q3
  exact (q1.seq_norm (q2.seq_norm q3)).cast rfl (by omega)

end Pnp.Karp.MinCutB
