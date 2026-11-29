import Pnp.Karp.KMedian
import Pnp.Karp.DomSetNP

/-!
# K-CENTER / K-MEDIAN ∈ NP: frame lemma and the extended stack layout

* `kcv_ok M c`: the command `c` only uses stacks `< M` (and no calls);
* `kcv_exec_glue`: such a command runs the same way when the stacks `≥ M` are replaced;
* `kcv_st`: the DOMINATING SET layout `dsv_st` (stacks `0, 3, …, 10`) extended by the stacks
  `11` (round counter `G`), `12` (K-median budget `H`) and `13` (output flags `I`);
* `kcv_frame`: the verifier lemmas of `Pnp/Karp/DomSetVer.lean` transfer to `kcv_st`;
* `kcv_lyL m`, `kcv_ex_ly`: the layer pass over the rows: for every row `v` it pushes the flag
  `D_v ∨ E_v ∨ (row v hits V)` onto stack `13` (`kcv_lay`), keeping `V` and pushing one mark per
  row onto the budget stack `6`; for K-median (`m = true`) every `false` bit of `E` pops one
  unit of the budget `H` (stack `12`, halt `false` when empty; `kcv_cost`).
-/

namespace Pnp.Karp.KCenter

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## Frame lemma -/

/-- The command uses only stacks `< M` and no calls. -/
def kcv_ok (M : ℕ) : Cmd → Bool
  | .push k _ => decide (k < M)
  | .pop k cn cf ct => decide (k < M) && kcv_ok M cn && kcv_ok M cf && kcv_ok M ct
  | .seq c d => kcv_ok M c && kcv_ok M d
  | .skip => true
  | .halt _ => true
  | .loop c => kcv_ok M c
  | .brk => true
  | .call _ _ _ _ => false

/-- The stacks `< M` of `σ`, the others of `X`. -/
def kcv_glue (M : ℕ) (σ X : ℕ → Str) : ℕ → Str := fun j => if j < M then σ j else X j

def kcv_gres (M : ℕ) (X : ℕ → Str) : Res → Res
  | .norm σ => .norm (kcv_glue M σ X)
  | .brk σ => .brk (kcv_glue M σ X)
  | .halt b => .halt b

theorem kcv_glue_update (M : ℕ) (σ X : ℕ → Str) {k : ℕ} (hk : k < M) (s : Str) :
    update (kcv_glue M σ X) k s = kcv_glue M (update σ k s) X := by
  funext j
  simp only [kcv_glue, update_apply]
  split_ifs <;> simp_all

theorem kcv_exec_glue (M : ℕ) (X : ℕ → Str) {c : Cmd} {σ : ℕ → Str} {r : Res} {t : ℕ}
    (h : Exec c σ r t) : kcv_ok M c = true → Exec c (kcv_glue M σ X) (kcv_gres M X r) t := by
  induction h with
  | push k b σ =>
    intro hc
    simp only [kcv_ok, decide_eq_true_eq] at hc
    have := Exec.push k b (kcv_glue M σ X)
    rw [kcv_glue_update M σ X hc] at this
    simpa [kcv_gres, kcv_glue, hc] using this
  | @pop_nil k cn cf ct σ r t hk _ ih =>
    intro hc
    simp only [kcv_ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact Exec.pop_nil (by simp [kcv_glue, hc.1.1.1, hk]) (ih hc.1.1.2)
  | @pop_cons k cn cf ct σ b s r t hk _ ih =>
    intro hc
    simp only [kcv_ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine Exec.pop_cons (b := b) (s := s) (by simp [kcv_glue, hc.1.1.1, hk]) ?_
    rw [kcv_glue_update M σ X hc.1.1.1]
    cases b
    · exact ih hc.1.2
    · exact ih hc.2
  | seq_norm _ _ ih1 ih2 =>
    intro hc
    simp only [kcv_ok, Bool.and_eq_true] at hc
    exact Exec.seq_norm (ih1 hc.1) (ih2 hc.2)
  | seq_brk _ ih =>
    intro hc
    simp only [kcv_ok, Bool.and_eq_true] at hc
    exact Exec.seq_brk (ih hc.1)
  | seq_halt _ ih =>
    intro hc
    simp only [kcv_ok, Bool.and_eq_true] at hc
    exact Exec.seq_halt (ih hc.1)
  | skip σ => intro; exact Exec.skip _
  | halt b σ => intro; exact Exec.halt b _
  | brk σ => intro; exact Exec.brk _
  | loop_norm _ _ ih1 ih2 =>
    intro hc
    exact Exec.loop_norm (ih1 hc) (ih2 hc)
  | loop_brk _ ih => intro hc; exact Exec.loop_brk (ih hc)
  | loop_halt _ ih => intro hc; exact Exec.loop_halt (ih hc)
  | call => intro hc; simp [kcv_ok] at hc

theorem kcv_execLe_glue (M : ℕ) (X : ℕ → Str) {c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h : ExecLe c σ r T) (hc : kcv_ok M c = true) :
    ExecLe c (kcv_glue M σ X) (kcv_gres M X r) T := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, kcv_exec_glue M X h hc⟩


/-! ## The extended layout -/

/-- The stacks `11`, `12`, `13`. -/
def kcv_X (G H I : Str) : ℕ → Str := fun j =>
  if j = 11 then G else if j = 12 then H else if j = 13 then I else []

/-- The stacks of the verifier: `dsv_st` on the stacks `< 11`, then `G`, `H`, `I`. -/
def kcv_st (R Q V W K C D E F G H I : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 4 then V else if j = 5 then W else
  if j = 6 then K else if j = 7 then C else if j = 8 then D else if j = 9 then E else
  if j = 10 then F else if j = 11 then G else if j = 12 then H else if j = 13 then I else []

theorem kcv_st_glue (R Q V W K C D E F G H I : Str) :
    kcv_glue 11 (dsv_st R Q V W K C D E F) (kcv_X G H I) = kcv_st R Q V W K C D E F G H I := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
  | j + 14 =>
    have h1 : ¬ j + 14 < 11 := by omega
    unfold kcv_glue kcv_X kcv_st
    rw [if_neg h1]
    repeat rw [if_neg (by omega)]

local macro "kcv_stx" : tactic =>
  `(tactic| (funext j; simp only [kcv_st, update_apply]; split_ifs <;> simp_all))

section St
variable {R Q V W K C D E F G H I : Str}

@[simp] theorem kcv_st_0 : kcv_st R Q V W K C D E F G H I 0 = R := rfl
@[simp] theorem kcv_st_3 : kcv_st R Q V W K C D E F G H I 3 = Q := rfl
@[simp] theorem kcv_st_4 : kcv_st R Q V W K C D E F G H I 4 = V := rfl
@[simp] theorem kcv_st_5 : kcv_st R Q V W K C D E F G H I 5 = W := rfl
@[simp] theorem kcv_st_6 : kcv_st R Q V W K C D E F G H I 6 = K := rfl
@[simp] theorem kcv_st_7 : kcv_st R Q V W K C D E F G H I 7 = C := rfl
@[simp] theorem kcv_st_8 : kcv_st R Q V W K C D E F G H I 8 = D := rfl
@[simp] theorem kcv_st_9 : kcv_st R Q V W K C D E F G H I 9 = E := rfl
@[simp] theorem kcv_st_10 : kcv_st R Q V W K C D E F G H I 10 = F := rfl
@[simp] theorem kcv_st_11 : kcv_st R Q V W K C D E F G H I 11 = G := rfl
@[simp] theorem kcv_st_12 : kcv_st R Q V W K C D E F G H I 12 = H := rfl
@[simp] theorem kcv_st_13 : kcv_st R Q V W K C D E F G H I 13 = I := rfl
@[simp] theorem kcv_st_1 : kcv_st R Q V W K C D E F G H I 1 = [] := rfl
@[simp] theorem kcv_st_2 : kcv_st R Q V W K C D E F G H I 2 = [] := rfl
@[simp] theorem kcv_u0 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 0 X = kcv_st X Q V W K C D E F G H I := by
  funext j; by_cases h : j = 0 <;> simp [kcv_st, h]
@[simp] theorem kcv_u3 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 3 X = kcv_st R X V W K C D E F G H I := by
  funext j; by_cases h : j = 3 <;> simp [kcv_st, h]
@[simp] theorem kcv_u4 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 4 X = kcv_st R Q X W K C D E F G H I := by
  funext j; by_cases h : j = 4 <;> simp [kcv_st, h]
@[simp] theorem kcv_u5 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 5 X = kcv_st R Q V X K C D E F G H I := by
  funext j; by_cases h : j = 5 <;> simp [kcv_st, h]
@[simp] theorem kcv_u6 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 6 X = kcv_st R Q V W X C D E F G H I := by
  funext j; by_cases h : j = 6 <;> simp [kcv_st, h]
@[simp] theorem kcv_u7 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 7 X = kcv_st R Q V W K X D E F G H I := by
  funext j; by_cases h : j = 7 <;> simp [kcv_st, h]
@[simp] theorem kcv_u8 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 8 X = kcv_st R Q V W K C X E F G H I := by
  funext j; by_cases h : j = 8 <;> simp [kcv_st, h]
@[simp] theorem kcv_u9 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 9 X = kcv_st R Q V W K C D X F G H I := by
  funext j; by_cases h : j = 9 <;> simp [kcv_st, h]
@[simp] theorem kcv_u10 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 10 X = kcv_st R Q V W K C D E X G H I := by
  funext j; by_cases h : j = 10 <;> simp [kcv_st, h]
@[simp] theorem kcv_u11 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 11 X = kcv_st R Q V W K C D E F X H I := by
  funext j; by_cases h : j = 11 <;> simp [kcv_st, h]
@[simp] theorem kcv_u12 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 12 X = kcv_st R Q V W K C D E F G X I := by
  funext j; by_cases h : j = 12 <;> simp [kcv_st, h]
@[simp] theorem kcv_u13 (X : Str) :
    update (kcv_st R Q V W K C D E F G H I) 13 X = kcv_st R Q V W K C D E F G H X := by
  funext j; by_cases h : j = 13 <;> simp [kcv_st, h]
@[simp] theorem kcv_u2 : update (kcv_st R Q V W K C D E F G H I) 2 [] = kcv_st R Q V W K C D E F G H I := by
  funext j; by_cases h : j = 2 <;> simp [kcv_st, h]
end St

theorem kcv_frame {c : Cmd} (hc : kcv_ok 11 c = true) {R Q V W K C D E F : Str} (G H I : Str)
    {r : Res} {T : ℕ} (h : ExecLe c (dsv_st R Q V W K C D E F) r T) :
    ExecLe c (kcv_st R Q V W K C D E F G H I) (kcv_gres 11 (kcv_X G H I) r) T :=
  kcv_st_glue R Q V W K C D E F G H I ▸ kcv_execLe_glue 11 _ h hc

theorem kcv_frameN {c : Cmd} (hc : kcv_ok 11 c = true) {R Q V W K C D E F : Str} (G H I : Str)
    {R' Q' V' W' K' C' D' E' F' : Str} {T : ℕ}
    (h : ExecLe c (dsv_st R Q V W K C D E F) (.norm (dsv_st R' Q' V' W' K' C' D' E' F')) T) :
    ExecLe c (kcv_st R Q V W K C D E F G H I)
      (.norm (kcv_st R' Q' V' W' K' C' D' E' F' G H I)) T := by
  have := kcv_frame hc G H I h
  simp only [kcv_gres, kcv_st_glue] at this
  exact this

theorem kcv_frameH {c : Cmd} (hc : kcv_ok 11 c = true) {R Q V W K C D E F : Str} (G H I : Str)
    {b : Bool} {T : ℕ} (h : ExecLe c (dsv_st R Q V W K C D E F) (.halt b) T) :
    ExecLe c (kcv_st R Q V W K C D E F G H I) (.halt b) T :=
  kcv_frame hc G H I h

/-! ## One row of a layer -/

/-- At the `sep` of a row: push the flag onto stack `13` (and clear it), leave the row loop. -/
def kcv_lrS : Cmd :=
  .pop 10 (.seq (.push 13 false) .brk) (.seq (.push 13 true) .brk) (.seq (.push 13 true) .brk)

def kcv_lrB : Cmd :=
  .pop 3 (.halt false) (.pop 3 (.halt false) kcv_lrS dsv_rZ) (.pop 3 (.halt false) dsv_rP dsv_rZ)

def kcv_lrL : Cmd := .loop kcv_lrB

theorem kcv_sel_eq {s : SatSym} (hs : s ≠ sep) :
    hsv_sel s kcv_lrS dsv_rZ dsv_rP dsv_rZ = hsv_sel s dsv_rS dsv_rZ dsv_rP dsv_rZ := by
  cases s <;> first | exact absurd rfl hs | rfl

theorem kcv_ok_sel (s : SatSym) : kcv_ok 11 (hsv_sel s dsv_rS dsv_rZ dsv_rP dsv_rZ) = true := by
  cases s <;> decide

theorem kcv_ex_lrS (R Q V W K C D E G H I : Str) (f : Bool) :
    ExecLe kcv_lrS (kcv_st R Q V W K C D E (hsv_F f) G H I)
      (.brk (kcv_st R Q V W K C D E [] G H (f :: I))) 3 := by
  cases f
  · have := ExecLe.push 13 false (kcv_st R Q V W K C D E [] G H I)
    rw [kcv_st_13, kcv_u13] at this
    exact (ExecLe.pop_nil rfl (this.seq_norm (ExecLe.brk _))).cast rfl le_rfl
  · have := ExecLe.push 13 true (kcv_st R Q V W K C D E [] G H I)
    rw [kcv_st_13, kcv_u13] at this
    exact (ExecLe.pop_cons (b := true) (s := []) rfl
      (by rw [kcv_u10]; exact this.seq_norm (ExecLe.brk _))).cast rfl le_rfl

theorem kcv_ex_row (R Q' K C D E G H : Str) :
    ∀ (r : List SatSym) (V W : Str) (f : Bool) (I : Str), sep ∉ r →
    ExecLe kcv_lrL (kcv_st R (r.flatMap ic ++ false :: false :: Q') V W K C D E (hsv_F f) G H I)
      (.norm (kcv_st R Q' (V.drop r.length) ((V.take r.length).reverse ++ W) K C D E [] G H
        ((f || hsv_hit r V) :: I)))
      (6 * r.length + 6)
  | [], V, W, f, I, _ => by
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) (cZ := dsv_rZ) (cP := dsv_rP)
      (cN := dsv_rZ) (cS := kcv_lrS) (Q := Q') sep
      (σ := kcv_st R (false :: false :: Q') V W K C D E (hsv_F f) G H I) rfl
      (by rw [kcv_u3]; exact kcv_ex_lrS R Q' V W K C D E G H I f)
    exact (ExecLe.loop_brk hb).cast (by cases V <;> simp [hsv_hit]) (by simp)
  | s :: r, [], W, f, I, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := kcv_ex_row R Q' K C D E G H r [] W f I (fun e => hr (List.mem_cons_of_mem _ e))
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) s
      (Q := r.flatMap ic ++ false :: false :: Q')
      (σ := kcv_st R ((s :: r).flatMap ic ++ false :: false :: Q') [] W K C D E (hsv_F f) G H I)
      (by simp) (by
        rw [kcv_u3, kcv_sel_eq hs]
        exact kcv_frameN (kcv_ok_sel s) G H I (dsv_ex_sym_nil R _ W K C D E (hsv_F f) hs))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [hsv_hit]
  | s :: r, v :: V, W, f, I, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := kcv_ex_row R Q' K C D E G H r V (v :: W) (f || (v && decide (s = pos))) I
      (fun e => hr (List.mem_cons_of_mem _ e))
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) s
      (Q := r.flatMap ic ++ false :: false :: Q')
      (σ := kcv_st R ((s :: r).flatMap ic ++ false :: false :: Q') (v :: V) W K C D E
        (hsv_F f) G H I) (by simp) (by
        rw [kcv_u3, kcv_sel_eq hs]
        exact kcv_frameN (kcv_ok_sel s) G H I (dsv_ex_sym R _ W K C D E v V f hs))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [hsv_hit, Bool.or_assoc, List.length_cons, List.drop_succ_cons,
      List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## The per-row cost (K-median) -/

/-- The cost charged to the budget `H` for the first `n` bits of `E`: their number of `false`
bits for K-median (`m = true`), nothing for K-center. -/
def kcv_cost (m : Bool) (n : ℕ) (E : Str) : ℕ := if m then (E.take n).count false else 0

theorem kcv_cost_succ (m : Bool) (n : ℕ) (E : Str) :
    kcv_cost m (n + 1) E = kcv_cost m 1 E + kcv_cost m n E.tail := by
  cases m
  · simp [kcv_cost]
  · rcases E with _ | ⟨e, E⟩
    · simp [kcv_cost]
    · simp [kcv_cost, List.take_succ_cons, List.count_cons]; omega

/-- Second flag step: `E_v` (and for K-median a budget unit for a `false` bit). -/
def kcv_eS : Bool → Cmd
  | false => dsv_fE
  | true => .pop 9 .skip (.pop 12 (.halt false) .skip .skip) dsv_setF

theorem kcv_ex_eS (m : Bool) (R Q V W K C D E G H I : Str) (f : Bool) :
    ExecLe (kcv_eS m) (kcv_st R Q V W K C D E (hsv_F f) G H I)
      (if kcv_cost m 1 E ≤ H.length then
        .norm (kcv_st R Q V W K C D E.tail (hsv_F (f || E.headD false)) G
          (H.drop (kcv_cost m 1 E)) I)
      else .halt false) 3 := by
  cases m
  · have := kcv_frameN (by decide) G H I (dsv_ex_fE R Q V W K C D E f)
    simpa [kcv_cost, kcv_eS] using this
  · rcases E with _ | ⟨_ | _, E⟩
    · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [kcv_cost]) (by omega)
    · rcases H with _ | ⟨h, H⟩
      · exact (ExecLe.pop_cons (b := false) (s := E) rfl (by
          rw [kcv_u9]; exact ExecLe.pop_nil rfl (ExecLe.halt false _))).cast
          (by simp [kcv_cost]) le_rfl
      · refine (ExecLe.pop_cons (b := false) (s := E) rfl (by
          rw [kcv_u9]
          exact ExecLe.pop_cons (b := h) (s := H) rfl (by
            rw [kcv_u12]; cases h <;> exact ExecLe.skip _))).cast ?_ le_rfl
        simp [kcv_cost]
    · have := kcv_frameN (by decide) G H I (dsv_ex_setF R Q V W K C D (true :: E) f)
      exact (ExecLe.pop_cons (b := true) (s := E) rfl (by
        rw [kcv_u9]
        exact (kcv_frameN (by decide) G H I (dsv_ex_setF R Q V W K C D E f)))).cast
        (by simp [kcv_cost]) le_rfl

/-! ## A layer: one pass over the rows -/

/-- What a layer computes: for every row `v`, `D_v ∨ E_v ∨` (row `v` hits `V`). -/
def kcv_lay (V : Str) : List (List SatSym) → Str → Str → Str
  | [], _, _ => []
  | r :: rows, D, E =>
      (D.headD false || E.headD false || hsv_hit r V) :: kcv_lay V rows D.tail E.tail

theorem kcv_lay_length (V : Str) : ∀ (rows : List (List SatSym)) (D E : Str),
    (kcv_lay V rows D E).length = rows.length
  | [], _, _ => rfl
  | _ :: rows, D, E => by simp [kcv_lay, kcv_lay_length V rows]

def kcv_row (m : Bool) : Cmd :=
  .seq dsv_fD (.seq (kcv_eS m) (.seq kcv_lrL (.seq (move 5 4) (.push 6 true))))

def kcv_lyB (m : Bool) : Cmd :=
  .pop 3 .brk (.seq (.push 3 false) (kcv_row m)) (.seq (.push 3 true) (kcv_row m))

def kcv_lyL (m : Bool) : Cmd := .loop (kcv_lyB m)

theorem kcv_ex_rowc (m : Bool) (R V C G Q' : Str) (r : List SatSym) (hr : sep ∉ r)
    (K D E H I : Str) :
    ExecLe (kcv_row m) (kcv_st R (r.flatMap ic ++ false :: false :: Q') V [] K C D E [] G H I)
      (if kcv_cost m 1 E ≤ H.length then
        .norm (kcv_st R Q' V [] (true :: K) C D.tail E.tail [] G (H.drop (kcv_cost m 1 E))
          ((D.headD false || E.headD false || hsv_hit r V) :: I))
      else .halt false) (8 * r.length + 15) := by
  have h1 := kcv_frameN (by decide) G H I
    (dsv_ex_fD R (r.flatMap ic ++ false :: false :: Q') V [] K C D E false)
  have h2 := kcv_ex_eS m R (r.flatMap ic ++ false :: false :: Q') V [] K C D.tail E G H I
    (false || D.headD false)
  by_cases hc : kcv_cost m 1 E ≤ H.length
  · rw [if_pos hc] at h2 ⊢
    have h3 := kcv_ex_row R Q' K C D.tail E.tail G (H.drop (kcv_cost m 1 E)) r V []
      ((false || D.headD false) || E.headD false) I hr
    have hM := exec_move (a := 5) (b := 4) (by decide) ((V.take r.length).reverse)
      (kcv_st R Q' (V.drop r.length) ((V.take r.length).reverse) K C D.tail E.tail [] G
        (H.drop (kcv_cost m 1 E)) ((D.headD false || E.headD false || hsv_hit r V) :: I)) rfl
    simp only [kcv_u5, kcv_u4, kcv_st_4, List.reverse_reverse, List.take_append_drop] at hM
    have hP := ExecLe.push 6 true (kcv_st R Q' V [] K C D.tail E.tail [] G
        (H.drop (kcv_cost m 1 E)) ((D.headD false || E.headD false || hsv_hit r V) :: I))
    rw [kcv_st_6, kcv_u6] at hP
    simp only [Bool.false_or, List.append_nil] at h1 h2 h3
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm ((ExecLe.of hM).seq_norm hP)))).cast rfl ?_
    have : (V.take r.length).length ≤ r.length := by simp
    simp only [List.length_reverse]; omega
  · rw [if_neg hc] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

theorem kcv_ex_ly (m : Bool) (R V C G : Str) : ∀ (rows : List (List SatSym)) (K D E H I : Str),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe (kcv_lyL m) (kcv_st R (enc rows) V [] K C D E [] G H I)
      (if kcv_cost m rows.length E ≤ H.length then
        .norm (kcv_st R [] V [] (List.replicate rows.length true ++ K) C (D.drop rows.length)
          (E.drop rows.length) [] G (H.drop (kcv_cost m rows.length E))
          ((kcv_lay V rows D E).reverse ++ I))
      else .halt false)
      (8 * (rows.map List.length).sum + 17 * rows.length + 2)
  | [], K, D, E, H, I, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast ?_ (by simp)
    simp [kcv_cost, kcv_lay, enc]
  | r :: rows, K, D, E, H, I, hrows => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r' ∈ rows, sep ∉ r' := fun r' h => hrows r' (by simp [h])
    obtain ⟨b0, s0, hbs⟩ : ∃ b s, r.flatMap ic ++ false :: false :: enc rows = b :: s :=
      List.exists_cons_of_ne_nil (by simp)
    have h1 := kcv_ex_rowc m R V C G (enc rows) r hr K D E H I
    rw [List.length_cons, kcv_cost_succ]
    by_cases hc : kcv_cost m 1 E ≤ H.length
    · rw [if_pos hc] at h1
      have ih := kcv_ex_ly m R V C G rows (true :: K) D.tail E.tail (H.drop (kcv_cost m 1 E))
        ((D.headD false || E.headD false || hsv_hit r V) :: I) hrs
      have hb : ExecLe (kcv_lyB m) (kcv_st R (enc (r :: rows)) V [] K C D E [] G H I) _ _ :=
        dsv_peek (by rw [kcv_st_3, enc_cons]; exact hbs) (by rw [enc_cons]; exact h1)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; ring_nf; omega)
      simp only [List.length_drop, List.drop_drop]
      by_cases hc2 : kcv_cost m rows.length E.tail ≤ H.length - kcv_cost m 1 E
      · rw [if_pos hc2, if_pos (by omega)]
        simp [kcv_lay, List.replicate_succ', List.drop_tail, Nat.add_comm]
      · rw [if_neg hc2, if_neg (by omega)]
    · rw [if_neg hc] at h1
      have hb : ExecLe (kcv_lyB m) (kcv_st R (enc (r :: rows)) V [] K C D E [] G H I) _ _ :=
        dsv_peek (by rw [kcv_st_3, enc_cons]; exact hbs) (by rw [enc_cons]; exact h1)
      refine (ExecLe.loop_halt hb).cast ?_ (by simp; omega)
      rw [if_neg (by omega)]

end Pnp.Karp.KCenter
