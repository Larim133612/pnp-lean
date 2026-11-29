import Pnp.Karp.Sat3Occ
import Pnp.Karp.ThreeSATNP
import Pnp.Karp.Clique

/-!
# 3-SAT with ≤ 3 occurrences ∈ NP: the occurrence check

The occurrence check scans the internal code of `trunc w` (`Pnp/Karp/Clique.lean`, the finished
clauses of `w`) on stack `6`, keeping the vector `V` of per-column counts (each a 2-bit code
`s3v_e`) on stack `10`.  While a clause is read, the counts of its columns are popped from `10`
and the new counts are pushed (reversed) onto stack `11`; a nonzero entry on a column with count
`≥ 3` rejects; at the `sep` the rest of `10` is appended (`move 10 11; move 11 10`).

* `s3v_run`: what the loop computes; `s3v_occ_iff`: it accepts `trunc w` iff every column has at
  most three clauses with a nonzero entry;
* `s3v_exec_loop`: the loop `s3v_loop` realises `s3v_run`.
-/

namespace Pnp.Karp.Sat3Occ

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-! ## Semantics -/

/-- 2-bit code of a count (`≥ 3` all coded as `3`). -/
def s3v_e : ℕ → Str
  | 0 => [false, false]
  | 1 => [false, true]
  | 2 => [true, false]
  | _ => [true, true]

/-- The loop on the remaining input `u`, unread counts `V` and new counts `W` (reversed). -/
def s3v_run : List SatSym → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | sep :: u, V, W => s3v_run u (W.reverse ++ V) []
  | zero :: u, V, W => s3v_run u V.tail (V.headD 0 :: W)
  | pos :: u, V, W => if 3 ≤ V.headD 0 then false else s3v_run u V.tail ((V.headD 0 + 1) :: W)
  | neg :: u, V, W => if 3 ≤ V.headD 0 then false else s3v_run u V.tail ((V.headD 0 + 1) :: W)

/-- The counts after the clause `c`. -/
def s3v_add : List SatSym → List ℕ → List ℕ
  | [], V => V
  | s :: c, V => (V.headD 0 + if s = zero then 0 else 1) :: s3v_add c V.tail

theorem s3v_add_getD : ∀ (c : List SatSym) (V : List ℕ) (i : ℕ),
    (s3v_add c V).getD i 0 = V.getD i 0 + if c.getD i zero = zero then 0 else 1
  | [], V, i => by simp [s3v_add]
  | s :: c, V, 0 => by cases V <;> simp [s3v_add]
  | s :: c, V, i + 1 => by
    rw [s3v_add, List.getD_cons_succ, s3v_add_getD c V.tail i, List.getD_cons_succ]
    cases V <;> simp

/-- All counts are at most `3`. -/
def s3v_ok (V : List ℕ) : Prop := ∀ i, V.getD i 0 ≤ 3

theorem s3v_ok_cons (h : ℕ) (V : List ℕ) : s3v_ok (h :: V) ↔ h ≤ 3 ∧ s3v_ok V :=
  ⟨fun H => ⟨by simpa using H 0, fun i => by simpa using H (i + 1)⟩,
    fun ⟨a, b⟩ i => by cases i with
      | zero => simpa using a
      | succ i => simpa using b i⟩

theorem s3v_ok_tail {V : List ℕ} (h : s3v_ok V) : s3v_ok V.tail := by
  cases V with
  | nil => exact h
  | cons x V => exact ((s3v_ok_cons x V).1 h).2

theorem s3v_headD_le {V : List ℕ} (h : s3v_ok V) : V.headD 0 ≤ 3 := by
  cases V with
  | nil => simp
  | cons x V => exact ((s3v_ok_cons x V).1 h).1

open Classical in
theorem s3v_run_clause : ∀ (c rest : List SatSym) (V W : List ℕ), sep ∉ c → s3v_ok V →
    s3v_run (c ++ sep :: rest) V W =
      if s3v_ok (s3v_add c V) then s3v_run rest (W.reverse ++ s3v_add c V) [] else false
  | [], rest, V, W, _, hV => by simp [s3v_run, s3v_add, hV]
  | s :: c, rest, V, W, hs, hV => by
    have hc : sep ∉ c := fun e => hs (List.mem_cons_of_mem _ e)
    have IH := s3v_run_clause c rest V.tail
    have hV' := s3v_ok_tail hV
    have hh := s3v_headD_le hV
    cases s with
    | sep => exact absurd (List.mem_cons_self ..) hs
    | zero =>
      simp only [List.cons_append, s3v_run, s3v_add, if_true, Nat.add_zero, IH _ hc hV',
        s3v_ok_cons, hh, true_and]
      simp
    | pos =>
      simp only [List.cons_append, s3v_run, s3v_add, reduceCtorEq, if_false, IH _ hc hV',
        s3v_ok_cons]
      by_cases h3 : 3 ≤ V.headD 0
      · rw [if_pos h3, if_neg (by omega)]
      · have h4 : V.headD 0 + 1 ≤ 3 := by omega
        rw [if_neg h3]
        simp only [h4, true_and, List.reverse_cons, List.append_assoc, List.singleton_append]
    | neg =>
      simp only [List.cons_append, s3v_run, s3v_add, reduceCtorEq, if_false, IH _ hc hV',
        s3v_ok_cons]
      by_cases h3 : 3 ≤ V.headD 0
      · rw [if_pos h3, if_neg (by omega)]
      · have h4 : V.headD 0 + 1 ≤ 3 := by omega
        rw [if_neg h3]
        simp only [h4, true_and, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Number of the clauses of `L` with a nonzero entry in column `i`. -/
def s3v_cnt (L : List (List SatSym)) (i : ℕ) : ℕ :=
  (L.filter (fun c => c.getD i zero ≠ zero)).length

theorem s3v_run_rows : ∀ (L : List (List SatSym)) (V : List ℕ), (∀ c ∈ L, sep ∉ c) →
    s3v_ok V → (s3v_run (L.flatMap (· ++ [sep])) V [] = true ↔
      ∀ i, V.getD i 0 + s3v_cnt L i ≤ 3)
  | [], V, _, hV => by simpa [s3v_run, s3v_cnt, s3v_ok] using hV
  | c :: L, V, hL, hV => by
    classical
    have hc : sep ∉ c := hL c (List.mem_cons_self ..)
    have hL' : ∀ c ∈ L, sep ∉ c := fun d hd => hL d (List.mem_cons_of_mem _ hd)
    have e : (c :: L).flatMap (· ++ [sep]) = c ++ sep :: L.flatMap (· ++ [sep]) := by simp
    have hcnt : ∀ i, s3v_cnt (c :: L) i =
        (if c.getD i zero = zero then 0 else 1) + s3v_cnt L i := by
      intro i; unfold s3v_cnt
      by_cases h : c.getD i zero = zero
      · rw [if_pos h, List.filter_cons_of_neg (by simp only [h]; decide)]; simp
      · rw [if_neg h, List.filter_cons_of_pos (by simp only [ne_eq, h]; decide)]
        simp only [List.length_cons]; omega
    rw [e, s3v_run_clause c _ V [] hc hV]
    split_ifs with hok
    · rw [List.reverse_nil, List.nil_append, s3v_run_rows L _ hL' hok]
      refine forall_congr' fun i => ?_
      rw [s3v_add_getD, hcnt]; omega
    · simp only [false_iff, not_forall, not_le]
      obtain ⟨i, hi⟩ : ∃ i, ¬ (s3v_add c V).getD i 0 ≤ 3 := by
        by_contra h; exact hok fun i => not_not.1 fun hi => h ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [s3v_add_getD] at hi; rw [hcnt]; omega

/-- **The occurrence check is correct.** -/
theorem s3v_occ_iff (w : List SatSym) :
    s3v_run (Clique.trunc w) [] [] = true ↔
      ∀ v, ((clauses w).filter (fun c => c.getD v zero ≠ zero)).length ≤ 3 := by
  rw [Clique.trunc, s3v_run_rows _ _ (Clique.sep_not_mem_clauses w) (fun i => by simp)]
  simp [s3v_cnt]

/-! ## The loop -/

/-- Copy one count from stack `10` to stack `11` (an empty stack `10` counts as `0`). -/
def s3v_cp : Cmd :=
  .pop 10 (.seq (.push 11 false) (.push 11 false))
    (.pop 10 .skip (.seq (.push 11 false) (.push 11 false)) (.seq (.push 11 false) (.push 11 true)))
    (.pop 10 .skip (.seq (.push 11 true) (.push 11 false)) (.seq (.push 11 true) (.push 11 true)))

/-- Increment one count from stack `10` onto stack `11`; halt `false` at `3`. -/
def s3v_inc : Cmd :=
  .pop 10 (.seq (.push 11 false) (.push 11 true))
    (.pop 10 .skip (.seq (.push 11 false) (.push 11 true)) (.seq (.push 11 true) (.push 11 false)))
    (.pop 10 .skip (.seq (.push 11 true) (.push 11 true)) (.halt false))

/-- End of a clause: `10` := reversed `11` followed by `10`. -/
def s3v_commit : Cmd := .seq (move 10 11) (move 11 10)

/-- Loop body: read one symbol code from stack `6`. -/
def s3v_body : Cmd := .pop 6 .brk (.pop 6 .brk s3v_commit s3v_cp) (.pop 6 .brk s3v_inc s3v_inc)

/-- The occurrence-check loop. -/
def s3v_loop : Cmd := .loop s3v_body

/-- The stacks during the loop. -/
def s3v_st (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) : ℕ → Str :=
  update (update (update σ 6 (u.flatMap ic)) 10 (V.flatMap s3v_e)) 11
    (W.flatMap fun x => (s3v_e x).reverse)

theorem s3v_st_6 (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) :
    s3v_st σ u V W 6 = u.flatMap ic := by simp [s3v_st]

theorem s3v_st_10 (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) :
    s3v_st σ u V W 10 = V.flatMap s3v_e := by simp [s3v_st]

theorem s3v_st_11 (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) :
    s3v_st σ u V W 11 = W.flatMap fun x => (s3v_e x).reverse := by simp [s3v_st]

theorem s3v_st_other (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) (j : ℕ) (h6 : j ≠ 6)
    (h10 : j ≠ 10) (h11 : j ≠ 11) : s3v_st σ u V W j = σ j := by
  simp [s3v_st, h6, h10, h11]

theorem s3v_st_pop2 (σ : ℕ → Str) (s : SatSym) (u : List SatSym) (V W : List ℕ) (x : Str) :
    update (update (s3v_st σ (s :: u) V W) 6 x) 6 (u.flatMap ic) = s3v_st σ u V W := by
  rw [update_idem]; funext j; simp only [s3v_st, update_apply]
  split_ifs <;> first | rfl | omega

theorem s3v_e_length (x : ℕ) : (s3v_e x).length = 2 := by
  match x with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem s3v_len_e (V : List ℕ) : (V.flatMap s3v_e).length = 2 * V.length := by
  induction V with
  | nil => rfl
  | cons x V ih => simp [s3v_e_length, ih]; omega

theorem s3v_len_er (W : List ℕ) :
    (W.flatMap fun x => (s3v_e x).reverse).length = 2 * W.length := by
  induction W with
  | nil => rfl
  | cons x W ih => simp [s3v_e_length, ih]; omega

theorem s3v_rev_er (W : List ℕ) :
    (W.flatMap fun x => (s3v_e x).reverse).reverse = W.reverse.flatMap s3v_e := by
  induction W with
  | nil => rfl
  | cons x W ih => simp [ih]

theorem s3v_exec_commit (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) :
    ExecLe s3v_commit (s3v_st σ u V W) (.norm (s3v_st σ u (W.reverse ++ V) []))
      (8 * (V.length + W.length) + 4) := by
  set τ := s3v_st σ u V W
  have h1 := exec_move (a := 10) (b := 11) (by decide) _ τ rfl
  have h2 := exec_move (a := 11) (b := 10) (by decide) ((τ 10).reverse ++ τ 11)
    (update (update τ 10 []) 11 ((τ 10).reverse ++ τ 11)) (by simp)
  refine (ExecLe.seq_norm (ExecLe.of h1) (ExecLe.of h2)).cast ?_ ?_
  · congr 1; funext j
    rcases (show j = 10 ∨ j = 11 ∨ (j ≠ 10 ∧ j ≠ 11) by omega) with rfl | rfl | ⟨h10, h11⟩
    · simp [τ, s3v_st, s3v_rev_er]
    · simp [τ, s3v_st]
    · simp [τ, s3v_st, update_apply, h10, h11]
  · simp only [List.length_append, List.length_reverse, τ, s3v_st_10, s3v_st_11,
      s3v_len_e, s3v_len_er]
    omega

theorem s3v_st_push (σ : ℕ → Str) (u : List SatSym) (V W V' : List ℕ) (y : ℕ) (a b : Bool)
    (h : s3v_e y = [a, b]) (σ₁ : ℕ → Str) (h1 : σ₁ = update (s3v_st σ u V W) 10 (V'.flatMap s3v_e)) :
    Res.norm (update (update σ₁ 11 (a :: σ₁ 11)) 11 (b :: (update σ₁ 11 (a :: σ₁ 11)) 11)) =
      Res.norm (s3v_st σ u V' (y :: W)) := by
  subst h1
  congr 1; simp only [update_self, update_idem]; funext j
  simp only [s3v_st, update_apply]
  split_ifs <;> first | omega | simp [h]

theorem s3v_exec_cp (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) :
    ExecLe s3v_cp (s3v_st σ u V W) (.norm (s3v_st σ u V.tail (V.headD 0 :: W))) 4 := by
  rcases V with _ | ⟨x, V'⟩
  · exact (ExecLe.pop_nil (s3v_st_10 ..) ((ExecLe.push 11 false _).seq_norm
      (ExecLe.push 11 false _))).cast (s3v_st_push σ u [] W [] 0 false false rfl _
        (by rw [← s3v_st_10 σ u [] W, update_eq_self]))
      (by omega)
  · have h10 := s3v_st_10 σ u (x :: V') W
    match x, h10 with
    | 0, h10 =>
      exact ExecLe.pop_cons (b := false) h10 (ExecLe.pop_cons (b := false) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 false _).seq_norm (ExecLe.push 11 false _)).cast
          (s3v_st_push σ u _ W V' 0 false false rfl _ rfl) (by omega)))
    | 1, h10 =>
      exact ExecLe.pop_cons (b := false) h10 (ExecLe.pop_cons (b := true) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 false _).seq_norm (ExecLe.push 11 true _)).cast
          (s3v_st_push σ u _ W V' 1 false true rfl _ rfl) (by omega)))
    | 2, h10 =>
      exact ExecLe.pop_cons (b := true) h10 (ExecLe.pop_cons (b := false) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 true _).seq_norm (ExecLe.push 11 false _)).cast
          (s3v_st_push σ u _ W V' 2 true false rfl _ rfl) (by omega)))
    | y + 3, h10 =>
      exact ExecLe.pop_cons (b := true) h10 (ExecLe.pop_cons (b := true) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 true _).seq_norm (ExecLe.push 11 true _)).cast
          (s3v_st_push σ u _ W V' (y + 3) true true rfl _ rfl) (by omega)))

theorem s3v_exec_inc (σ : ℕ → Str) (u : List SatSym) (V W : List ℕ) :
    ExecLe s3v_inc (s3v_st σ u V W) (if 3 ≤ V.headD 0 then .halt false else
      .norm (s3v_st σ u V.tail ((V.headD 0 + 1) :: W))) 4 := by
  rcases V with _ | ⟨x, V'⟩
  · exact (ExecLe.pop_nil (s3v_st_10 ..) ((ExecLe.push 11 false _).seq_norm
      (ExecLe.push 11 true _))).cast (by
        rw [if_neg (by simp)]
        exact s3v_st_push σ u [] W [] 1 false true rfl _
          (by rw [← s3v_st_10 σ u [] W, update_eq_self]))
      (by omega)
  · have h10 := s3v_st_10 σ u (x :: V') W
    match x, h10 with
    | 0, h10 =>
      exact ExecLe.pop_cons (b := false) h10 (ExecLe.pop_cons (b := false) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 false _).seq_norm (ExecLe.push 11 true _)).cast
          (by rw [if_neg (by simp)]; exact s3v_st_push σ u _ W V' 1 false true rfl _ rfl)
          (by omega)))
    | 1, h10 =>
      exact ExecLe.pop_cons (b := false) h10 (ExecLe.pop_cons (b := true) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 true _).seq_norm (ExecLe.push 11 false _)).cast
          (by rw [if_neg (by simp)]; exact s3v_st_push σ u _ W V' 2 true false rfl _ rfl)
          (by omega)))
    | 2, h10 =>
      exact ExecLe.pop_cons (b := true) h10 (ExecLe.pop_cons (b := false) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl) (by
        rw [update_idem]
        exact ((ExecLe.push 11 true _).seq_norm (ExecLe.push 11 true _)).cast
          (by rw [if_neg (by simp)]; exact s3v_st_push σ u _ W V' 3 true true rfl _ rfl)
          (by omega)))
    | y + 3, h10 =>
      exact ExecLe.pop_cons (b := true) h10 (ExecLe.pop_cons (b := true) (s := V'.flatMap s3v_e) (by rw [update_self]; rfl)
        ((ExecLe.halt false _).cast (by rw [if_pos (by simp)]) (by omega)))

/-- What the loop produces when its run answers `b`. -/
def s3v_res (σ : ℕ → Str) (b : Bool) (r : Res) : Prop :=
  if b then ∃ V W, r = .norm (s3v_st σ [] V W) else r = .halt false

theorem s3v_body_sym (σ : ℕ → Str) (s : SatSym) (u : List SatSym) (V W : List ℕ) {c : Cmd}
    {r : Res} {T : ℕ} (b0 b1 : Bool) (hs : ic s = [b0, b1])
    (h : ExecLe c (s3v_st σ u V W) r T)
    (hc : c = if b0 then (if b1 then s3v_inc else s3v_inc) else
      (if b1 then s3v_cp else s3v_commit)) :
    ExecLe s3v_body (s3v_st σ (s :: u) V W) r (T + 2) := by
  have h6 : s3v_st σ (s :: u) V W 6 = b0 :: b1 :: u.flatMap ic := by
    rw [s3v_st_6, List.flatMap_cons, hs]; rfl
  refine ExecLe.pop_cons (b := b0) h6 ?_
  cases b0 <;> cases b1 <;>
    exact ExecLe.pop_cons (s := u.flatMap ic) (by rw [update_self])
      (by rw [s3v_st_pop2]; subst hc; exact h)

theorem s3v_exec_loop (σ : ℕ → Str) (N : ℕ) : ∀ (u : List SatSym) (V W : List ℕ),
    V.length + W.length + u.length ≤ N →
    ∃ r, s3v_res σ (s3v_run u V W) r ∧
      ExecLe s3v_loop (s3v_st σ u V W) r (u.length * (8 * N + 8) + 2)
  | [], V, W, _ => ⟨_, by simp only [s3v_res, s3v_run, if_true]; exact ⟨V, W, rfl⟩,
      (ExecLe.loop_brk (ExecLe.pop_nil (by simp [s3v_st_6]) (ExecLe.brk _))).cast rfl
        (by omega)⟩
  | sep :: u, V, W, hN => by
    simp only [List.length_cons] at hN
    obtain ⟨r, hr, hx⟩ := s3v_exec_loop σ N u (W.reverse ++ V) [] (by simp; omega)
    have hb := s3v_body_sym σ sep u V W false false rfl
      ((s3v_exec_commit σ u V W).mono (show _ ≤ 8 * N + 4 by omega)) rfl
    refine ⟨r, by simpa [s3v_run] using hr, (ExecLe.loop_norm hb hx).cast rfl ?_⟩
    simp only [List.length_cons, Nat.succ_mul]; omega
  | zero :: u, V, W, hN => by
    simp only [List.length_cons] at hN
    obtain ⟨r, hr, hx⟩ := s3v_exec_loop σ N u V.tail (V.headD 0 :: W)
      (by simp only [List.length_tail, List.length_cons]; omega)
    have hb := s3v_body_sym σ zero u V W false true rfl (s3v_exec_cp σ u V W) rfl
    refine ⟨r, by simpa [s3v_run] using hr, (ExecLe.loop_norm hb hx).cast rfl ?_⟩
    simp only [List.length_cons, Nat.succ_mul]; omega
  | pos :: u, V, W, hN => by
    simp only [List.length_cons] at hN
    have hi := s3v_exec_inc σ u V W
    by_cases h3 : 3 ≤ V.headD 0
    · rw [if_pos h3] at hi
      have hb := s3v_body_sym σ pos u V W true false rfl hi rfl
      refine ⟨_, by rw [s3v_run, if_pos h3]; rfl, (ExecLe.loop_halt hb).mono ?_⟩
      simp only [List.length_cons, Nat.succ_mul]; omega
    · rw [if_neg h3] at hi
      obtain ⟨r, hr, hx⟩ := s3v_exec_loop σ N u V.tail ((V.headD 0 + 1) :: W)
        (by simp only [List.length_tail, List.length_cons]; omega)
      have hb := s3v_body_sym σ pos u V W true false rfl hi rfl
      refine ⟨r, by rw [s3v_run, if_neg h3]; exact hr, (ExecLe.loop_norm hb hx).cast rfl ?_⟩
      simp only [List.length_cons, Nat.succ_mul]; omega
  | neg :: u, V, W, hN => by
    simp only [List.length_cons] at hN
    have hi := s3v_exec_inc σ u V W
    by_cases h3 : 3 ≤ V.headD 0
    · rw [if_pos h3] at hi
      have hb := s3v_body_sym σ neg u V W true true rfl hi rfl
      refine ⟨_, by rw [s3v_run, if_pos h3]; rfl, (ExecLe.loop_halt hb).mono ?_⟩
      simp only [List.length_cons, Nat.succ_mul]; omega
    · rw [if_neg h3] at hi
      obtain ⟨r, hr, hx⟩ := s3v_exec_loop σ N u V.tail ((V.headD 0 + 1) :: W)
        (by simp only [List.length_tail, List.length_cons]; omega)
      have hb := s3v_body_sym σ neg u V W true true rfl hi rfl
      refine ⟨r, by rw [s3v_run, if_neg h3]; exact hr, (ExecLe.loop_norm hb hx).cast rfl ?_⟩
      simp only [List.length_cons, Nat.succ_mul]; omega

end Pnp.Karp.Sat3Occ
