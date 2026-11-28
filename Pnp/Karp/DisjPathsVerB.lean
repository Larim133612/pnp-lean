import Pnp.Karp.DisjPathsVerA

/-!
# DISJOINT CONNECTING PATHS ∈ NP: parsing a pair row

The codes of the pair rows are on stack `23` (`DC` of `siv_S`).  `dpv_parse` reads one row:
`dpv_l1` counts the symbols before the first `pos` (into `P`, and one more into `Z`), `dpv_l2`
counts the symbols up to the second `pos` (into `Z`), `dpv_l3` checks that there is no third
`pos`; it halts with `false` if the row does not have exactly two `pos` symbols.

* `dpv_f1`, `dpv_par`: what the loops compute;
* `dpv_ex_parse`: the parse program.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-- The index of the first `pos` symbol and what follows it. -/
def dpv_f1 : List SatSym → Option (ℕ × List SatSym)
  | [] => none
  | x :: r => if x = pos then some (0, r) else (dpv_f1 r).map fun p => (p.1 + 1, p.2)

/-- The two `pos` positions of a row with exactly two of them. -/
def dpv_par (r : List SatSym) : Option (ℕ × ℕ) :=
  match dpv_f1 r with
  | none => none
  | some (a, r1) =>
    match dpv_f1 r1 with
    | none => none
    | some (c, r2) => if pos ∈ r2 then none else some (a, a + 1 + c)

theorem dpv_f1_len : ∀ (r : List SatSym) (a : ℕ) (r1 : List SatSym), dpv_f1 r = some (a, r1) →
    a + 1 + r1.length = r.length
  | [], a, r1, h => by simp [dpv_f1] at h
  | x :: r, a, r1, h => by
    simp only [dpv_f1] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp; omega
    · rcases h1 : dpv_f1 r with _ | ⟨a', r1'⟩
      · rw [h1] at h; simp at h
      · rw [h1] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := dpv_f1_len r a' r1' h1
        simp; omega

def dpv_l1 : Cmd := .loop (.pop 23 (.halt false)
  (.pop 23 (.halt false) (.halt false) (.seq (.push 2 true) (.push 8 true)))
  (.pop 23 (.halt false) (.seq (.push 8 true) .brk) (.seq (.push 2 true) (.push 8 true))))

def dpv_r1 (t : siv_S) (Q : Str) : Option (ℕ × List SatSym) → Res
  | none => .halt false
  | some (a, r1) => .norm {t with DC := r1.flatMap ic ++ false :: false :: Q, b := {t.b with P := List.replicate a true ++ t.b.P, Z := List.replicate (a + 1) true ++ t.b.Z}}.st

theorem dpv_ex_l1 (Q : Str) : ∀ (r : List SatSym) (t : siv_S), sep ∉ r →
    t.DC = r.flatMap ic ++ false :: false :: Q →
    ExecLe dpv_l1 t.st (dpv_r1 t Q (dpv_f1 r)) (4 * r.length + 4)
  | [], t, _, hD => by
    refine (ExecLe.loop_halt (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hD])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.halt false _)))).cast rfl
      (by simp)
  | x :: r, t, hr, hD => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set D1 := r.flatMap ic ++ false :: false :: Q
    cases x with
    | sep => exact absurd rfl hx
    | pos =>
      refine (ExecLe.loop_brk (ExecLe.pop_cons (b := true) (s := false :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := false) (s := D1) (by simp)
        (((ExecLe.push 8 true _).seq_norm (ExecLe.brk _)))))).cast ?_
        (by simp only [List.length_cons]; omega)
      simp [dpv_f1, dpv_r1, D1]
    | zero =>
      have ih := dpv_ex_l1 Q r {t with DC := D1, b := {t.b with P := true :: t.b.P, Z := true :: t.b.Z}} hr' rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := true :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := true) (s := D1) (by simp)
        (((ExecLe.push 2 true _).seq_norm (ExecLe.push 8 true _)).cast (by simp) le_rfl))) ih).cast
        ?_ (by simp; omega)
      simp only [dpv_f1, reduceCtorEq, if_false]
      rcases dpv_f1 r with _ | ⟨a, r1⟩
      · rfl
      · simp [dpv_r1, List.replicate_succ']
    | neg =>
      have ih := dpv_ex_l1 Q r {t with DC := D1, b := {t.b with P := true :: t.b.P, Z := true :: t.b.Z}} hr' rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := true :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := true) (s := D1) (by simp)
        (((ExecLe.push 2 true _).seq_norm (ExecLe.push 8 true _)).cast (by simp) le_rfl))) ih).cast
        ?_ (by simp; omega)
      simp only [dpv_f1, reduceCtorEq, if_false]
      rcases dpv_f1 r with _ | ⟨a, r1⟩
      · rfl
      · simp [dpv_r1, List.replicate_succ']

def dpv_l2 : Cmd := .loop (.pop 23 (.halt false)
  (.pop 23 (.halt false) (.halt false) (.push 8 true))
  (.pop 23 (.halt false) .brk (.push 8 true)))

def dpv_r2 (t : siv_S) (Q : Str) : Option (ℕ × List SatSym) → Res
  | none => .halt false
  | some (c, r2) => .norm {t with DC := r2.flatMap ic ++ false :: false :: Q, b := {t.b with Z := List.replicate c true ++ t.b.Z}}.st

theorem dpv_ex_l2 (Q : Str) : ∀ (r : List SatSym) (t : siv_S), sep ∉ r →
    t.DC = r.flatMap ic ++ false :: false :: Q →
    ExecLe dpv_l2 t.st (dpv_r2 t Q (dpv_f1 r)) (4 * r.length + 4)
  | [], t, _, hD => by
    refine (ExecLe.loop_halt (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hD])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.halt false _)))).cast rfl
      (by simp)
  | x :: r, t, hr, hD => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set D1 := r.flatMap ic ++ false :: false :: Q
    cases x with
    | sep => exact absurd rfl hx
    | pos =>
      refine (ExecLe.loop_brk (ExecLe.pop_cons (b := true) (s := false :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := false) (s := D1) (by simp)
        (ExecLe.brk _)))).cast ?_ (by simp only [List.length_cons]; omega)
      simp [dpv_f1, dpv_r2, D1]
    | zero =>
      have ih := dpv_ex_l2 Q r {t with DC := D1, b := {t.b with Z := true :: t.b.Z}} hr' rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := true :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := true) (s := D1) (by simp)
        ((ExecLe.push 8 true _).cast (by simp) le_rfl))) ih).cast
        ?_ (by simp; omega)
      simp only [dpv_f1, reduceCtorEq, if_false]
      rcases dpv_f1 r with _ | ⟨a, r1⟩
      · rfl
      · simp [dpv_r2, List.replicate_succ']
    | neg =>
      have ih := dpv_ex_l2 Q r {t with DC := D1, b := {t.b with Z := true :: t.b.Z}} hr' rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := true :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := true) (s := D1) (by simp)
        ((ExecLe.push 8 true _).cast (by simp) le_rfl))) ih).cast
        ?_ (by simp; omega)
      simp only [dpv_f1, reduceCtorEq, if_false]
      rcases dpv_f1 r with _ | ⟨a, r1⟩
      · rfl
      · simp [dpv_r2, List.replicate_succ']

def dpv_l3 : Cmd := .loop (.pop 23 (.halt false)
  (.pop 23 (.halt false) .brk .skip)
  (.pop 23 (.halt false) (.halt false) .skip))

theorem dpv_ex_l3 (Q : Str) : ∀ (r : List SatSym) (t : siv_S), sep ∉ r →
    t.DC = r.flatMap ic ++ false :: false :: Q →
    ExecLe dpv_l3 t.st (if pos ∈ r then .halt false else .norm {t with DC := Q}.st)
      (4 * r.length + 4)
  | [], t, _, hD => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hD])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.brk _)))).cast (by simp)
      (by simp)
  | x :: r, t, hr, hD => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set D1 := r.flatMap ic ++ false :: false :: Q
    cases x with
    | sep => exact absurd rfl hx
    | pos =>
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := false :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := false) (s := D1) (by simp)
        (ExecLe.halt false _)))).cast (by simp) (by simp only [List.length_cons]; omega)
    | zero =>
      have ih := dpv_ex_l3 Q r {t with DC := D1} hr' rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := true :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := true) (s := D1) (by simp)
        ((ExecLe.skip _).cast (by simp) le_rfl))) ih).cast
        (by simp) (by simp; omega)
    | neg =>
      have ih := dpv_ex_l3 Q r {t with DC := D1} hr' rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := true :: D1)
        (by simp [hD, ic, D1]) (ExecLe.pop_cons (b := true) (s := D1) (by simp)
        ((ExecLe.skip _).cast (by simp) le_rfl))) ih).cast
        (by simp) (by simp; omega)

def dpv_parse : Cmd := .seq dpv_l1 (.seq dpv_l2 dpv_l3)

def dpv_rP (t : siv_S) (Q : Str) : Option (ℕ × ℕ) → Res
  | none => .halt false
  | some (a, b) => .norm {t with DC := Q, b := {t.b with P := List.replicate a true, Z := List.replicate b true}}.st

theorem dpv_ex_parse (Q : Str) (r : List SatSym) (t : siv_S) (hr : sep ∉ r)
    (hD : t.DC = r.flatMap ic ++ false :: false :: Q) (hP : t.b.P = []) (hZ : t.b.Z = []) :
    ExecLe dpv_parse t.st (dpv_rP t Q (dpv_par r)) (12 * r.length + 12) := by
  have h1 := dpv_ex_l1 Q r t hr hD
  unfold dpv_par dpv_parse
  rcases hf1 : dpv_f1 r with _ | ⟨a, r1⟩
  · rw [hf1] at h1
    exact (ExecLe.seq_halt h1).cast rfl (by omega)
  have hl1 := dpv_f1_len r a r1 hf1
  rw [hf1] at h1
  dsimp only
  simp only [dpv_r1] at h1
  have hr1 : sep ∉ r1 := by
    intro h; apply hr
    obtain ⟨u, hu⟩ : ∃ u, r = u ++ pos :: r1 := by
      clear h1 hl1 hD
      induction r generalizing a with
      | nil => simp [dpv_f1] at hf1
      | cons x r ih =>
        simp only [dpv_f1] at hf1
        split_ifs at hf1 with hx
        · simp only [Option.some.injEq, Prod.mk.injEq] at hf1
          obtain ⟨rfl, rfl⟩ := hf1; exact ⟨[], by simp [hx]⟩
        · rcases h2 : dpv_f1 r with _ | ⟨a', r1'⟩
          · rw [h2] at hf1; simp at hf1
          · rw [h2] at hf1
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf1
            obtain ⟨rfl, rfl⟩ := hf1
            obtain ⟨u, hu⟩ := ih (fun e => hr (List.mem_cons_of_mem _ e)) a' h2
            exact ⟨x :: u, by simp [hu]⟩
    rw [hu]; simp [h]
  set t1 : siv_S := {t with DC := r1.flatMap ic ++ false :: false :: Q, b := {t.b with P := List.replicate a true ++ t.b.P, Z := List.replicate (a + 1) true ++ t.b.Z}}
  have h2 := dpv_ex_l2 Q r1 t1 hr1 rfl
  rcases hf2 : dpv_f1 r1 with _ | ⟨c, r2⟩
  · rw [hf2] at h2
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)
  have hl2 := dpv_f1_len r1 c r2 hf2
  rw [hf2] at h2
  dsimp only
  simp only [dpv_r2] at h2
  have hr2 : sep ∉ r2 := by
    intro h; apply hr1
    obtain ⟨u, hu⟩ : ∃ u, r1 = u ++ pos :: r2 := by
      clear h1 h2 hl1 hl2 hD hr t1 hf1
      induction r1 generalizing c with
      | nil => simp [dpv_f1] at hf2
      | cons x r ih =>
        simp only [dpv_f1] at hf2
        split_ifs at hf2 with hx
        · simp only [Option.some.injEq, Prod.mk.injEq] at hf2
          obtain ⟨rfl, rfl⟩ := hf2; exact ⟨[], by simp [hx]⟩
        · rcases h3 : dpv_f1 r with _ | ⟨a', r1'⟩
          · rw [h3] at hf2; simp at hf2
          · rw [h3] at hf2
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf2
            obtain ⟨rfl, rfl⟩ := hf2
            obtain ⟨u, hu⟩ := ih (fun e => hr1 (List.mem_cons_of_mem _ e)) a' h3
            exact ⟨x :: u, by simp [hu]⟩
    rw [hu]; simp [h]
  set t2 : siv_S := {t1 with DC := r2.flatMap ic ++ false :: false :: Q, b := {t1.b with Z := List.replicate c true ++ t1.b.Z}}
  have h3 := dpv_ex_l3 Q r2 t2 hr2 rfl
  by_cases hp : pos ∈ r2
  · rw [if_pos hp] at h3 ⊢
    exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by omega)
  · rw [if_neg hp] at h3 ⊢
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
    simp only [dpv_rP, t2, t1, hP, hZ, List.append_nil]
    congr 4
    rw [← List.replicate_add]; congr 1; omega

theorem dpv_par_lt (r : List SatSym) (a b : ℕ) (h : dpv_par r = some (a, b)) :
    a < b ∧ b < r.length := by
  unfold dpv_par at h
  rcases hf1 : dpv_f1 r with _ | ⟨a', r1⟩
  · rw [hf1] at h; simp at h
  rw [hf1] at h
  dsimp only at h
  rcases hf2 : dpv_f1 r1 with _ | ⟨c, r2⟩
  · rw [hf2] at h; simp at h
  rw [hf2] at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have := dpv_f1_len _ _ _ hf1
  have := dpv_f1_len _ _ _ hf2
  omega

/-! ## The outer loop -/

/-- What the outer loop computes: all pair rows parse and all paths check. -/
def dpv_outF (rows : List (List SatSym)) (n : ℕ) : List (List SatSym) → Str → Str → Bool
  | [], _, _ => true
  | r :: P, R, S =>
    match dpv_par r with
    | none => false
    | some (a, b) =>
      match dpv_pathF rows n a b R S with
      | none => false
      | some (R', S') => dpv_outF rows n P R' S'

theorem dpv_lead_rest : ∀ R : Str, lpv_lead R + (lpv_rest R).length ≤ R.length
  | [] => by simp [lpv_lead, lpv_rest]
  | false :: R => by simp [lpv_lead, lpv_rest]
  | true :: R => by have := dpv_lead_rest R; simp [lpv_lead, lpv_rest]; omega

theorem dpv_inF_R (rows : List (List SatSym)) (n : ℕ) : ∀ (k : ℕ) (R X S R2 X2 S2 : Str),
    dpv_inF rows n k R X S = some (R2, X2, S2) → R2.length ≤ R.length
  | 0, R, X, S, R2, X2, S2, h => by
    simp only [dpv_inF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; exact le_rfl
  | k + 1, R, X, S, R2, X2, S2, h => by
    simp only [dpv_inF] at h
    split_ifs at h
    have := dpv_inF_R rows n k _ _ _ R2 X2 S2 h
    simp at this; omega

theorem dpv_pathF_some (rows : List (List SatSym)) (n a b : ℕ) (R S R' S' : Str)
    (hS : S.length = n) (h : dpv_pathF rows n a b R S = some (R', S')) :
    S'.length = n ∧ lpv_lead R + R'.length ≤ R.length := by
  unfold dpv_pathF at h
  split_ifs at h
  rcases hF : dpv_inF rows n (lpv_lead R + 1) ((lpv_rest R).drop n) (hv_tk n (lpv_rest R)) S
    with _ | ⟨R2, X2, S2⟩
  · rw [hF] at h; simp at h
  rw [hF] at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hX2, -⟩ := dpv_inF_len rows n _ _ _ _ _ _ _ (hv_length_tk _ _) hS hF
  have h1 := dpv_inF_R rows n _ _ _ _ _ _ _ hF
  have h2 := dpv_lead_rest R
  simp only [List.length_drop] at h1
  exact ⟨by rw [hv_length_orV, hX2], by omega⟩

def dpv_ob : Cmd := .seq dpv_parse dpv_path

def dpv_outL : Cmd :=
  .loop (.pop 23 (.halt true) (.seq (.push 23 false) dpv_ob) (.seq (.push 23 true) dpv_ob))

theorem dpv_ok_path : siv_ok 19 dpv_path = true := by decide

theorem dpv_ex_outL (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (W C Lr0 Lp : ℕ) (hW : W = hv_Tb n (enc rows).length (hv_Tsc n rows) + 2)
    (hC : 2 * Lr0 + 2 * W + 60 * n + 30 * Lp + 80 ≤ C) :
    ∀ (P : List (List SatSym)) (t : siv_S), dpv_PI rows n t.b → t.b.P = [] → t.b.Z = [] →
    t.DC = enc P → (∀ r ∈ P, sep ∉ r) → (∀ r ∈ P, r.length ≤ Lp) → t.b.R.length ≤ Lr0 →
    ExecLe dpv_outL t.st (.halt (dpv_outF rows n P t.b.R t.b.S))
      ((P.length + 1) * C + t.b.R.length * W)
  | [], t, _, _, _, hD, _, _, _ => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa [enc] using hD)
      (ExecLe.halt true _))).cast rfl ?_
    simp only [List.length_nil]; nlinarith
  | r :: P, t, hi, hP, hZ, hD, hsP, hlP, hR => by
    have hr : sep ∉ r := hsP r (by simp)
    have hrl : r.length ≤ Lp := hlP r (by simp)
    obtain ⟨b0, D', hD'⟩ : ∃ b0 D', t.DC = b0 :: D' := by
      cases h : r.flatMap ic ++ false :: false :: enc P with
      | nil => simp at h
      | cons b0 D' => exact ⟨b0, D', by rw [hD, enc_cons, h]⟩
    have hpush : ∀ (T' : ℕ) (r' : Res), ExecLe dpv_ob t.st r' T' →
        ExecLe (.pop 23 (.halt true) (.seq (.push 23 false) dpv_ob) (.seq (.push 23 true) dpv_ob))
          t.st r' (T' + 2) := by
      intro T' r' h
      refine (ExecLe.pop_cons (T := T' + 1) (b := b0) (s := D') (by simpa using hD') ?_).cast
        rfl (by omega)
      have e : update (update t.st 23 D') 23 (b0 :: update t.st 23 D' 23) = t.st := by
        funext j
        by_cases hj : j = 23
        · subst hj; simp [hD']
        · rw [update_of_ne hj, update_of_ne hj]
      cases b0
      · exact ((ExecLe.push 23 false _).cast (by rw [e]) le_rfl).seq_norm h |>.cast rfl
          (by omega)
      · exact ((ExecLe.push 23 true _).cast (by rw [e]) le_rfl).seq_norm h |>.cast rfl
          (by omega)
    have h1 := dpv_ex_parse (enc P) r t hr (by rw [hD, enc_cons]) hP hZ
    have hld := lpv_lead_le t.b.R
    have hWC : W ≥ 1 := by omega
    simp only [dpv_outF]
    rcases hpar : dpv_par r with _ | ⟨a, b⟩
    · rw [hpar] at h1
      refine (ExecLe.loop_halt (hpush _ _ (ExecLe.seq_halt h1))).cast rfl ?_
      simp only [List.length_cons]; nlinarith
    rw [hpar] at h1
    dsimp only
    simp only [dpv_rP] at h1
    obtain ⟨hab, hbr⟩ := dpv_par_lt r a b hpar
    set t1 : siv_S := {t with DC := enc P, b := {t.b with P := List.replicate a true, Z := List.replicate b true}}
    have hi1 : dpv_PI rows n t1.b := by obtain ⟨⟩ := hi; constructor <;> assumption
    have h2 := siv_lift dpv_ok_path (s := t1) (dpv_ex_path rows n a b hsep t1.b hi1 rfl rfl)
    have eM : t1.b.M.length = (enc rows).length := by rw [hi1.hM]
    rw [eM] at h2
    have e1 : t1.b.R = t.b.R ∧ t1.b.S = t.b.S := ⟨rfl, rfl⟩
    rw [e1.1, e1.2] at h2
    have hTp : ∀ ld, ld ≤ t.b.R.length → dpv_Tp n (enc rows).length (hv_Tsc n rows) ld
        t.b.R.length a b + 12 * r.length + 12 + 2 ≤ C + ld * W := by
      intro ld hl
      unfold dpv_Tp
      rw [← hW]
      nlinarith
    rcases hpf : dpv_pathF rows n a b t.b.R t.b.S with _ | ⟨R', S'⟩
    · rw [hpf] at h2
      simp only [dpv_pRes, siv_glR_halt] at h2
      refine (ExecLe.loop_halt (hpush _ _ (h1.seq_norm h2))).cast rfl ?_
      have := hTp _ hld
      have := Nat.mul_le_mul_right W hld
      simp only [List.length_cons]; nlinarith
    rw [hpf] at h2
    simp only [dpv_pRes, siv_glR_norm] at h2
    obtain ⟨hS', hRR⟩ := dpv_pathF_some rows n a b _ _ R' S' hi.hS hpf
    set t2 : siv_S := {t1 with b := {t1.b with R := R', S := S', P := [], Z := []}}
    have hi2 : dpv_PI rows n t2.b := by
      obtain ⟨⟩ := hi; constructor <;> simp_all [t2, t1]
    have ih := dpv_ex_outL rows n hsep W C Lr0 Lp hW hC P t2 hi2 rfl rfl rfl
      (fun r' h => hsP r' (by simp [h])) (fun r' h => hlP r' (by simp [h]))
      (by simp only [t2]; omega)
    simp only [t2] at ih
    refine (ExecLe.loop_norm (hpush _ _ (h1.seq_norm h2)) ih).cast rfl ?_
    have := hTp _ hld
    have hm := Nat.mul_le_mul_right W hRR
    simp only [List.length_cons, Nat.add_mul] at hm ⊢
    nlinarith

end Pnp.Karp.DisjPaths
