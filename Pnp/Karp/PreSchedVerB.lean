import Pnp.Karp.PreSchedVerA

/-!
# PREEMPTIVE SCHEDULING ∈ NP: the verifier program, part B (the task loop)

One task `(p, l)` of a pass (`psv_tB`): pop the first bit of its block; for a counter `0`
the certificate bit must be clear; otherwise a set bit needs a free processor (stack `14`)
and the predecessor row `p` must pass `psv_clR` against the done vector (stack `13`), and the
counter is decremented.  The new block is pushed onto stack `12`.
-/

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

theorem psv_blk_rev (c : ℕ) : (psv_blk c).reverse = false :: List.replicate c true := by
  simp [psv_blk]

theorem psv_u14' {R Q Y Qm A B C : Str} {k m d : ℕ} :
    update (psv_st R Q Y Qm A B C k m d) 14 [] = psv_st R Q Y Qm A B C 0 m d := psv_u14 0

/-! ## One task -/

def psv_t0 : Cmd :=
  .seq (.pop 0 .skip .skip (.halt false)) (.seq (.push 12 false) (.seq pkv_skR pkv_skR))
def psv_u : Cmd := .seq (.push 12 true) (.seq psv_mvB (.seq pkv_skR pkv_skR))
def psv_s : Cmd :=
  .seq (.pop 14 (.halt false) .skip .skip) (.seq (copyVia 13 7 8) (.seq psv_clR
    (.seq (drain 7) (.seq psv_mvB pkv_skR))))
def psv_t1 : Cmd := .pop 0 psv_u psv_u psv_s
def psv_tB : Cmd := .pop 11 .brk psv_t0 psv_t1
def psv_tL : Cmd := .loop psv_tB

section Task

variable {Qm C : Str} {m d : ℕ} {p l : List SatSym} {L : List (List SatSym)}

theorem psv_e3 {R Y Qm A B C : Str} {k m d : ℕ} {r : List SatSym} {L : List (List SatSym)} :
    psv_st R (enc (r :: L)) Y Qm A B C k m d 3 = r.flatMap ic ++ false :: false :: enc L := by
  rw [psv_s3, enc_cons]

theorem psv_sk {R Y Qm A B C : Str} {k m d : ℕ} {r : List SatSym} {L : List (List SatSym)}
    (hr : sep ∉ r) :
    ExecLe pkv_skR (psv_st R (enc (r :: L)) Y Qm A B C k m d)
      (.norm (psv_st R (enc L) Y Qm A B C k m d)) (3 * r.length + 3) :=
  (pkv_ex_skR r _ (enc L) hr psv_e3).cast (by rw [psv_u3]) le_rfl

theorem psv_sk2 {R A B : Str} {k : ℕ} (hp : sep ∉ p) (hl : sep ∉ l) :
    ExecLe (.seq pkv_skR pkv_skR) (psv_st R (enc (p :: l :: L)) [] Qm A B C k m d)
      (.norm (psv_st R (enc L) [] Qm A B C k m d)) (3 * p.length + 3 * l.length + 6) :=
  ((psv_sk hp).seq_norm (psv_sk hl)).cast rfl (by omega)

theorem psv_ex_t0 {R A B : Str} {k : ℕ} (hp : sep ∉ p) (hl : sep ∉ l) :
    ExecLe psv_t0 (psv_st R (enc (p :: l :: L)) [] Qm A B C k m d)
      (if R.headD false then .halt false else
        .norm (psv_st R.tail (enc L) [] Qm A ((psv_blk 0).reverse ++ B) C k m d))
      (3 * p.length + 3 * l.length + 9) := by
  have hrest : ∀ R', ExecLe (.seq (.push 12 false) (.seq pkv_skR pkv_skR))
      (psv_st R' (enc (p :: l :: L)) [] Qm A B C k m d)
      (.norm (psv_st R' (enc L) [] Qm A ((psv_blk 0).reverse ++ B) C k m d))
      (3 * p.length + 3 * l.length + 7) := fun R' =>
    (((ExecLe.push 12 false _).cast (by rw [psv_s12, psv_u12]; rfl) le_rfl).seq_norm
      (psv_sk2 hp hl)).cast rfl (by omega)
  rcases R with _ | ⟨_ | _, R'⟩
  · exact ((ExecLe.pop_nil rfl (ExecLe.skip _)).seq_norm (hrest [])).cast (by simp) (by omega)
  · have h0 : ExecLe (.pop 0 .skip .skip (.halt false))
        (psv_st (false :: R') (enc (p :: l :: L)) [] Qm A B C k m d)
        (.norm (psv_st R' (enc (p :: l :: L)) [] Qm A B C k m d)) 2 :=
      ExecLe.pop_cons (b := false) (s := R') rfl (by rw [psv_u0]; exact ExecLe.skip _)
    exact (h0.seq_norm (hrest R')).cast (by simp) (by omega)
  · exact (ExecLe.seq_halt (ExecLe.pop_cons (b := true) (s := R') rfl
      (ExecLe.halt false _))).cast (by simp) (by omega)

theorem psv_ex_u (c : ℕ) {R A B : Str} {k : ℕ} (hp : sep ∉ p) (hl : sep ∉ l) :
    ExecLe psv_u (psv_st R (enc (p :: l :: L)) [] Qm (List.replicate c true ++ false :: A) B C
        k m d)
      (.norm (psv_st R (enc L) [] Qm A ((psv_blk (c + 1)).reverse ++ B) C k m d))
      (2 * c + 3 * p.length + 3 * l.length + 10) := by
  have h1 : ExecLe (.push 12 true)
      (psv_st R (enc (p :: l :: L)) [] Qm (List.replicate c true ++ false :: A) B C k m d)
      (.norm (psv_st R (enc (p :: l :: L)) [] Qm (List.replicate c true ++ false :: A)
        (true :: B) C k m d)) 1 :=
    (ExecLe.push 12 true _).cast (by rw [psv_s12, psv_u12]) le_rfl
  have h2 := psv_ex_mvB c (psv_st R (enc (p :: l :: L)) [] Qm
    (List.replicate c true ++ false :: A) (true :: B) C k m d) A (by rw [psv_s11])
  rw [psv_s12, psv_u11, psv_u12] at h2
  have e : false :: List.replicate c true ++ true :: B = (psv_blk (c + 1)).reverse ++ B := by
    rw [psv_blk_rev, List.replicate_succ']; simp
  rw [e] at h2
  exact (h1.seq_norm (h2.seq_norm (psv_sk2 hp hl))).cast rfl (by omega)

theorem psv_ex_s (c : ℕ) {R A B : Str} {k : ℕ} (hp : sep ∉ p) (hl : sep ∉ l) :
    ExecLe psv_s (psv_st R (enc (p :: l :: L)) [] Qm (List.replicate c true ++ false :: A) B C
        k m d)
      (if k = 0 then .halt false else if psv_cl p C then
        .norm (psv_st R (enc L) [] Qm A ((psv_blk c).reverse ++ B) C (k - 1) m d)
        else .halt false)
      (7 * C.length + 4 * p.length + 3 * l.length + 2 * c + 25) := by
  set A0 := List.replicate c true ++ false :: A
  rcases k with _ | k
  · exact (ExecLe.seq_halt (ExecLe.pop_nil (by simp) (ExecLe.halt false _))).cast
      (by simp) (by omega)
  · have h1 : ExecLe (.pop 14 (.halt false) .skip .skip)
        (psv_st R (enc (p :: l :: L)) [] Qm A0 B C (k + 1) m d)
        (.norm (psv_st R (enc (p :: l :: L)) [] Qm A0 B C k m d)) 2 :=
      ExecLe.pop_cons (b := true) (s := List.replicate k true) (by simp [List.replicate_succ])
        (by rw [psv_u14]; exact ExecLe.skip _)
    have h2 := exec_copyVia (a := 13) (b := 7) (t := 8) (by decide) (by decide) (by decide)
      (psv_st R (enc (p :: l :: L)) [] Qm A0 B C k m d) rfl
    rw [psv_s13, psv_s7, List.append_nil, psv_u7] at h2
    have h3 := psv_ex_clR p (psv_st R (enc (p :: l :: L)) C Qm A0 B C k m d) (enc (l :: L)) hp
      psv_e3
    rw [psv_s7, psv_u3, psv_u7] at h3
    have hpre : ∀ (r' : Res) (T : ℕ), ExecLe (.seq psv_clR (.seq (drain 7) (.seq psv_mvB pkv_skR)))
        (psv_st R (enc (p :: l :: L)) C Qm A0 B C k m d) r' T →
        ExecLe psv_s (psv_st R (enc (p :: l :: L)) [] Qm A0 B C (k + 1) m d) r'
          (2 + (5 * C.length + 4 + T)) :=
      fun r' T h => h1.seq_norm ((ExecLe.of h2).seq_norm h)
    cases hc : psv_cl p C
    · rw [hc, if_neg (by simp)] at h3
      exact (hpre _ _ (ExecLe.seq_halt h3)).cast (by simp [hc]) (by omega)
    · rw [hc, if_pos rfl] at h3
      have h4 := exec_drain 7 (C.drop p.length)
        (psv_st R (enc (l :: L)) (C.drop p.length) Qm A0 B C k m d) rfl
      rw [psv_u7] at h4
      have h5 := psv_ex_mvB c (psv_st R (enc (l :: L)) [] Qm A0 B C k m d) A (by rw [psv_s11])
      rw [psv_s12, psv_u11, psv_u12, ← psv_blk_rev] at h5
      have h6 := psv_sk (R := R) (Y := []) (Qm := Qm) (A := A) (B := (psv_blk c).reverse ++ B)
        (C := C) (k := k) (m := m) (d := d) (L := L) hl
      have hd : (C.drop p.length).length ≤ C.length := by simp
      exact (hpre _ _ (h3.seq_norm ((ExecLe.of h4).seq_norm (h5.seq_norm h6)))).cast
        (by simp [hc]) (by omega)

theorem psv_ex_t1 (c : ℕ) {R A B : Str} {k : ℕ} (hp : sep ∉ p) (hl : sep ∉ l) :
    ExecLe psv_t1 (psv_st R (enc (p :: l :: L)) [] Qm (List.replicate c true ++ false :: A) B C
        k m d)
      (if R.headD false then (if k = 0 then .halt false else if psv_cl p C then
        .norm (psv_st R.tail (enc L) [] Qm A ((psv_blk c).reverse ++ B) C (k - 1) m d)
        else .halt false)
        else .norm (psv_st R.tail (enc L) [] Qm A ((psv_blk (c + 1)).reverse ++ B) C k m d))
      (7 * C.length + 4 * p.length + 3 * l.length + 2 * c + 26) := by
  rcases R with _ | ⟨_ | _, R'⟩
  · exact (ExecLe.pop_nil rfl (psv_ex_u c hp hl)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := false) (s := R') rfl
      (by rw [psv_u0]; exact psv_ex_u c hp hl)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := true) (s := R') rfl
      (by rw [psv_u0]; exact psv_ex_s c hp hl)).cast (by simp) (by omega)

end Task

/-! ## The task loop -/

theorem psv_pass_cons (C : Str) (t : List SatSym × List SatSym) (ts : List (List SatSym × List SatSym))
    (c : ℕ) (cs : List ℕ) (R : Str) (k : ℕ) : psv_pass C (t :: ts) (c :: cs) R k =
    if R.headD false then
      (if c = 0 then none else if k = 0 then none else if psv_cl t.1 C then
        (psv_pass C ts cs R.tail (k - 1)).map (fun q => ((c - 1) :: q.1, q.2)) else none)
    else (psv_pass C ts cs R.tail k).map (fun q => (c :: q.1, q.2)) := rfl

/-- The result of the task loop. -/
def psv_rres (L : List (List SatSym)) (Qm B C : Str) (m d : ℕ) :
    Option (List ℕ × Str × ℕ) → Res
  | some (ns, R', k') => .norm (psv_st R' (enc L) [] Qm [] ((psv_blks ns).reverse ++ B) C k' m d)
  | none => .halt false

theorem psv_rres_map (L : List (List SatSym)) (Qm B C : Str) (m d c : ℕ)
    (o : Option (List ℕ × Str × ℕ)) :
    psv_rres L Qm B C m d (o.map (fun q => (c :: q.1, q.2))) =
      psv_rres L Qm ((psv_blk c).reverse ++ B) C m d o := by
  rcases o with _ | ⟨ns, R', k'⟩
  · rfl
  · simp [psv_rres, psv_blks]

theorem psv_ex_tL (M : ℕ) (L : List (List SatSym)) (Qm C : Str) (m d : ℕ) (hC : C.length ≤ M) :
    ∀ (T : List (List SatSym × List SatSym)) (cs : List ℕ) (R B : Str) (k : ℕ),
    T.length = cs.length →
    (∀ t ∈ T, sep ∉ t.1 ∧ sep ∉ t.2 ∧ t.1.length ≤ M ∧ t.2.length ≤ M) → (∀ c ∈ cs, c ≤ M) →
    ExecLe psv_tL (psv_st R (enc (psv_flat T ++ L)) [] Qm (psv_blks cs) B C k m d)
      (psv_rres L Qm B C m d (psv_pass C T cs R k)) (T.length * (20 * M + 40) + 2)
  | [], [], R, B, k, _, _, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [psv_pass, psv_rres, psv_flat, psv_blks]) (by simp)
  | [], _ :: _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _ => by simp at h
  | (p, l) :: T, c :: cs, R, B, k, hlen, hT, hcs => by
    obtain ⟨hp, hl, hpM, hlM⟩ := hT (p, l) (by simp)
    have hT' : ∀ t ∈ T, sep ∉ t.1 ∧ sep ∉ t.2 ∧ t.1.length ≤ M ∧ t.2.length ≤ M :=
      fun t ht => hT t (by simp [ht])
    have hcs' : ∀ c ∈ cs, c ≤ M := fun c hc => hcs c (by simp [hc])
    have hcM := hcs c (by simp)
    have hlen' : T.length = cs.length := by simpa using hlen
    have e : psv_flat ((p, l) :: T) ++ L = p :: l :: (psv_flat T ++ L) := by simp [psv_flat]
    rw [e, psv_blks_cons, List.length_cons, Nat.succ_mul]
    rcases c with _ | c
    · have hb : ExecLe psv_tB
          (psv_st R (enc (p :: l :: (psv_flat T ++ L))) [] Qm
            (List.replicate 0 true ++ false :: psv_blks cs) B C k m d)
          (if R.headD false then .halt false else
            .norm (psv_st R.tail (enc (psv_flat T ++ L)) [] Qm (psv_blks cs)
              ((psv_blk 0).reverse ++ B) C k m d)) (3 * p.length + 3 * l.length + 10) :=
        ExecLe.pop_cons (b := false) (s := psv_blks cs) rfl
          (by rw [psv_u11]; exact psv_ex_t0 hp hl)
      cases hR : R.headD false
      · rw [hR] at hb
        have ih := psv_ex_tL M L Qm C m d hC T cs R.tail ((psv_blk 0).reverse ++ B) k hlen' hT'
          hcs'
        refine (ExecLe.loop_norm (by simpa using hb) ih).cast ?_ (by nlinarith)
        rw [psv_pass_cons, hR]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [psv_rres_map]
      · rw [hR] at hb
        exact (ExecLe.loop_halt (by simpa using hb)).cast (by rw [psv_pass_cons, hR]; simp [psv_rres, psv_rres])
          (by nlinarith)
    · have hb : ExecLe psv_tB
          (psv_st R (enc (p :: l :: (psv_flat T ++ L))) [] Qm
            (List.replicate (c + 1) true ++ false :: psv_blks cs) B C k m d)
          (if R.headD false then (if k = 0 then .halt false else if psv_cl p C then
            .norm (psv_st R.tail (enc (psv_flat T ++ L)) [] Qm (psv_blks cs)
              ((psv_blk c).reverse ++ B) C (k - 1) m d) else .halt false)
            else .norm (psv_st R.tail (enc (psv_flat T ++ L)) [] Qm (psv_blks cs)
              ((psv_blk (c + 1)).reverse ++ B) C k m d))
          (7 * C.length + 4 * p.length + 3 * l.length + 2 * c + 27) :=
        ExecLe.pop_cons (b := true) (s := List.replicate c true ++ false :: psv_blks cs)
          (by rw [psv_s11, List.replicate_succ]; rfl)
          (by rw [psv_u11]; exact psv_ex_t1 c hp hl)
      cases hR : R.headD false
      · rw [hR] at hb
        have ih := psv_ex_tL M L Qm C m d hC T cs R.tail ((psv_blk (c + 1)).reverse ++ B) k
          hlen' hT' hcs'
        refine (ExecLe.loop_norm (by simpa using hb) ih).cast ?_ (by nlinarith)
        rw [psv_pass_cons, hR]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [psv_rres_map]
      · rw [hR] at hb
        simp only [if_true] at hb
        by_cases hk : k = 0
        · rw [if_pos hk] at hb
          exact (ExecLe.loop_halt hb).cast (by rw [psv_pass_cons, hR]; simp [psv_rres, hk, psv_rres]) (by nlinarith)
        · rw [if_neg hk] at hb
          cases hc : psv_cl p C
          · rw [if_neg (by simp [hc])] at hb
            exact (ExecLe.loop_halt hb).cast (by rw [psv_pass_cons, hR]; simp [psv_rres, hk, hc, psv_rres])
              (by nlinarith)
          · rw [if_pos hc] at hb
            have ih := psv_ex_tL M L Qm C m d hC T cs R.tail ((psv_blk c).reverse ++ B) (k - 1)
              hlen' hT' hcs'
            refine (ExecLe.loop_norm hb ih).cast ?_ (by nlinarith)
            rw [psv_pass_cons, hR]
            simp only [↓reduceIte, hk, hc, Nat.add_sub_cancel, Nat.add_one_ne_zero]
            rw [psv_rres_map]

/-! ## Facts on a pass -/

theorem psv_pass_some (C : Str) : ∀ (T : List (List SatSym × List SatSym)) (cs : List ℕ)
    (R : Str) (k : ℕ) (ns : List ℕ) (R' : Str) (k' : ℕ), T.length = cs.length →
    psv_pass C T cs R k = some (ns, R', k') →
    ns.length = cs.length ∧ (psv_blks ns).length ≤ (psv_blks cs).length ∧
      (∀ x ∈ ns, ∃ c ∈ cs, x ≤ c) ∧ k' ≤ k
  | [], [], R, k, ns, R', k', _, h => by
    simp only [psv_pass, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | [], _ :: _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp at h
  | t :: T, c :: cs, R, k, ns, R', k', hlen, h => by
    have hlen' : T.length = cs.length := by simpa using hlen
    simp only [psv_pass] at h
    split_ifs at h with h1 h2 h3 h4
    · obtain ⟨⟨ns', R'', k''⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h6
      obtain ⟨rfl, rfl, rfl⟩ := h6
      obtain ⟨a1, a2, a3, a4⟩ := psv_pass_some C T cs R.tail (k - 1) ns' R'' k'' hlen' h5
      refine ⟨by simp [a1], ?_, ?_, by omega⟩
      · simp only [psv_blks_cons, List.length_append, List.length_replicate, List.length_cons]
        omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨c, by simp, by omega⟩
        · obtain ⟨c', hc', hx'⟩ := a3 x hx; exact ⟨c', by simp [hc'], hx'⟩
    · obtain ⟨⟨ns', R'', k''⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h6
      obtain ⟨rfl, rfl, rfl⟩ := h6
      obtain ⟨a1, a2, a3, a4⟩ := psv_pass_some C T cs R.tail k ns' R'' k'' hlen' h5
      refine ⟨by simp [a1], ?_, ?_, a4⟩
      · simp only [psv_blks_cons, List.length_append, List.length_replicate, List.length_cons]
        omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨x, by simp, le_rfl⟩
        · obtain ⟨c', hc', hx'⟩ := a3 x hx; exact ⟨c', by simp [hc'], hx'⟩

end Pnp.Karp.PreSched
