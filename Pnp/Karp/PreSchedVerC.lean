import Pnp.Karp.PreSchedVerB

/-!
# PREEMPTIVE SCHEDULING ∈ NP: the verifier program, part C (passes, the whole verifier)

A pass (`psv_P`): restore the code of the task rows (stack `3`) and the free processors (stack
`14`), compute the done vector (`psv_cC`), run the task loop, clean up and move the new blocks
back to stack `11`.  The verifier (`psv_ver`): `phaseA`, `trimC 2`, `move 2 3`, read `m` and
`D`, save the task code on `10`, build the blocks of the lengths (`psv_iL`), the passes
(`psv_mL`) and the final test (`psv_fL`).
-/

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

/-! ## The done vector -/

def psv_cC : Cmd := .seq (copyVia 11 18 8) (.seq psv_dL (move 19 13))

theorem psv_ex_cC {R Q Y Qm B : Str} {k m d : ℕ} (cs : List ℕ) :
    ExecLe psv_cC (psv_st R Q Y Qm (psv_blks cs) B [] k m d)
      (.norm (psv_st R Q Y Qm (psv_blks cs) B (psv_dv cs) k m d))
      (8 * (psv_blks cs).length + 2 * cs.length + 10) := by
  have h1 := exec_copyVia (a := 11) (b := 18) (t := 8) (by decide) (by decide) (by decide)
    (psv_st R Q Y Qm (psv_blks cs) B [] k m d) rfl
  rw [psv_s11, psv_s18, List.append_nil] at h1
  have h2 := psv_ex_dL cs (update (psv_st R Q Y Qm (psv_blks cs) B [] k m d) 18 (psv_blks cs))
    (by simp)
  have e19 : update (psv_st R Q Y Qm (psv_blks cs) B [] k m d) 18 (psv_blks cs) 19 = [] := by simp
  rw [update_idem, psv_u18, e19, List.append_nil] at h2
  have h3 := exec_move (a := 19) (b := 13) (by decide) ((psv_dv cs).reverse)
    (update (psv_st R Q Y Qm (psv_blks cs) B [] k m d) 19 (psv_dv cs).reverse) (by simp)
  have e13 : update (psv_st R Q Y Qm (psv_blks cs) B [] k m d) 19 (psv_dv cs).reverse 13 = [] := by
    simp
  rw [update_idem, psv_u19, e13, List.reverse_reverse, List.append_nil, psv_u13] at h3
  refine ((ExecLe.of h1).seq_norm (h2.seq_norm (ExecLe.of h3))).cast rfl ?_
  simp [psv_dv]; omega

/-! ## A pass -/

def psv_P : Cmd :=
  .seq (copyVia 10 3 8) (.seq (copyVia 15 14 8) (.seq psv_cC (.seq psv_tL (.seq (drain 3)
    (.seq (drain 14) (.seq (drain 13) (move 12 11)))))))

/-- Cost of a pass. -/
def psv_Tp (M : ℕ) : ℕ := 30 * (M + 2) ^ 2

/-- The invariant of the counters. -/
def psv_inv (M : ℕ) (T : List (List SatSym × List SatSym)) (cs : List ℕ) : Prop :=
  T.length = cs.length ∧ (∀ c ∈ cs, c ≤ M) ∧ (psv_blks cs).length ≤ M

/-- The result of a pass. -/
def psv_pres (Qm : Str) (m d : ℕ) : Option (List ℕ × Str × ℕ) → Res
  | some (ns, R', _) => .norm (psv_st R' [] [] Qm (psv_blks ns) [] [] 0 m d)
  | none => .halt false

theorem psv_ex_P (M : ℕ) (T : List (List SatSym × List SatSym)) (L : List (List SatSym))
    (m d : ℕ) (hT : ∀ t ∈ T, sep ∉ t.1 ∧ sep ∉ t.2 ∧ t.1.length ≤ M ∧ t.2.length ≤ M)
    (hTM : T.length ≤ M) (hQ : (enc (psv_flat T ++ L)).length ≤ M) (hm : m ≤ M)
    (R : Str) (cs : List ℕ) (hi : psv_inv M T cs) :
    ExecLe psv_P (psv_st R [] [] (enc (psv_flat T ++ L)) (psv_blks cs) [] [] 0 m d)
      (psv_pres (enc (psv_flat T ++ L)) m d (psv_pass (psv_dv cs) T cs R m)) (psv_Tp M) := by
  obtain ⟨hlen, hcs, hA⟩ := hi
  set Qm := enc (psv_flat T ++ L)
  have h1 := exec_copyVia (a := 10) (b := 3) (t := 8) (by decide) (by decide) (by decide)
    (psv_st R [] [] Qm (psv_blks cs) [] [] 0 m d) rfl
  rw [psv_s10, psv_s3, List.append_nil, psv_u3] at h1
  have h2 := exec_copyVia (a := 15) (b := 14) (t := 8) (by decide) (by decide) (by decide)
    (psv_st R Qm [] Qm (psv_blks cs) [] [] 0 m d) rfl
  rw [psv_s15, psv_s14, List.replicate_zero, List.append_nil, psv_u14] at h2
  have h3 := psv_ex_cC (R := R) (Q := Qm) (Y := []) (Qm := Qm) (B := []) (k := m) (m := m)
    (d := d) cs
  have hdv : (psv_dv cs).length = cs.length := by simp [psv_dv]
  have h4 := psv_ex_tL M L Qm (psv_dv cs) m d (by omega) T cs R [] m hlen hT hcs
  have hpre : ∀ (r : Res) (t : ℕ), ExecLe (.seq psv_tL (.seq (drain 3) (.seq (drain 14)
      (.seq (drain 13) (move 12 11))))) (psv_st R Qm [] Qm (psv_blks cs) [] (psv_dv cs) m m d) r t →
      ExecLe psv_P (psv_st R [] [] Qm (psv_blks cs) [] [] 0 m d) r
        (5 * Qm.length + 4 + (5 * m + 4 + (8 * (psv_blks cs).length + 2 * cs.length + 10 + t))) :=
    fun r t h => (ExecLe.of h1).seq_norm (((ExecLe.of h2).cast rfl (by simp)).seq_norm (h3.seq_norm h))
  have hTp : psv_Tp M = 30 * (M + 2) ^ 2 := rfl
  have hloop : T.length * (20 * M + 40) ≤ M * (20 * M + 40) := Nat.mul_le_mul_right _ hTM
  rcases hp : psv_pass (psv_dv cs) T cs R m with _ | ⟨ns, R', k'⟩
  · rw [hp] at h4
    exact (hpre _ _ (ExecLe.seq_halt h4)).cast rfl (by rw [hTp]; nlinarith)
  · rw [hp] at h4
    simp only [psv_rres, List.append_nil] at h4
    obtain ⟨-, hb, -, hk⟩ := psv_pass_some (psv_dv cs) T cs R m ns R' k' hlen hp
    have h5 := exec_drain 3 (enc L) (psv_st R' (enc L) [] Qm [] (psv_blks ns).reverse
      (psv_dv cs) k' m d) rfl
    rw [psv_u3] at h5
    have h6 := exec_drain 14 (List.replicate k' true) (psv_st R' [] [] Qm []
      (psv_blks ns).reverse (psv_dv cs) k' m d) rfl
    rw [psv_u14'] at h6
    have h7 := exec_drain 13 (psv_dv cs) (psv_st R' [] [] Qm [] (psv_blks ns).reverse
      (psv_dv cs) 0 m d) rfl
    rw [psv_u13] at h7
    have h8 := exec_move (a := 12) (b := 11) (by decide) _ (psv_st R' [] [] Qm []
      (psv_blks ns).reverse [] 0 m d) rfl
    rw [psv_s12, psv_s11, psv_u12, psv_u11, List.reverse_reverse, List.append_nil] at h8
    have hL : (enc L).length ≤ Qm.length := by
      simp only [Qm, enc, List.flatMap_append, List.length_append, length_flatMap_ic]; omega
    refine (hpre _ _ (h4.seq_norm ((ExecLe.of h5).seq_norm ((ExecLe.of h6).seq_norm
      ((ExecLe.of h7).seq_norm (ExecLe.of h8)))))).cast (by simp [psv_pres]) ?_
    simp only [List.length_replicate, List.length_reverse, List.append_nil, hdv]
    rw [hTp]; nlinarith

theorem psv_inv_pass (M : ℕ) (T : List (List SatSym × List SatSym)) (C : Str) (cs : List ℕ)
    (R : Str) (k : ℕ) (ns : List ℕ) (R' : Str) (k' : ℕ) (hi : psv_inv M T cs)
    (hp : psv_pass C T cs R k = some (ns, R', k')) : psv_inv M T ns := by
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨a1, a2, a3, -⟩ := psv_pass_some C T cs R k ns R' k' h1 hp
  refine ⟨by omega, fun x hx => ?_, by omega⟩
  obtain ⟨c, hc, hxc⟩ := a3 x hx
  exact hxc.trans (h2 c hc)

/-! ## The passes -/

def psv_mL : Cmd := .loop (.pop 17 .brk psv_P psv_P)

/-- The result of the passes. -/
def psv_mres (Qm : Str) (m : ℕ) : Option (List ℕ × Str) → Res
  | some (cs, R) => .norm (psv_st R [] [] Qm (psv_blks cs) [] [] 0 m 0)
  | none => .halt false

theorem psv_ex_mL (M : ℕ) (T : List (List SatSym × List SatSym)) (L : List (List SatSym))
    (m : ℕ) (hT : ∀ t ∈ T, sep ∉ t.1 ∧ sep ∉ t.2 ∧ t.1.length ≤ M ∧ t.2.length ≤ M)
    (hTM : T.length ≤ M) (hQ : (enc (psv_flat T ++ L)).length ≤ M) (hm : m ≤ M) :
    ∀ (d : ℕ) (R : Str) (cs : List ℕ), psv_inv M T cs →
    ExecLe psv_mL (psv_st R [] [] (enc (psv_flat T ++ L)) (psv_blks cs) [] [] 0 m d)
      (psv_mres (enc (psv_flat T ++ L)) m (psv_mainO m T d R cs)) (d * (psv_Tp M + 1) + 2)
  | 0, R, cs, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [psv_mainO, psv_mres]) (by omega)
  | d + 1, R, cs, hi => by
    have hP := psv_ex_P M T L m d hT hTM hQ hm R cs hi
    have hb : ExecLe (.pop 17 .brk psv_P psv_P)
        (psv_st R [] [] (enc (psv_flat T ++ L)) (psv_blks cs) [] [] 0 m (d + 1))
        (psv_pres (enc (psv_flat T ++ L)) m d (psv_pass (psv_dv cs) T cs R m)) (psv_Tp M + 1) :=
      ExecLe.pop_cons (b := true) (s := List.replicate d true) (by simp [List.replicate_succ])
        (by rw [psv_u17]; exact hP)
    rcases hp : psv_pass (psv_dv cs) T cs R m with _ | ⟨ns, R', k'⟩
    · rw [hp] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [psv_mainO, hp, psv_mres]) (by nlinarith)
    · rw [hp] at hb
      have ih := psv_ex_mL M T L m hT hTM hQ hm d R' ns (psv_inv_pass M T _ cs R m ns R' k' hi hp)
      exact (ExecLe.loop_norm hb ih).cast (by simp [psv_mainO, hp]) (by nlinarith)

/-! ## The initial blocks -/

/-- Peek at the code: at its end leave the enclosing loop. -/
def psv_peek : Cmd := .pop 3 .brk (.push 3 false) (.push 3 true)

theorem psv_ex_peekC (σ : ℕ → Str) (h3 : σ 3 ≠ []) : ExecLe psv_peek σ (.norm σ) 2 := by
  obtain ⟨x, s, hx⟩ := List.exists_cons_of_ne_nil h3
  refine ExecLe.pop_cons hx ?_
  have e : update (update σ 3 s) 3 (x :: update σ 3 s 3) = σ := by
    rw [update_idem, update_self, ← hx, update_eq_self]
  cases x
  · exact (ExecLe.push 3 false _).cast (by rw [e]) le_rfl
  · exact (ExecLe.push 3 true _).cast (by rw [e]) le_rfl

theorem psv_peekC {R Y Qm A B C : Str} {k m d : ℕ} {r : List SatSym} {L : List (List SatSym)} :
    ExecLe psv_peek (psv_st R (enc (r :: L)) Y Qm A B C k m d)
      (.norm (psv_st R (enc (r :: L)) Y Qm A B C k m d)) 2 :=
  psv_ex_peekC _ (by rw [psv_s3, enc_cons]; simp)

def psv_iB : Cmd :=
  .seq psv_peek (.seq pkv_skR (.seq psv_peek (.seq (pkv_cnR 12) (.push 12 false))))

def psv_iL : Cmd := .loop psv_iB

theorem psv_ex_iL (M : ℕ) {R Qm : Str} {m d : ℕ} : ∀ (rows : List (List SatSym)) (B : Str),
    (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ M) →
    ExecLe psv_iL (psv_st R (enc rows) [] Qm [] B [] 0 m d)
      (.norm (psv_st R [] [] Qm []
        ((psv_blks ((psv_pairs rows).map fun t => t.2.length)).reverse ++ B) [] 0 m d))
      (rows.length * (3 * M + 6) + 7)
  | [], B, _ => (ExecLe.loop_brk (ExecLe.seq_brk (ExecLe.pop_nil rfl (ExecLe.brk _)))).cast
      (by simp [psv_odd, psv_pairs, psv_blks, enc]) (by omega)
  | [p], B, hr => by
    obtain ⟨hp, hpM⟩ := hr p (by simp)
    exact (ExecLe.loop_brk (psv_peekC.seq_norm ((psv_sk hp).seq_norm
      (ExecLe.seq_brk (ExecLe.pop_nil rfl (ExecLe.brk _)))))).cast
      (by simp [psv_odd, psv_pairs, psv_blks, enc]) (by simp; omega)
  | p :: l :: rows, B, hr => by
    obtain ⟨hp, hpM⟩ := hr p (by simp)
    obtain ⟨hl, hlM⟩ := hr l (by simp)
    have hc := pkv_ex_cnR (k := 12) (by decide) l (psv_st R (enc (l :: rows)) [] Qm [] B [] 0 m d)
      (enc rows) hl psv_e3
    rw [psv_s12, psv_u3, psv_u12] at hc
    have hpu : ExecLe (.push 12 false)
        (psv_st R (enc rows) [] Qm [] (List.replicate l.length true ++ B) [] 0 m d)
        (.norm (psv_st R (enc rows) [] Qm [] ((psv_blk l.length).reverse ++ B) [] 0 m d)) 1 :=
      (ExecLe.push 12 false _).cast (by rw [psv_s12, psv_u12, psv_blk_rev]; rfl) le_rfl
    have hb := psv_peekC.seq_norm ((psv_sk hp).seq_norm (psv_peekC.seq_norm (hc.seq_norm hpu)))
    have ih := psv_ex_iL M (R := R) (Qm := Qm) (m := m) (d := d) rows ((psv_blk l.length).reverse ++ B)
      (fun r h => hr r (by simp [h]))
    refine (ExecLe.loop_norm (c := psv_iB) hb ih).cast ?_ (by simp; nlinarith)
    simp [psv_odd, psv_pairs, psv_blks]

end Pnp.Karp.PreSched
