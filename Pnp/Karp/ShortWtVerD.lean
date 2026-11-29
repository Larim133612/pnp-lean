import Pnp.Karp.ShortWtVerC

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP: the passes

* `swv_pass_inv`: a pass consumes certificate bits and keeps the length bounds;
* `swv_ex_outer`: the loop `swv_outC` (a pass per leading `true` bit, then the edge rows are
  restored from the copy on stack `14`) computes `swv_outer`.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack

theorem swv_pass_invM (n : ℕ) : ∀ (m : ℕ) (rows : List (List SatSym)) (R : Str) (c : ℕ)
    (AL AW R' : Str) (c' : ℕ) (AL' AW' : Str), rows.length < m →
    swv_pass R c AL AW rows = some (R', c', AL', AW') →
    (∀ r ∈ rows, r.length + R.length ≤ n) → AL.length + R.length ≤ n →
    AW.length + R.length ≤ n → c ≤ n →
    R'.length ≤ R.length ∧ AL'.length + R'.length ≤ n ∧ AW'.length + R'.length ≤ n ∧ c' ≤ n
  | 0, _, _, _, _, _, _, _, _, _, hm, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, [], R, c, AL, AW, R', c', AL', AW', _, h, _, hAL, hAW, hc => by
    rw [swv_pass.eq_def] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨le_rfl, hAL, hAW, hc⟩
  | m + 1, r0 :: rest, R, c, AL, AW, R', c', AL', AW', hm, h, hn, hAL, hAW, hc => by
    cases hb : R.headD false
    · rw [swv_pass_F _ _ _ _ _ _ hb] at h
      have hRt : R.tail.length ≤ R.length := by simp
      have := swv_pass_invM n m (rest.drop 3) R.tail c AL AW R' c' AL' AW'
        (by simp at hm ⊢; omega) h
        (fun r hr => by
          have := hn r (List.mem_cons_of_mem _ (List.mem_of_mem_drop hr)); omega)
        (by omega) (by omega) hc
      exact ⟨this.1.trans hRt, this.2⟩
    · obtain ⟨R0, rfl⟩ : ∃ R0, R = true :: R0 := by
        rcases R with _ | ⟨_ | _, R0⟩ <;> simp_all
      rcases rest with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, E⟩⟩⟩
      · rw [swv_pass.eq_def] at h; simp at h
      · rw [swv_pass.eq_def] at h; simp at h
      · rw [swv_pass.eq_def] at h; simp at h
      · have lAL := swv_addL_len false AL (sv_bits r2)
        have lAW := swv_addL_len false AW (sv_bits r3)
        simp only [sv_bits, List.length_map] at lAL lAW
        have b0 := hn r0 (by simp)
        have b1 := hn r1 (by simp)
        have b2 := hn r2 (by simp)
        have b3 := hn r3 (by simp)
        simp only [List.length_cons] at b0 b1 b2 b3 hAL hAW
        have key : ∀ c0, c0 ≤ n →
            swv_pass R0 c0 (sv_addL false AL (sv_bits r2)) (sv_addL false AW (sv_bits r3)) E =
              some (R', c', AL', AW') →
            R'.length ≤ (true :: R0).length ∧ AL'.length + R'.length ≤ n ∧
              AW'.length + R'.length ≤ n ∧ c' ≤ n := by
          intro c0 hc0 h'
          have := swv_pass_invM n m E R0 c0 _ _ R' c' AL' AW' (by simp at hm; omega) h'
            (fun r hr => by have := hn r (by simp [hr]); simp at this; omega)
            (by simp [sv_bits]; omega) (by simp [sv_bits]; omega) hc0
          exact ⟨this.1.trans (by simp), this.2⟩
        by_cases h0 : r0.length = c
        · rw [swv_pass.eq_def] at h; simp only [List.headD_cons, if_true, h0, List.tail_cons] at h
          exact key _ (by omega) h
        · by_cases h1 : r1.length = c
          · rw [swv_pass.eq_def] at h
            simp only [List.headD_cons, if_true, h0, h1, if_false, List.tail_cons] at h
            exact key _ (by omega) h
          · rw [swv_pass.eq_def] at h; simp [h0, h1] at h

theorem swv_pass_inv (n : ℕ) {rows : List (List SatSym)} {R : Str} {c : ℕ} {AL AW R' : Str}
    {c' : ℕ} {AL' AW' : Str} (h : swv_pass R c AL AW rows = some (R', c', AL', AW'))
    (hn : ∀ r ∈ rows, r.length + R.length ≤ n) (hAL : AL.length + R.length ≤ n)
    (hAW : AW.length + R.length ≤ n) (hc : c ≤ n) :
    R'.length ≤ R.length ∧ AL'.length + R'.length ≤ n ∧ AW'.length + R'.length ≤ n ∧ c' ≤ n :=
  swv_pass_invM n (rows.length + 1) rows R c AL AW R' c' AL' AW' (by omega) h hn hAL hAW hc

/-! ## The loop of passes -/

def swv_outB : Cmd := .pop 0 .brk .brk (.seq swv_passC (copyVia 14 3 18))

def swv_outC : Cmd := .loop swv_outB

/-- The result of the passes as a result of the program. -/
def swv_ores (s : swv_S) : Option (Str × ℕ × Str × Str) → Res
  | none => .halt false
  | some (R, c, AL, AW) => .norm (swv_sN s R s.Q c AL AW).st

/-- Cost of one iteration. -/
def swv_O (n : ℕ) (E : List (List SatSym)) : ℕ := (E.length + 1) * swv_G n + 5 * n + 10

theorem swv_ores_sN (s : swv_S) (R Q : Str) (c : ℕ) (AL AW : Str) (x) (h : Q = s.Q) :
    swv_ores (swv_sN s R Q c AL AW) x = swv_ores s x := by
  subst h; cases x <;> rfl

theorem swv_ex_outEnd (s : swv_S) (c : ℕ) (hc : s.C = List.replicate c true)
    (hb : s.R.headD false = false) :
    ExecLe swv_outC s.st (.norm (swv_sN s s.R.tail s.Q c s.AL s.AW).st) 2 := by
  have e : swv_sN s s.R.tail s.Q c s.AL s.AW = {s with R := s.R.tail} := by
    cases s; simp_all [swv_sN]
  rw [e]
  rcases hR : s.R with _ | ⟨b, R'⟩
  · have e2 : {s with R := ([] : Str).tail} = s := by cases s; simp_all
    rw [e2]
    exact (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hR]) (ExecLe.brk _))).cast rfl le_rfl
  · rw [hR] at hb; simp only [List.headD_cons] at hb; subst hb
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := R') (by simp [hR]) ?_)).cast
      rfl le_rfl
    rw [swv_u0]; exact ExecLe.brk _

theorem swv_ex_outer (n : ℕ) (E : List (List SatSym)) (hsep : ∀ r ∈ E, sep ∉ r)
    (hEn : E.length ≤ n) : ∀ (f : ℕ) (s : swv_S) (c : ℕ), s.R.length ≤ f →
    swv_Inv s → s.U = [] → s.V = [] → s.Q = enc E → s.M = enc E → (enc E).length ≤ n →
    s.C = List.replicate c true →
    (∀ r ∈ E, r.length + s.R.length ≤ n) → s.AL.length + s.R.length ≤ n →
    s.AW.length + s.R.length ≤ n → c ≤ n →
    ExecLe swv_outC s.st (swv_ores s (swv_outer E f s.R c s.AL s.AW)) ((f + 1) * swv_O n E)
  | 0, s, c, hf, _, _, _, _, _, _, hc, _, _, _, _ => by
    have hR : s.R = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h := swv_ex_outEnd s c hc (by simp [hR])
    exact h.mono (by unfold swv_O; omega)
  | f + 1, s, c, hf, hi, hU, hV, hQ, hM, hMn, hc, hn, hAL, hAW, hcn => by
    have hO : 2 ≤ (f + 1 + 1) * swv_O n E := by
      have : 2 ≤ swv_O n E := by unfold swv_O; omega
      nlinarith
    cases hb : s.R.headD false
    · have hsem : swv_outer E (f + 1) s.R c s.AL s.AW = some (s.R.tail, c, s.AL, s.AW) := by
        rcases hR : s.R with _ | ⟨_ | _, R'⟩
        · rfl
        · rfl
        · simp [hR] at hb
      rw [hsem]
      exact (swv_ex_outEnd s c hc hb).mono hO
    · obtain ⟨R', hR⟩ : ∃ R', s.R = true :: R' := by
        rcases h : s.R with _ | ⟨_ | _, R'⟩ <;> simp_all
      have hRl : R'.length + 1 = s.R.length := by simp [hR]
      have hp := swv_ex_pass n E {s with R := R'} c ⟨hi.X, hi.Y, hi.F, hi.Tm⟩ hU hV hQ hc hsep
        (fun r h => by have := hn r h; simp; omega) (by simp; omega) (by simp; omega) hcn
      simp only at hp
      have hsem : swv_outer E (f + 1) s.R c s.AL s.AW =
          match swv_pass R' c s.AL s.AW E with
          | none => none
          | some (R'', c', AL', AW') => swv_outer E f R'' c' AL' AW' := by
        rw [hR]; rfl
      rw [hsem]
      have hO1 : swv_O n E + 1 + (f + 1) * swv_O n E ≤ (f + 1 + 1) * swv_O n E + 1 := by
        rw [add_mul (f + 1) 1, one_mul]; omega
      cases hx : swv_pass R' c s.AL s.AW E with
      | none =>
        rw [hx] at hp
        refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := R') (by simp [hR])
          (by rw [swv_u0]; exact ExecLe.seq_halt hp))).cast rfl ?_
        have : (E.length + 1) * swv_G n ≤ swv_O n E := by unfold swv_O; omega
        nlinarith
      | some x =>
        obtain ⟨R'', c', AL', AW'⟩ := x
        rw [hx] at hp
        obtain ⟨i1, i2, i3, i4⟩ := swv_pass_inv n hx (fun r h => by have := hn r h; omega)
          (by omega) (by omega) hcn
        set s1 := swv_sN {s with R := R'} R'' [] c' AL' AW'
        have hcp := exec_copyVia (a := 14) (b := 3) (t := 18) (by decide) (by decide) (by decide)
          s1.st (by simp [s1, swv_sN, hi.Tm])
        set s2 := swv_sN s R'' (enc E) c' AL' AW'
        have e2 : update s1.st 3 (s1.st 14 ++ s1.st 3) = s2.st := by
          simp only [swv_st14, swv_st3, s1, s2, swv_sN, hM, List.append_nil, swv_u3]
        rw [e2] at hcp
        have ih := swv_ex_outer n E hsep hEn f s2 c' (by simp [s2, swv_sN]; rw [hR] at hf; simp at hf; omega)
          ⟨hi.X, hi.Y, hi.F, hi.Tm⟩ hU hV rfl (by simp [s2, swv_sN, hM]) hMn rfl
          (fun r h => by have := hn r h; simp [s2, swv_sN]; omega)
          (by simp [s2, swv_sN]; omega) (by simp [s2, swv_sN]; omega) i4
        have hb1 : ExecLe swv_outB s.st (.norm s2.st)
            ((E.length + 1) * swv_G n + (5 * n + 4) + 1) := by
          refine ExecLe.pop_cons (b := true) (s := R') (by simp [hR]) ?_
          rw [swv_u0]
          refine (hp.seq_norm (ExecLe.of hcp)).cast rfl ?_
          have : (s1.st 14).length ≤ n := by simp [s1, swv_sN, hM, hMn]
          omega
        refine (ExecLe.loop_norm hb1 ih).cast ?_ ?_
        · simp only [s2]
          rw [swv_ores_sN _ _ _ _ _ _ _ hQ.symm]; rfl
        · have : (E.length + 1) * swv_G n + (5 * n + 4) + 1 ≤ swv_O n E := by unfold swv_O; omega
          nlinarith

end Pnp.Karp.ShortWt
